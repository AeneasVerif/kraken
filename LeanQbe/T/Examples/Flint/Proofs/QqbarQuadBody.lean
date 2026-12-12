/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
public import LeanQbe.T.Examples.Flint.Proofs.QqbarFactor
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

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Quadratic Factor Reducers (`45`–`46`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `45`–`46` of `Flint/Src/Qqbar.lean`:
* Fn `45`: `qqbar_try_even_quad_factor` (even `P(x) = Q(x^2)` quadratic reduction)
* Fn `46`: `qqbar_try_complex_quad_factor` (complex-conjugate quadratic reduction).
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
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared Verified-Factor & Quadratic-Scratch Helpers -/
theorem quad_arb6_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 240 ⋆ region (p + 240#64) 16 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64,
      (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆ ArbSlot (p + 120#64) ⋆
       ArbSlot (p + 160#64) ⋆ ArbSlot (p + 200#64) ⋆
       cell64 (p + 240#64) w0 ⋆ cell64 (p + 248#64) w1 ⋆ R) m := by
  have h1 : (region p (40 + 200) ⋆ region (p + 240#64) 16 ⋆ R) m := h
  rw [region_split (by decide)] at h1
  have h2 : (region (p + 40#64) (40 + 160) ⋆ (region p 40 ⋆ region (p + 240#64) 16 ⋆ R)) m := by
    framecalc using h1
  rw [region_split (by decide), show p + 40#64 + 40#64 = p + 80#64 by
    rw [BitVec.add_assoc]; rfl] at h2
  have h3 :
    (region (p + 80#64) (40 + 120) ⋆
      (region p 40 ⋆ region (p + 40#64) 40 ⋆ region (p + 240#64) 16 ⋆ R)) m := by framecalc using h2
  rw [region_split (by decide), show p + 80#64 + 40#64 = p + 120#64 by
    rw [BitVec.add_assoc]; rfl] at h3
  have h4 :
    (region (p + 120#64) (40 + 80) ⋆
      (region p 40 ⋆ region (p + 40#64) 40 ⋆ region (p + 80#64) 40 ⋆ region (p + 240#64) 16 ⋆
        R)) m := by framecalc using h3
  rw [region_split (by decide), show p + 120#64 + 40#64 = p + 160#64 by
    rw [BitVec.add_assoc]; rfl] at h4
  have h5 :
    (region (p + 160#64) (40 + 40) ⋆
      (region p 40 ⋆ region (p + 40#64) 40 ⋆ region (p + 80#64) 40 ⋆ region (p + 120#64) 40 ⋆
        region (p + 240#64) 16 ⋆ R)) m := by framecalc using h4
  rw [region_split (by decide), show p + 160#64 + 40#64 = p + 200#64 by
    rw [BitVec.add_assoc]; rfl] at h5
  have a0 :=
    sep_mono (P' := ArbSlot p) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using h5 : (region p 40 ⋆ _) m)
  have a1 :=
    sep_mono (P' := ArbSlot (p + 40#64)) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using a0 : (region (p + 40#64) 40 ⋆ _) m)
  have a2 :=
    sep_mono (P' := ArbSlot (p + 80#64)) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using a1 : (region (p + 80#64) 40 ⋆ _) m)
  have a3 :=
    sep_mono (P' := ArbSlot (p + 120#64)) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using a2 : (region (p + 120#64) 40 ⋆ _) m)
  have a4 :=
    sep_mono (P' := ArbSlot (p + 160#64)) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using a3 : (region (p + 160#64) 40 ⋆ _) m)
  have a5 :=
    sep_mono (P' := ArbSlot (p + 200#64)) (fun _ x =>
      q_region40_to_arbSlot x) (by framecalc using a4 : (region (p + 200#64) 40 ⋆ _) m)
  have hs : (region (p + 240#64) (8 + 8) ⋆ (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆
      ArbSlot (p + 120#64) ⋆ ArbSlot (p + 160#64) ⋆ ArbSlot (p + 200#64) ⋆ R)) m := by
        framecalc using a5
  rw [region_split (by decide), show p + 240#64 + 8#64 = p + 248#64 by
    rw [BitVec.add_assoc]; rfl] at hs
  obtain ⟨m1, m2, hu1, hd1, h1c, hm2⟩ :=
    sep_iff.mp (by framecalc using hs : (region (p + 240#64) 8 ⋆ _) m)
  obtain ⟨w0, hw0⟩ := q_region8_to_cell64 h1c
  have hc0 : (cell64 (p + 240#64) w0 ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu1, hd1, hw0, hm2⟩
  obtain ⟨m3, m4, hu2, hd2, h2c, hm4⟩ :=
    sep_iff.mp (by framecalc using hc0 : (region (p + 248#64) 8 ⋆ _) m)
  obtain ⟨w1, hw1⟩ := q_region8_to_cell64 h2c
  have hc1 : (cell64 (p + 248#64) w1 ⋆ _) m := sep_iff.mpr ⟨m3, m4, hu2, hd2, hw1, hm4⟩
  exact ⟨w0, w1, by framecalc using hc1⟩

theorem quad_arb6_collapse {p w0 w1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆ ArbSlot (p + 120#64) ⋆
      ArbSlot (p + 160#64) ⋆ ArbSlot (p + 200#64) ⋆
      cell64 (p + 240#64) w0 ⋆ cell64 (p + 248#64) w1 ⋆ R) m) :
    (region p 256 ⋆ R) m := by
  have r0 :=
    sep_mono (P' := region p 40) (fun _ x =>
      q_arbSlot_to_region40 x) (by framecalc using h : (ArbSlot p ⋆ _) m)
  have r1 :=
    sep_mono (P' := region (p + 40#64) 40) (fun _ x =>
      q_arbSlot_to_region40 x) (by framecalc using r0 : (ArbSlot (p + 40#64) ⋆ _) m)
  have r2 :=
    sep_mono (P' := region (p + 80#64) 40) (fun _ x =>
      q_arbSlot_to_region40 x) (by framecalc using r1 : (ArbSlot (p + 80#64) ⋆ _) m)
  have r3 :=
    sep_mono (P' := region (p + 120#64) 40) (fun _ x =>
      q_arbSlot_to_region40 x) (by framecalc using r2 : (ArbSlot (p + 120#64) ⋆ _) m)
  have r4 :=
    sep_mono (P' := region (p + 160#64) 40) (fun _ x =>
      q_arbSlot_to_region40 x) (by framecalc using r3 : (ArbSlot (p + 160#64) ⋆ _) m)
  have r5 :=
    sep_mono (P' := region (p + 200#64) 40) (fun _ x =>
      q_arbSlot_to_region40 x) (by framecalc using r4 : (ArbSlot (p + 200#64) ⋆ _) m)
  have c0 :=
    sep_mono (P' := region (p + 240#64) 8) (fun _ x =>
      cell64_to_region x) (by framecalc using r5 : (cell64 (p + 240#64) w0 ⋆ _) m)
  have c1 :=
    sep_mono (P' := region (p + 248#64) 8) (fun _ x =>
      cell64_to_region x) (by framecalc using c0 : (cell64 (p + 248#64) w1 ⋆ _) m)
  have u1 :=
    region_merge_step (m := m) (a := 40) (b :=
      40) (by decide) (by framecalc using c1 : (region p 40 ⋆ region (p + 40#64) 40 ⋆ _) m)
  have u2 :=
    region_merge_step (m := m) (a := 80) (b :=
      40) (by decide) (by framecalc using u1 : (region p 80 ⋆ region (p + 80#64) 40 ⋆ _) m)
  have u3 :=
    region_merge_step (m := m) (a := 120) (b :=
      40) (by decide) (by framecalc using u2 : (region p 120 ⋆ region (p + 120#64) 40 ⋆ _) m)
  have u4 :=
    region_merge_step (m := m) (a := 160) (b :=
      40) (by decide) (by framecalc using u3 : (region p 160 ⋆ region (p + 160#64) 40 ⋆ _) m)
  have u5 :=
    region_merge_step (m := m) (a := 200) (b :=
      40) (by decide) (by framecalc using u4 : (region p 200 ⋆ region (p + 200#64) 40 ⋆ _) m)
  have u6 :=
    region_merge_step (m := m) (a := 240) (b :=
      8) (by decide) (by framecalc using u5 : (region p 240 ⋆ region (p + 240#64) 8 ⋆ _) m)
  have u7 :=
    region_merge_step (m := m) (a := 248) (b :=
      8) (by decide) (by framecalc using u6 : (region p 248 ⋆ region (p + 248#64) 8 ⋆ _) m)
  framecalc using u7

theorem quad_arb6_ptrs {aw slots p : BitVec 64} (haw : aw = p) (hsl : slots = p + 240#64) :
    (aw + BitVec.signExtend 64 (1 : BitVec 32) * 40 = p + 40#64) ∧
    (aw + BitVec.signExtend 64 (2 : BitVec 32) * 40 = p + 80#64) ∧
    (aw + BitVec.signExtend 64 (3 : BitVec 32) * 40 = p + 120#64) ∧
    (aw + BitVec.signExtend 64 (4 : BitVec 32) * 40 = p + 160#64) ∧
    (aw + BitVec.signExtend 64 (5 : BitVec 32) * 40 = p + 200#64) ∧
    (slots + BitVec.signExtend 64 (1 : BitVec 32) * 8 = p + 248#64) := by
  subst haw; subst hsl
  refine ⟨by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 by decide],
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 40 = 80#64 by decide],
    by rw [show BitVec.signExtend 64 (3 : BitVec 32) * 40 = 120#64 by decide],
    by rw [show BitVec.signExtend 64 (4 : BitVec 32) * 40 = 160#64 by decide],
    by rw [show BitVec.signExtend 64 (5 : BitVec 32) * 40 = 200#64 by decide],
    by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 8 = 8#64 by decide, BitVec.add_assoc]; rfl⟩

theorem q_quad_arbSlot_arbAt_ne {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro h; subst h
  have h1 := sep_mono (P' := region p 40) (fun _ x => q_arbSlot_to_region40 x)
    (by framecalc using hm : (ArbSlot p ⋆ _) m)
  have h2 := sep_mono (P' := region p 40) (fun _ x => q_arbSlot_to_region40 (q_arbAt_to_slot x))
    (by framecalc using h1 : (ArbAt st p v ⋆ _) m)
  have h3 : (region p (8 + 32) ⋆ region p (8 + 32) ⋆ R) m := by framecalc using h2
  rw [region_split (by decide)] at h3
  obtain ⟨m1, m2, hu, hd, hr1, hm2⟩ := sep_iff.mp
    (by framecalc using h3 :
      (region p 8 ⋆ (region p 8 ⋆ (region (p + 8#64) 32 ⋆ region (p + 8#64) 32 ⋆ R))) m)
  obtain ⟨w1, hc1⟩ := q_region8_to_cell64 hr1
  obtain ⟨m3, m4, hu2, hd2, hr2, hm4⟩ := sep_iff.mp hm2
  obtain ⟨w2, hc2⟩ := q_region8_to_cell64 hr2
  have hflat :
    (cell64 p w1 ⋆ (cell64 p w2 ⋆ (region (p + 8#64) 32 ⋆ region (p + 8#64) 32 ⋆ R))) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hc1, sep_iff.mpr ⟨m3, m4, hu2, hd2, hc2, hm4⟩⟩
  exact cell64_sep_ne (by framecalc using hflat : (cell64 p w1 ⋆ cell64 p w2 ⋆ _) m) rfl

theorem q_quad_arbAt_arbAt_ne {st : PoolState} {p q : BitVec 64} {u v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st p u ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  have hs := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt st p u ⋆ _) m)
  exact q_quad_arbSlot_arbAt_ne (st := st) (v := v) (R := R) (m := m) (by framecalc using hs)


/-! ## 1b. Shared Pure Factor Helpers -/

theorem quad_verified_iso_body {P Fac Cof : FmpzPoly} {vz : AcbVal} {z0 : CComplex}
    (hFacNe : Fac ≠ []) (hMul : zPolyMul Cof Fac = P)
    (hCofNz : ∀ w : CComplex, vz.contains w → evalZPolyC Cof w ≠ (0, 0))
    (hroot : evalZPolyC P z0 = (0, 0)) (hcon : vz.contains z0)
    (huniq : ∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) :
    Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
    (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) := by
  have hmul : ∀ w : CComplex, evalZPolyComplex Cof w * evalZPolyComplex Fac w =
      evalZPolyComplex P w := fun w => by rw [← evalZPolyComplex_mul, hMul]
  have hfZ0 : evalZPolyC Fac z0 = (0, 0) := by
    have h0 := hmul z0
    have hP := hroot; rw [evalZPolyC_eq_evalZPolyComplex] at hP
    rw [hP] at h0
    rcases CComplex.cMul_eq_zero_iff.mp h0 with hc | hf
    · exact absurd (by rwa [evalZPolyC_eq_evalZPolyComplex]) (hCofNz z0 hcon)
    · rwa [evalZPolyC_eq_evalZPolyComplex]
  refine ⟨hFacNe, hfZ0, fun w hw hfw => huniq w hw ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex, ← hmul w]
  rw [evalZPolyC_eq_evalZPolyComplex] at hfw
  rw [hfw]; change _ * (0 : CComplex) = 0; grind

theorem quad_zPolyIsNormal_of_last_body :
    ∀ (Q : FmpzPoly) (hne : Q ≠ []), Q.getLast hne ≠ 0 → zPolyIsNormal Q
  | [], hne, _ => absurd rfl hne
  | [c], _, hnz => by
    have hc : c ≠ 0 := by simpa using hnz
    unfold zPolyIsNormal
    show [c] = (match zPolyNormalise [] with | [] => if c = 0 then [] else [c] | cs' => c :: cs')
    simp only [zPolyNormalise, hc, ↓reduceIte]
  | c :: d :: cs, _, hnz => by
    have hsub := quad_zPolyIsNormal_of_last_body (d :: cs) (by simp) (by simpa using hnz)
    unfold zPolyIsNormal at hsub ⊢
    have hstep : zPolyNormalise (c :: d :: cs) =
        match zPolyNormalise (d :: cs) with
        | [] => if c = 0 then [] else [c]
        | cs' => c :: cs' := rfl
    rw [hstep, ← hsub]

/-! ## 2. Factored Invariants & Helpers for `qqbar_try_even_quad_factor` (`45`) -/

@[expose] def QuadTryPost (ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr : BitVec 64)
    (scrCap : Nat) (st : PoolState) (ar : ArenaState) (dP : BitVec 64 → Prop)
    (z0 : CComplex) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocP' : Nat)
    (dP' : BitVec 64 → Prop) (P' : FmpzPoly) (vz' : AcbVal) (m' : Mem 64),
    (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
    ar.Conserves ar' dP dP' →
    (rc = 1#64 → P' ≠ [] → evalZPolyC P' z0 = (0, 0) → vz'.contains z0 →
      (∀ w : CComplex, vz'.contains w → evalZPolyC P' w = (0, 0) → w = z0) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st' pPtr P' allocP') dP' ⋆ AcbAt st' zPtr vz' ⋆ R) m' →
        Q (1#64, ()) m') ∧
    (rc = 0#64 →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap pPtr allocP') dP' ⋆ AcbSlot zPtr ⋆ R) m' →
        Q (0#64, ()) m')

@[expose] def QuadEvenFailJoin (ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr : BitVec 64)
    (scrCap : Nat) (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (allocP : Nat)
    (dP : BitVec 64 → Prop) (vz : AcbVal) (R : Mem 64 → Prop) (mF : Mem 64) : Prop :=
  ∃ (arF : ArenaState) (dDead : BitVec 64 → Prop),
    arF.Wf ∧ arF.bufPtr = ar.bufPtr ∧ arF.cap = ar.cap ∧ ar.top ≤ arF.top ∧
    (∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k) ∧
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
     MemDom dDead ⋆ MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) mF

@[expose] def QuadEvenRedInv (ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64)
    (scrCap : Nat) (st : PoolState) (ar ar2 : ArenaState) (P : FmpzPoly)
    (allocP : Nat) (dP dQ dF : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex)
    (R : Mem 64 → Prop) (redJ : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (used : Nat) (Fac : FmpzPoly),
    (redJ = 0#64 ∨ redJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
    (redJ = 1#64 → Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar2
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dF ⋆ MemDom dQ ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) ∧
    (redJ = 0#64 →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar2
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       MemDom (fun k => dQ k ∨ dF k) ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ)

theorem quad_even_fail0_release {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar arF : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP dDead : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {mF : Mem 64}
    {Q : Post [i64]}
    (hQ : QuadTryPost ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar dP z0 R Q)
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar.bufPtr) (hcap : arF.cap = ar.cap) (htop : ar.top ≤
      arF.top)
    (hcov : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hmF : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
      MemDom dDead ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) mF) :
    storeOk mF i64 (arenaPtr + 8#64) ∧
    Q (0#64, ()) (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hokA, hmA⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) (m := mF) hwfF hbuf hcap htop hcov
    (by framecalc using hmF)
  have hpS := withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocP)
    (fun _ h => fmpzPolyAtCap_to_slotCap h)
    (by framecalc using hmA : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _)
      (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
  have hzS := q_acbAt_to_slot_sep
    (by framecalc using hpS : (AcbAt st zPtr vz ⋆ _)
      (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hokA, (hQ 0#64 st ar allocP dP [] (.indet, .indet) _ (Or.inl rfl) hwfSt
    (PoolState.Extends.refl st) hwfAr (ArenaState.Extends.refl ar)
    (ArenaState.Conserves.refl ar dP)).2 rfl (by framecalc using hzS)⟩

theorem quad_even_fail_emp {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar ar1 ar2 : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfAr2 : ar2.Wf) (hExtAr1 : ar.clearRetired.Extends ar1) (hExtAr2 : ar1.Extends ar2)
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False))
    (hCons2 : ar1.Conserves ar2 (fun _ => False) (fun _ => False))
    (hm2 : (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        region scrPtr scrCap ⋆
      FlintArenaAt arenaPtr ar2 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m2) :
    QuadEvenFailJoin ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar P allocP dP
      vz R m2 := by
  have hctx := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
  have hEmp := sep_mono (P' := MemDom (fun _ => False)) (fun _ h => q_factor_memDom_emp h)
    (by framecalc using hctx : (emp ⋆ _) m2)
  have hcov1 : ∀ k, ((fun _ => False) k ∨ ar1.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k := by
    intro k; simpa [ArenaState.clearRetired, ArenaState.Delta] using hCons1 k
  exact ⟨ar2, fun _ => False, hwfAr2, hExtAr2.1.trans hExtAr1.1, hExtAr2.2.1.trans hExtAr1.2.1,
    Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1,
    q_factor_conserves_frame hwfAr2 hExtAr1 hExtAr2 hCons2 hcov1, by framecalc using hEmp⟩

theorem quad_even_fail_f3 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar ar1 ar2 : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfAr2 : ar2.Wf) (hExtAr1 : ar.clearRetired.Extends ar1) (hExtAr2 : ar1.Extends ar2)
    (hfacEq : facPtr = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (har2Eq : ar2 = ar1.bump (24 + 8 * 3))
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False))
    (hm2 : (WithDom (FmpzPolyBufAt facPtr 0 wsF) (inRange facPtr (24 + 8 * 3)) ⋆
      FlintArenaAt arenaPtr ar2 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m2) :
    QuadEvenFailJoin ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar P allocP dP
      vz R m2 := by
  have hctx := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
  have hdead := sep_mono (P' := MemDom (inRange facPtr (24 + 8 * 3))) (fun _ h => h.2)
    (by framecalc using hctx : (WithDom (FmpzPolyBufAt facPtr 0 wsF) _ ⋆ _) m2)
  refine ⟨ar2, inRange facPtr (24 + 8 * 3), hwfAr2, hExtAr2.1.trans hExtAr1.1,
    hExtAr2.2.1.trans hExtAr1.2.1, Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1, fun k => ?_,
    by framecalc using hdead⟩
  rw [har2Eq, hfacEq]; simp only [ArenaState.bump, hExtAr1.1]
  have hc1 := hCons1 k; simp only [ArenaState.Delta, ArenaState.clearRetired, false_or] at hc1
  have hwfA := hwfAr2.1; have hwfB := hwfAr2.2.1; rw [har2Eq] at hwfA hwfB
  dsimp only [ArenaState.bump] at hwfA hwfB
  have ht1 : ar.top ≤ ar1.top := hExtAr1.2.2.1
  have h12 := q_inRange_add_iff (base := ar.bufPtr + BitVec.ofNat 64 ar.top)
    (a := ar1.top - ar.top) (b := 24 + 8 * 3) (by omega) k
  rw [show ar1.top + (24 + 8 * 3) - ar.top = (ar1.top - ar.top) + (24 + 8 * 3) by omega, h12]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show ar.top + (ar1.top - ar.top) = ar1.top by omega]
  have hbuf1 : ar.bufPtr = ar1.bufPtr := hExtAr1.1.symm
  rw [hbuf1] at hc1 ⊢; rw [hc1, or_comm, ← hExtAr1.1]

theorem quad_even_fail_q {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr scrPtr : BitVec 64}
    {scrCap qlen : Nat} {st : PoolState} {ar ar1 ar2 : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {wsQ : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfAr2 : ar2.Wf) (hExtAr1 : ar.clearRetired.Extends ar1) (hExtAr2 : ar1.Extends ar2)
    (hqpEq : qpPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (har1Eq : ar1 = ar.clearRetired.bump (24 + 8 * qlen))
    (hCons2 : ar1.Conserves ar2 (fun _ => False) (fun _ => False))
    (hm2 : (WithDom (FmpzPolyBufAt qpPtr 0 wsQ) (inRange qpPtr (24 + 8 * qlen)) ⋆
      FlintArenaAt arenaPtr ar2 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m2) :
    QuadEvenFailJoin ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar P allocP dP
      vz R m2 := by
  have hctx := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
  have hdead := sep_mono (P' := MemDom (inRange qpPtr (24 + 8 * qlen))) (fun _ h => h.2)
    (by framecalc using hctx : (WithDom (FmpzPolyBufAt qpPtr 0 wsQ) _ ⋆ _) m2)
  have hcov1 : ∀ k, (inRange qpPtr (24 + 8 * qlen) k ∨ ar1.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k := by
    intro k; rw [har1Eq, hqpEq];
    simp only [ArenaState.bump, ArenaState.clearRetired, or_false, Nat.add_sub_cancel_left]
  have hConsQ : ar1.Conserves ar2 (inRange qpPtr (24 + 8 * qlen)) (inRange qpPtr (24 + 8 * qlen)) :=
    fun k => by have hc := hCons2 k; simp only [false_or] at hc; rw [hc]
  exact ⟨ar2, inRange qpPtr (24 + 8 * qlen), hwfAr2, hExtAr2.1.trans hExtAr1.1,
    hExtAr2.2.1.trans hExtAr1.2.1, Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1,
    q_factor_conserves_frame hwfAr2 hExtAr1 hExtAr2 hConsQ hcov1, by framecalc using hdead⟩

theorem quad_even_cov2 {qpPtr facPtr : BitVec 64} {qlen : Nat} {ar ar1 ar2 : ArenaState}
    (hwfAr2 : ar2.Wf)
    (hqpEq : qpPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (har1Eq : ar1 = ar.clearRetired.bump (24 + 8 * qlen))
    (hfacEq : facPtr = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (har2Eq : ar2 = ar1.bump (24 + 8 * 3)) :
    ∀ k, ((inRange qpPtr (24 + 8 * qlen) k ∨ inRange facPtr (24 + 8 * 3) k) ∨ ar2.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) k := by
  intro k; rw [har2Eq, har1Eq]; dsimp only [ArenaState.bump, ArenaState.clearRetired]
  simp only [or_false]
  have hwfA := hwfAr2.1; have hwfB := hwfAr2.2.1; rw [har2Eq, har1Eq] at hwfA hwfB
  dsimp only [ArenaState.bump] at hwfA hwfB
  have h12 := q_inRange_add_iff (base := ar.bufPtr + BitVec.ofNat 64 ar.top)
    (a := 24 + 8 * qlen) (b := 24 + 8 * 3) (by omega) k
  rw [show ar.top + (24 + 8 * qlen) + (24 + 8 * 3) - ar.top = (24 + 8 * qlen) + (24 + 8 * 3) by
    omega, h12]
  rw [hqpEq, hfacEq, har1Eq]; dsimp only [ArenaState.bump, ArenaState.clearRetired]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem quad_even_copy_step_pack {st : PoolState} {wsL : List (BitVec 64)} {valsL : List Int}
    {P : FmpzPoly} {qlen : Nat} {i elem : BitVec 64}
    (hqLt : qlen < 2 ^ 64)
    (hwsLLen : wsL.length = qlen) (hvalsLen : valsL.length = i.toNat) (hiNat : i.toNat < qlen)
    (h2iLt : 2 * i.toNat < P.length)
    (hdenElem : BigInt.Denotes st elem (P[2 * i.toNat]'(by omega)))
    (hdenL : BigIntListDenotes st (wsL.take i.toNat) valsL)
    (hvalsEq : ∀ k, k < i.toNat → valsL.getD k 0 = P.getD (2 * k) 0) :
    (i + 1#64).toNat = i.toNat + 1 ∧
    (wsL.set i.toNat elem).length = qlen ∧
    (valsL ++ [P[2 * i.toNat]'(by omega)]).length = (i + 1#64).toNat ∧
    BigIntListDenotes st ((wsL.set i.toNat elem).take (i + 1#64).toNat)
      (valsL ++ [P[2 * i.toNat]'(by omega)]) ∧
    (∀ k, k < (i + 1#64).toNat →
      (valsL ++ [P[2 * i.toNat]'(by omega)]).getD k 0 = P.getD (2 * k) 0) := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
  have htake : (wsL.set i.toNat elem).take (i.toNat + 1) = wsL.take i.toNat ++ [elem] := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2; simp only [List.length_take, List.length_set, hwsLLen] at hk1
    by_cases hlt : k < i.toNat
    · rw [List.getElem_take, List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
    · have hkEq : k = i.toNat := by omega
      subst hkEq; rw [List.getElem_take, List.getElem_set_self,
        List.getElem_append_right (by simp; omega)]; simp
  have hdenNew : BigIntListDenotes st ((wsL.set i.toNat elem).take (i.toNat + 1))
      (valsL ++ [P[2 * i.toNat]'(by omega)]) := by
    rw [htake]; exact BigIntListDenotes.append hdenL ⟨hdenElem, trivial⟩
  refine ⟨hi1, by simp [hwsLLen], by simp [hvalsLen, hi1], by
    rw [hi1]; exact hdenNew, fun k hk => ?_⟩
  rw [hi1] at hk
  by_cases hklt : k < i.toNat
  · have hkL : k < valsL.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkL]
    simpa [List.getD_eq_getElem?_getD] using hvalsEq k hklt
  · have hkEq : k = i.toNat := by omega
    subst hkEq
    simp [List.getD_eq_getElem?_getD, hvalsLen,
      List.getElem?_eq_getElem (show 2 * i.toNat < P.length by omega)]

theorem quad_even_qpack_step {st : PoolState} {P : FmpzPoly} {qpPtr qBuf : BitVec 64}
    {qlen : Nat} {wsL : List (BitVec 64)} {valsL : List Int} {dQ : BitVec 64 → Prop}
    {R' : Mem 64 → Prop} {mL : Mem 64}
    (hqLt : qlen < 2 ^ 58) (hqPos : 3 ≤ qlen) (h2q : 2 * (qlen - 1) = P.length - 1)
    (hPne : P ≠ []) (hPnorm : zPolyIsNormal P)
    (hwsLLen : wsL.length = qlen) (hvalsLenQ : valsL.length = qlen)
    (hdenL : BigIntListDenotes st (wsL.take qlen) valsL)
    (hvalsEq : ∀ k, k < qlen → valsL.getD k 0 = P.getD (2 * k) 0)
    (hdomQ : ∀ k, dQ k ↔ inRange qpPtr 24 k ∨ inRange qBuf (8 * qlen) k)
    (hmL : (cell64 qpPtr qBuf ⋆ cell64 (qpPtr + 8#64) 0#64 ⋆
      cell64 (qpPtr + 16#64) (BitVec.ofNat 64 qlen) ⋆ array64 qBuf wsL ⋆ R') mL) :
    let mW := storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)
    storeOk mL i64 (qpPtr + 8#64) ∧
    ∃ cQ : BitVec 64,
      loadVal mW i64 qpPtr = some cQ ∧
      loadVal mW i64 (cQ + (BitVec.ofNat 64 qlen - 1#64) * 8) = some (wsL[qlen - 1]'(by omega)) ∧
      BigInt.Denotes st (wsL[qlen - 1]'(by omega)) (valsL[qlen - 1]'(by omega)) ∧
      (WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆ R') mW := by
  have hQnorm : zPolyIsNormal valsL := by
    have hQne : valsL ≠ [] := fun h0 => by simp [h0] at hvalsLenQ; omega
    apply quad_zPolyIsNormal_of_last_body valsL hQne
    rw [List.getLast_eq_getElem]
    have hlast := hvalsEq (qlen - 1) (by omega)
    have hPlast := zPolyIsNormal_last_ne_zero hPnorm hPne
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hlast
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hPlast
    simp only [Option.getD_some, hvalsLenQ] at hlast hPlast ⊢
    rw [hlast, h2q]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show P.length - 1 < P.length by
      omega)]
      using hPlast
  obtain ⟨hokL, hmQ⟩ := store_cell64 (BitVec.ofNat 64 qlen)
    (by framecalc using hmL : (cell64 (qpPtr + 8#64) 0#64 ⋆ _) mL)
  have hQpack := q_fmpzPolyAtCap_withDom_pack
    (m := storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen))
    (p := qpPtr) (cPtr := qBuf) (d := dQ) (hs := wsL) (P := valsL) (tail := []) (alloc := qlen)
    hQnorm (by omega) (by simp [hwsLLen]) (by omega)
    (by have h := hdenL; rw [List.take_of_length_le (by omega)] at h; exact h)
    hdomQ (by simp only [List.append_nil, hvalsLenQ]; framecalc using hmQ)
  have hQdenLast : BigInt.Denotes st (wsL[qlen - 1]'(by omega)) (valsL[qlen - 1]'(by omega)) := by
    have h := hdenL; rw [List.take_of_length_le (by omega)] at h
    exact BigIntListDenotes.getElem h (qlen - 1) (by omega) (by omega)
  have hqLast8 : (BitVec.ofNat 64 qlen - 1#64) * 8 = BitVec.ofNat 64 (8 * (qlen - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 qlen := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h1Le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hqReads :=
    fmpzPolyAtCap_reads (m := storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)) (by
    have h1 := withDom_elim (by framecalc using hQpack :
      (WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆ _)
        (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)))
    framecalc using h1 : (FmpzPolyAtCap st qpPtr valsL qlen ⋆ _) _)
  obtain ⟨cQ, _, _, _, _, _, _, _, hldCQ, _, _, _⟩ := hqReads
  have hcEq : cQ = qBuf := by
    have h1 := loadVal_cell64 (by framecalc using hmQ : (cell64 qpPtr qBuf ⋆ _)
      (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)))
    rw [hldCQ] at h1; exact Option.some.inj h1
  have hqElemLoad : loadVal (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)) i64
      (cQ + (BitVec.ofNat 64 qlen - 1#64) * 8) = some (wsL[qlen - 1]'(by omega)) := by
    rw [hqLast8, hcEq]
    exact loadVal_array64 (i := qlen - 1) (by omega)
      (by framecalc using hmQ : (array64 qBuf wsL ⋆ _)
        (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)))
  exact ⟨hokL, cQ, hldCQ, hqElemLoad, hQdenLast, hQpack⟩

theorem quad_even_finish_red {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar ar1 ar2 : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP dQ dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : QuadTryPost ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar dP z0 R Q)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfAr : ar.Wf) (hwfAr2 : ar2.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hExtAr2 : ar1.Extends ar2) (hPne : P ≠ []) (hroot : evalZPolyC P z0 = (0, 0))
    (hcon : vz.contains z0) (huniq : ∀ w, vz.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hcov2 : ∀ k, ((dQ k ∨ dF k) ∨ ar2.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) k)
    {redJ : BitVec 64} {mJ : Mem 64}
    (hInv :
      QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
        allocP dP dQ dF vz z0 R redJ mJ) :
    storeOk mJ i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64) ∧
    let mS :=
      storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap)
    (redJ = 0#64 → storeOk mS i64 (arenaPtr + 8#64) ∧
      Q (1#64, ()) (storeMem mS i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))) ∧
    (redJ = 1#64 → ∃ (stJ : PoolState) (Fac : FmpzPoly),
      stJ.Wf ∧ st.Extends stJ ∧ Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar2 scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dF ⋆ MemDom dQ ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mS) := by
  rcases hInv with ⟨stJ, used, Fac, h01, hwfJ, hExtJ, hleU, h1R, h0R⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0R rfl
    obtain ⟨hok1, hok2, hmS⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos hscrFit hleU
      (by framecalc using hm0)
    obtain ⟨hok3, hmA⟩ := qqbarCtxPtrs_release_frame (ar0 := ar)
      (m :=
        storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
          (BitVec.ofNat 64 scrCap))
      hwfAr2 (hExtAr2.1.trans hExtAr1.1) (hExtAr2.2.1.trans hExtAr1.2.1)
      (Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1) hcov2 (by framecalc using hmS)
    exact ⟨hok1, hok2, fun _ => ⟨hok3, (hQ 1#64 stJ ar allocP dP P vz _ (Or.inr rfl)
      hwfJ hExtJ hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1
      rfl hPne hroot hcon huniq (by framecalc using hmA)⟩, fun h => absurd h (by decide)⟩
  · obtain ⟨hFne, hFrt, hFu, hm1⟩ := h1R rfl
    obtain ⟨hok1, hok2, hmS⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos hscrFit hleU
      (by framecalc using hm1)
    exact ⟨hok1, hok2, fun h => absurd h (by decide),
      fun _ => ⟨stJ, Fac, hwfJ, hExtJ, hFne, hFrt, hFu, by framecalc using hmS⟩⟩

theorem quad_even_commit_wp {Γ : Env}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr savedTop : BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {dP dQ dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mJ : Mem 64} {redJ : BitVec 64}
    (hQ : QuadTryPost ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar dP z0 R Q)
    (hwfAr0 : ar.clearRetired.Wf) (hwfAr2 : ar2.Wf)
    (htopMod : savedTop.toNat = ar.top)
    (htopLe2 : ar.top ≤ ar2.top) (harTop8 : ar.top % 8 = 0)
    (hSavedEq : ArenaState.mk ar2.bufPtr savedTop.toNat ar2.cap (fun _ => False) = ar.clearRetired)
    (hcon : vz.contains z0)
    (hcov2 : ∀ k, ((dQ k ∨ dF k) ∨ ar2.retired k) ↔
      inRange (ar2.bufPtr + BitVec.ofNat 64 savedTop.toNat) (ar2.top - savedTop.toNat) k)
    (hred1 : redJ = 1#64)
    (hR1 : redJ = 1#64 → ∃ (stJ : PoolState) (Fac : FmpzPoly),
      stJ.Wf ∧ st.Extends stJ ∧ Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar2 scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dF ⋆ MemDom dQ ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
      (Arg.var ctx, Arg.var pPtr, Arg.var facPtr, Arg.var savedTop, ())
      fun rc => Expr.ret (Arg.var rc.fst, ())) mJ := by
  obtain ⟨stJ, Fac, hwfJ, hExtJ, hFne, hFrt, hFu, hmS⟩ := hR1 hred1
  have hpS := withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocP)
    (fun _ h => fmpzPolyAtCap_to_slotCap h)
    (by framecalc using hmS : (WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ _) mJ)
  have hfAt := withDom_mono_pred (P' := FmpzPolyAt stJ facPtr Fac)
    (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hpS : (WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dF ⋆ _) mJ)
  refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stJ, ar2,
    Fac, allocP, dP, dQ, _, hwfJ, hwfAr2, by rw [htopMod]; exact htopLe2,
    by rw [htopMod]; exact harTop8,
    Or.inl ⟨dF, fun k => by
      simpa [ArenaState.clearRetired, or_assoc, or_comm, or_left_comm] using hcov2 k,
      by framecalc using hfAt⟩,
    fun rcC arC allocC dPC m5 _ hwfArC hExtArC hConsC _ =>
      ⟨fun h1C hm5 => ?_, fun h0C _ _ hm5 => ?_⟩⟩
  · subst h1C; rw [hSavedEq] at hExtArC hConsC; dsimp only; wp_unfold
    obtain ⟨hwfArF, hExtArF, hConsF, hm5ret⟩ :=
      q_factor_qqbarCtx_restore_retired hwfArC hExtArC hConsC
      (by framecalc using hm5 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arC scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m5)
    exact (hQ 1#64 stJ _ allocC dPC Fac vz m5 (Or.inr rfl) hwfJ hExtJ hwfArF hExtArF hConsF).1
      rfl hFne hFrt hcon hFu (by framecalc using hm5ret)
  · subst h0C; rw [hSavedEq] at hm5; dsimp only; wp_unfold
    obtain ⟨hwfArF, hExtArF, hConsF, hm5ret⟩ := q_factor_qqbarCtx_restore_retired hwfAr0
      (ArenaState.Extends.refl ar.clearRetired) (ArenaState.Conserves.refl ar.clearRetired dP)
      (by framecalc using hm5 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar.clearRetired scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m5)
    have hzS := q_acbAt_to_slot_sep (by framecalc using hm5ret : (AcbAt stJ zPtr vz ⋆ _) m5)
    exact (hQ 0#64 stJ _ allocP dP [] (.indet, .indet) m5 (Or.inl rfl)
      hwfJ hExtJ hwfArF hExtArF hConsF).2 rfl (by framecalc using hzS)

theorem quad_even_r_fail_0 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen used : Nat} {st : PoolState} {ar ar2 : ArenaState} {P valsL : FmpzPoly}
    {allocP : Nat} {dP dQ dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hcap58 : scrCap - used < 2 ^ 58) (hscrPos : 0 < (scrPtr + BitVec.ofNat 64 used).toNat)
    (hscrFit : (scrPtr + BitVec.ofNat 64 used).toNat + (scrCap - used) < 2 ^ 64)
    (hwfSt : st.Wf) (hle : used ≤ scrCap)
    (hm4 : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 used) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - used)) ⋆
      region (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
      region scrPtr used ⋆ BiPool.At poolPtr st ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar2 ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m4) :
    QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
      allocP dP dQ dF vz z0 R 0#64 m4 := by
  have hctx := qqbarCtxPtrs_pack (m := m4) hcap58 hscrPos hscrFit (by framecalc using hm4)
  have hdQ := q_factor_fmpzPolyAtCap_to_memDom
    (by framecalc using hctx : (WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆ _) m4)
  have hdF := sep_mono (P' := MemDom dF) (fun _ h => h.2)
    (by framecalc using hdQ : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ _) m4)
  have hdm := q_factor_memDom_merge (by framecalc using hdF : (MemDom dQ ⋆ MemDom dF ⋆ _) m4)
  exact ⟨st, used, [], Or.inl rfl, hwfSt, PoolState.Extends.refl st, hle,
    fun h => absurd h (by decide), fun _ => by framecalc using hdm⟩

theorem quad_even_drop96 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen : Nat} {st stD : PoolState} {ar ar2 : ArenaState} {P valsL : FmpzPoly}
    {allocP : Nat} {dP dQ dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {mD : Mem 64}
    (hwfD : stD.Wf) (hExtD : st.Extends stD) (h96Le : 96 ≤ scrCap)
    (hmD :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stD ar2 (scrPtr + 96#64) (scrCap - 96) ⋆
      AcbSlot scrPtr ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      WithDom (FmpzPolyAtCap stD qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap stD pPtr P allocP) dP ⋆ AcbAt stD zPtr vz ⋆ R) mD) :
    QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
      allocP dP dQ dF vz z0 R 0#64 mD := by
  have r1 := sep_mono (P' := region scrPtr 80) (fun _ h => q_acbSlot_to_region80 h)
    (by framecalc using hmD : (AcbSlot scrPtr ⋆ _) mD)
  have r2 := sep_mono (P' := region (scrPtr + 80#64) 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using r1 : (BigRat.Slot (scrPtr + 80#64) ⋆ _) mD)
  have r96 := region_merge_step (m := mD) (a := 80) (b := 16) (by decide)
    (by framecalc using r2 : (region scrPtr 80 ⋆ region (scrPtr + 80#64) 16 ⋆ _) mD)
  have hdQ := q_factor_fmpzPolyAtCap_to_memDom
    (by framecalc using r96 : (WithDom (FmpzPolyAtCap stD qpPtr valsL qlen) dQ ⋆ _) mD)
  have hdF := sep_mono (P' := MemDom dF) (fun _ h => h.2)
    (by framecalc using hdQ : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ _) mD)
  have hdm := q_factor_memDom_merge (by framecalc using hdF : (MemDom dQ ⋆ MemDom dF ⋆ _) mD)
  exact ⟨stD, 96, [], Or.inl rfl, hwfD, hExtD, h96Le,
    fun h => absurd h (by decide), fun _ => by framecalc using hdm⟩

theorem quad_even_fpack {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen : Nat} {st st1 st2 st3 : PoolState} {ar ar2 : ArenaState} {P valsL : FmpzPoly}
    {allocP : Nat} {dP dQ dF : BitVec 64 → Prop} {vz : AcbVal} {vz2 : AcbVal}
    {qR : Rat} {wsF : List (BitVec 64)} {nnum : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64}
    (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hwsFLen : wsF.length = 3)
    (hDenNeg : BigInt.Denotes st3 nnum (-qR.num))
    (hm7 :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar2 (scrPtr + 96#64) (scrCap - 96) ⋆
      ArbAt st2 scrPtr vz2.1 ⋆ ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆
      BigRat.AtRat st2 (scrPtr + 80#64) qR ⋆
      WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st1 zPtr vz ⋆ R) m7) :
    ∃ (fBuf rnH7 rdH7 : BitVec 64),
      loadVal m7 i64 facPtr = some fBuf ∧
      storeOk m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) ∧
      loadVal (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 facPtr = some fBuf ∧
      storeOk (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
        BitVec.ofNat 64 (8 * 1)) ∧
      loadVal
        (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
          BitVec.ofNat 64 (8 * 1)) 1#64) i64 facPtr = some fBuf ∧
      loadVal
        (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
          BitVec.ofNat 64 (8 * 1)) 1#64) i64 ((scrPtr + 80#64) + 8#64) = some rdH7 ∧
      storeOk
        (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
          BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) ∧
      storeOk
        (storeMem
          (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
            BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) rdH7) i64 (facPtr +
              8#64) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar2 (scrPtr + 96#64) (scrCap - 96) ⋆
       ArbAt st2 scrPtr vz2.1 ⋆ ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆
       cell64 (scrPtr + 80#64) rnH7 ⋆ cell64 ((scrPtr + 80#64) + 8#64) rdH7 ⋆
       WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆
       WithDom (FmpzPolyAtCap st3 facPtr [-qR.num, 0, (qR.den : Int)] 3) dF ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ AcbAt st3 zPtr vz ⋆ R)
        (storeMem
          (storeMem
            (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
              BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) rdH7) i64
                (facPtr + 8#64) 3#64) := by
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  have hExt13 := PoolState.Extends.trans hExt12 hExt3
  obtain ⟨fBuf, _, hfLt, hdomF, hfFlat⟩ := q_fmpzPolyBufAt_withDom_unpack
    (by framecalc using hm7 : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ _) m7)
  have hm7r := sep_mono (P' := BigRat.AtRat st3 (scrPtr + 80#64) qR)
    (fun _ h => BigRat.AtRat.mono hExt3 h)
    (by framecalc using hfFlat : (BigRat.AtRat st2 (scrPtr + 80#64) qR ⋆ _) m7)
  obtain ⟨rnH7, rdH7, _, hrdDen7, hrC7⟩ := q_factor_bigRatAt_unpack
    (by framecalc using hm7r : (BigRat.AtRat st3 (scrPtr + 80#64) qR ⋆ _) m7)
  obtain ⟨hok0, ms0⟩ := store_array64 (i := 0) nnum (by omega)
    (by framecalc using hrC7 : (array64 fBuf wsF ⋆ _) m7)
  obtain ⟨hok1, ms1⟩ := store_array64 (i := 1) 1#64 (by simp; omega)
    (by framecalc using ms0 :
      (array64 fBuf (wsF.set 0 nnum) ⋆ _) (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum))
  obtain ⟨hok2, ms2⟩ := store_array64 (i := 2) rdH7 (by simp; omega)
    (by framecalc using ms1 :
      (array64 fBuf ((wsF.set 0 nnum).set 1 1#64) ⋆ _)
        (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
          BitVec.ofNat 64 (8 * 1)) 1#64))
  obtain ⟨hokL, ms3⟩ := store_cell64 3#64
    (by framecalc using ms2 :
      (cell64 (facPtr + 8#64) 0#64 ⋆ _)
        (storeMem
          (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
            BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) rdH7))
  have hwsF3 : ((wsF.set 0 nnum).set 1 1#64).set 2 rdH7 = [nnum, 1#64, rdH7] ++ wsF.drop 3 := by
    rcases wsF with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hwsFLen ⊢
  have hqDenNz : (qR.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr qR.den_nz
  have hFpack := q_fmpzPolyAtCap_withDom_pack
    (m :=
      storeMem
        (storeMem
          (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
            BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) rdH7) i64 (facPtr +
              8#64) 3#64)
    (p := facPtr) (cPtr := fBuf) (d := dF)
    (hs := [nnum, 1#64, rdH7]) (P := [-qR.num, 0, (qR.den : Int)]) (tail := wsF.drop 3) (alloc := 3)
    (q_factor_zPolyIsNormal_three hqDenNz) rfl (by simp; omega) (by decide)
    ⟨hDenNeg, BigInt.Denotes.zero st3, hrdDen7, trivial⟩ (by intro k; rw [← hwsFLen]; exact hdomF k)
    (by rw [← hwsF3]; framecalc using ms3)
  have hp3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt13 h)
    (by framecalc using hFpack :
      (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _)
        (storeMem
          (storeMem
            (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
              BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) rdH7) i64
                (facPtr + 8#64) 3#64))
  have hz3 := sep_mono (P' := AcbAt st3 zPtr vz)
    (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExt2 hExt3) h)
    (by framecalc using hp3 :
      (AcbAt st1 zPtr vz ⋆ _)
        (storeMem
          (storeMem
            (storeMem (storeMem m7 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) nnum) i64 (fBuf +
              BitVec.ofNat 64 (8 * 1)) 1#64) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) rdH7) i64
                (facPtr + 8#64) 3#64))
  refine ⟨fBuf, rnH7, rdH7, loadVal_cell64 (by framecalc using hrC7),
    hok0, loadVal_cell64 (by framecalc using ms0), hok1,
    loadVal_cell64 (by framecalc using ms1), loadVal_cell64 (by framecalc using ms1),
    hok2, hokL, by framecalc using hz3⟩

theorem quad_even_verdiv_wp {rs : List Ty} {Γ : Env}
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr wpArg : BitVec 64}
    {scrCap qlen : Nat} {st st1 st2 st3 : PoolState} {ar ar2 : ArenaState}
    {P valsL : FmpzPoly} {allocP : Nat} {dP dQ dF : BitVec 64 → Prop}
    {vz vz2 : AcbVal} {z0 : CComplex} {qR : Rat} {rnH7 rdH7 : BitVec 64}
    {R : Mem 64 → Prop} {mS : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf3 : st3.Wf) (hwfAr2 : ar2.Wf)
    (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (h96Le : 96 ≤ scrCap) (hroot : evalZPolyC P z0 = (0, 0))
    (hcon : vz.contains z0) (huniq : ∀ w, vz.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hmS :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar2 (scrPtr + 96#64) (scrCap - 96) ⋆
      ArbAt st2 scrPtr vz2.1 ⋆ ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆
      cell64 (scrPtr + 80#64) rnH7 ⋆ cell64 ((scrPtr + 80#64) + 8#64) rdH7 ⋆
      WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyAtCap st3 facPtr [-qR.num, 0, (qR.den : Int)] 3) dF ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ AcbAt st3 zPtr vz ⋆ R) mS)
    (hCont : ∀ rcV m8,
      QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
        allocP dP dQ dF vz z0 R rcV m8 →
      wp Γ Q X (k (rcV, ())) m8) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_verify_factor_div"
      (Arg.var ctx, Arg.var pPtr, Arg.var facPtr, Arg.var zPtr, Arg.var wpArg, ()) k) mS := by
  have hExt13 := PoolState.Extends.trans (PoolState.Extends.trans hExt1 hExt2) hExt3
  refine wp_call_spec hVerDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr + 96#64, scrCap - 96, st3, ar2,
    P, [-qR.num, 0, (qR.den : Int)], allocP, 3, dP, dF, vz, _,
    hwf3, hwfAr2, by framecalc using hmS,
    fun rcV st4 m8 h01V hwf4 hExt4 hVerSnd hm8 => ?_⟩
  have hExt14 := PoolState.Extends.trans hExt13 hExt4
  have hz2s := q_acbSlot_pack (by
    have s1 := q_arbAt_to_slot_sep (by framecalc using hm8 : (ArbAt st2 scrPtr vz2.1 ⋆ _) m8)
    have s2 :=
      q_arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆ _) m8)
    framecalc using s2 : (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ _) m8)
  have r1 := sep_mono (P' := region scrPtr 80) (fun _ h => q_acbSlot_to_region80 h)
    (by framecalc using hz2s : (AcbSlot scrPtr ⋆ _) m8)
  have r2a := sep_mono (P' := region (scrPtr + 80#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r1 : (cell64 (scrPtr + 80#64) rnH7 ⋆ _) m8)
  have r2b := sep_mono (P' := region (scrPtr + 80#64 + 8#64) 8) (fun _ h => cell64_to_region h)
    (by framecalc using r2a : (cell64 (scrPtr + 80#64 + 8#64) rdH7 ⋆ _) m8)
  have r2 := region_merge_step (m := m8) (a := 8) (b := 8) (by decide)
    (by framecalc using r2b : (region (scrPtr + 80#64) 8 ⋆ region (scrPtr + 80#64 + 8#64) 8 ⋆ _) m8)
  have r96 := region_merge_step (m := m8) (a := 80) (b := 16) (by decide)
    (by framecalc using r2 : (region scrPtr 80 ⋆ region (scrPtr + 80#64) 16 ⋆ _) m8)
  have hdQ := q_factor_fmpzPolyAtCap_to_memDom
    (by framecalc using r96 : (WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆ _) m8)
  rcases h01V with rfl | rfl
  · have hdF := q_factor_fmpzPolyAtCap_to_memDom
      (by framecalc using hdQ : (WithDom (FmpzPolyAtCap st4 facPtr _ 3) dF ⋆ _) m8)
    have hdm := q_factor_memDom_merge (by framecalc using hdF : (MemDom dQ ⋆ MemDom dF ⋆ _) m8)
    exact hCont 0#64 m8 ⟨st4, 96, [], Or.inl rfl, hwf4, hExt14, h96Le,
      (fun h => by cases h), fun _ => by framecalc using hdm⟩
  · obtain ⟨hFne, Cof, hMul, hCofNz⟩ := hVerSnd rfl
    obtain ⟨hFne', hFrt, hFu⟩ := quad_verified_iso_body hFne hMul hCofNz hroot hcon huniq
    exact hCont 1#64 m8 ⟨st4, 96, [-qR.num, 0, (qR.den : Int)], Or.inr rfl, hwf4, hExt14,
      h96Le, fun _ => ⟨hFne', hFrt, hFu, by framecalc using hdQ⟩, (fun h => by cases h)⟩

theorem quad_even_bineg_fail {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen : Nat} {st st1 st2 st3 : PoolState} {ar ar2 : ArenaState}
    {P valsL : FmpzPoly} {allocP : Nat} {dP dQ dF : BitVec 64 → Prop}
    {vz vz2 : AcbVal} {z0 : CComplex} {qR : Rat} {wsF : List (BitVec 64)}
    {R : Mem 64 → Prop} {m7 : Mem 64}
    (hs2 : scrCap - 96 < 2 ^ 58 ∧ 0 < (scrPtr + 96#64).toNat ∧
      (scrPtr + 96#64).toNat + (scrCap - 96) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hExt3 : st2.Extends st3) (h96Le : 96 ≤ scrCap)
    (hm7 : (AcbCtxPtrs arbPtr poolPtr st3 (scrPtr + 96#64) (scrCap - 96) ⋆
      ArbAt st2 scrPtr vz2.1 ⋆ ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆
      BigRat.AtRat st2 (scrPtr + 80#64) qR ⋆
      WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar2 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st1 zPtr vz ⋆ R) m7) :
    QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
      allocP dP dQ dF vz z0 R 0#64 m7 := by
  have hExt13 := PoolState.Extends.trans (PoolState.Extends.trans hExt1 hExt2) hExt3
  have hz2s := q_acbSlot_pack (by
    have s1 := q_arbAt_to_slot_sep (by framecalc using hm7 : (ArbAt st2 scrPtr vz2.1 ⋆ _) m7)
    have s2 :=
      q_arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆ _) m7)
    framecalc using s2 : (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ _) m7)
  have hrs := sep_mono (P' := BigRat.Slot (scrPtr + 80#64)) (fun _ h => q_bigRatAtRat_to_slot h)
    (by framecalc using hz2s : (BigRat.AtRat st2 (scrPtr + 80#64) qR ⋆ _) m7)
  have hq3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 qpPtr valsL qlen) dQ)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
    (by framecalc using hrs : (WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆ _) m7)
  have hp3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt13 h)
    (by framecalc using hq3 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m7)
  have hz3 := sep_mono (P' := AcbAt st3 zPtr vz)
    (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExt2 hExt3) h)
    (by framecalc using hp3 : (AcbAt st1 zPtr vz ⋆ _) m7)
  unfold AcbCtxPtrs at hz3
  have hctx7 := qqbarCtxPtrs_pack (m := m7) hs2.1 hs2.2.1 hs2.2.2 (by framecalc using hz3)
  exact quad_even_drop96 hwf3 hExt13 h96Le (by framecalc using hctx7)

theorem quad_even_findrat_fail {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen : Nat} {st st1 st2 : PoolState} {ar ar2 : ArenaState}
    {P valsL : FmpzPoly} {allocP : Nat} {dP dQ dF : BitVec 64 → Prop}
    {vz vz2 : AcbVal} {z0 : CComplex} {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwf2 : st2.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (h96Le : 96 ≤ scrCap)
    (hm6 : (ArbCtxPtrs arbPtr poolPtr st2 (scrPtr + 96#64) (scrCap - 96) ⋆
      ArbAt st2 scrPtr vz2.1 ⋆ ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      WithDom (FmpzPolyAtCap st2 qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar2 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st1 zPtr vz ⋆ R) m6) :
    QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
      allocP dP dQ dF vz z0 R 0#64 m6 := by
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  have hz2s := q_acbSlot_pack (by
    have s1 := q_arbAt_to_slot_sep (by framecalc using hm6 : (ArbAt st2 scrPtr vz2.1 ⋆ _) m6)
    have s2 :=
      q_arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st1 (scrPtr + 40#64) vz2.2 ⋆ _) m6)
    framecalc using s2 : (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ _) m6)
  have hp2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
    (by framecalc using hz2s : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m6)
  have hz2 := sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h => q_acbAt_mono hExt2 h)
    (by framecalc using hp2 : (AcbAt st1 zPtr vz ⋆ _) m6)
  have hctx6 := q_factor_qqbarCtx_of_arbCtx (m := m6) (by framecalc using hz2)
  exact quad_even_drop96 hwf2 hExt12 h96Le (by framecalc using hctx6)

theorem quad_even_con0_fail {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen : Nat} {st st1 : PoolState} {ar ar2 : ArenaState}
    {P valsL : FmpzPoly} {allocP : Nat} {dP dQ dF : BitVec 64 → Prop}
    {vz vz2 : AcbVal} {z0 : CComplex} {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hs2 : scrCap - 96 < 2 ^ 58 ∧ 0 < (scrPtr + 96#64).toNat ∧
      (scrPtr + 96#64).toNat + (scrCap - 96) < 2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (h96Le : 96 ≤ scrCap)
    (hm5 : (AcbCtxPtrs arbPtr poolPtr st1 (scrPtr + 96#64) (scrCap - 96) ⋆
      AcbAt st1 scrPtr vz2 ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar2 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st1 zPtr vz ⋆ R) m5) :
    QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
      allocP dP dQ dF vz z0 R 0#64 m5 := by
  have hz2s := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st1 scrPtr vz2 ⋆ _) m5)
  have hq1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 qpPtr valsL qlen) dQ)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hz2s : (WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆ _) m5)
  have hp1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hq1 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m5)
  have hctx5 := qqbarCtxPtrs_pack (m := m5) hs2.1 hs2.2.1 hs2.2.2
    (by unfold AcbCtxPtrs at hp1; framecalc using hp1)
  exact quad_even_drop96 hwf1 hExt1 h96Le (by framecalc using hctx5)

theorem quad_even_mul_fail {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr qpPtr facPtr scrPtr :
  BitVec 64}
    {scrCap qlen : Nat} {st st1 : PoolState} {ar ar2 : ArenaState}
    {P valsL : FmpzPoly} {allocP : Nat} {dP dQ dF : BitVec 64 → Prop}
    {vz : AcbVal} {z0 : CComplex} {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hs2 : scrCap - 96 < 2 ^ 58 ∧ 0 < (scrPtr + 96#64).toNat ∧
      (scrPtr + 96#64).toNat + (scrCap - 96) < 2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (h96Le : 96 ≤ scrCap)
    (hm5 : (AcbCtxPtrs arbPtr poolPtr st1 (scrPtr + 96#64) (scrCap - 96) ⋆
      AcbSlot scrPtr ⋆ BigRat.Slot (scrPtr + 80#64) ⋆
      WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar2 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st1 zPtr vz ⋆ R) m5) :
    QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar2 P
      allocP dP dQ dF vz z0 R 0#64 m5 := by
  have hq1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 qpPtr valsL qlen) dQ)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hm5 : (WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆ _) m5)
  have hp1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hq1 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m5)
  have hctx5 := qqbarCtxPtrs_pack (m := m5) hs2.1 hs2.2.1 hs2.2.2
    (by unfold AcbCtxPtrs at hp1; framecalc using hp1)
  exact quad_even_drop96 hwf1 hExt1 h96Le (by framecalc using hctx5)

/-! ## 3. Factored Invariants & Helpers for `qqbar_try_complex_quad_factor` (`46`) -/

@[expose] def QuadComplexRedCInv (ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64)
    (scrCap : Nat) (st : PoolState) (ar ar1 : ArenaState) (P : FmpzPoly)
    (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex)
    (R : Mem 64 → Prop) (redJ : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (used : Nat) (dDead : BitVec 64 → Prop) (Fac : FmpzPoly),
    (redJ = 0#64 ∨ redJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
    (∀ k,
      (dDead k ∨ ar1.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
    (redJ = 1#64 → Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar1
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dDead ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) ∧
    (redJ = 0#64 →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar1
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       MemDom dDead ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ)

@[expose] def QuadFacSlot (facPtr : BitVec 64) : Mem 64 → Prop :=
  if facPtr = 0#64 then emp
  else fun m' => ∃ wsF : List (BitVec 64), wsF.length = 3 ∧
    WithDom (FmpzPolyBufAt facPtr 0 wsF) (inRange facPtr (24 + 8 * 3)) m'

theorem quad_complex_redc_exit {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : QuadTryPost ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar dP z0 R Q)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfAr : ar.Wf) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hPne : P ≠ []) (hroot : evalZPolyC P z0 = (0, 0)) (hcon : vz.contains z0)
    (huniq : ∀ w, vz.contains w → evalZPolyC P w = (0, 0) → w = z0)
    {redJ : BitVec 64} {mJ : Mem 64}
    (hI :
      QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar
        ar1 P allocP dP vz z0 R redJ mJ) :
    storeOk mJ i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64) ∧
    let mS :=
      storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap)
    (redJ = 0#64 → storeOk mS i64 (arenaPtr + 8#64) ∧
      Q (1#64, ()) (storeMem mS i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))) ∧
    (redJ = 1#64 → ∃ (stJ : PoolState) (dDead : BitVec 64 → Prop) (Fac : FmpzPoly),
      stJ.Wf ∧ st.Extends stJ ∧ Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) ∧
      (∀ k,
        (dDead k ∨ ar1.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar1 scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dDead ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mS) := by
  rcases hI with ⟨stJ, used, dDead, Fac, h01, hwfJ, hExtJ, hleU, hcov, h1R, h0R⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0R rfl
    obtain ⟨hok1, hok2, hmS⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos hscrFit hleU
      (by framecalc using hm0)
    obtain ⟨hok3, hmA⟩ := qqbarCtxPtrs_release_frame (ar0 := ar)
      (m :=
        storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
          (BitVec.ofNat 64 scrCap))
      hwfAr1 hExtAr1.1 hExtAr1.2.1 hExtAr1.2.2.1 hcov (by framecalc using hmS)
    exact ⟨hok1, hok2, fun _ => ⟨hok3, (hQ 1#64 stJ ar allocP dP P vz _ (Or.inr rfl)
      hwfJ hExtJ hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1
      rfl hPne hroot hcon huniq (by framecalc using hmA)⟩, fun h => absurd h (by decide)⟩
  · obtain ⟨hFne, hFrt, hFu, hm1⟩ := h1R rfl
    obtain ⟨hok1, hok2, hmS⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos hscrFit hleU
      (by framecalc using hm1)
    exact ⟨hok1, hok2, fun h => absurd h (by decide),
      fun _ => ⟨stJ, dDead, Fac, hwfJ, hExtJ, hFne, hFrt, hFu, hcov, by framecalc using hmS⟩⟩

theorem quad_complex_commit_wp {Γ : Env}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr savedTop : BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar1 : ArenaState}
    {P : FmpzPoly} {dP : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mJ : Mem 64} {redJ : BitVec 64}
    (hQ : QuadTryPost ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar dP z0 R Q)
    (hwfAr0 : ar.clearRetired.Wf) (hwfAr1 : ar1.Wf)
    (htopMod : savedTop.toNat = ar.top)
    (htopLe1 : ar.top ≤ ar1.top) (harTop8 : ar.top % 8 = 0)
    (hExtAr1Buf : ar1.bufPtr = ar.bufPtr)
    (hSavedEq : ArenaState.mk ar1.bufPtr savedTop.toNat ar1.cap (fun _ => False) = ar.clearRetired)
    (hcon : vz.contains z0)
    (hred1 : redJ = 1#64)
    (hR1 : redJ = 1#64 → ∃ (stJ : PoolState) (dDead : BitVec 64 → Prop) (Fac : FmpzPoly),
      stJ.Wf ∧ st.Extends stJ ∧ Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) ∧
      (∀ k,
        (dDead k ∨ ar1.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar1 scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dDead ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
      (Arg.var ctx, Arg.var pPtr, Arg.var facPtr, Arg.var savedTop, ())
      fun rc => Expr.ret (Arg.var rc.fst, ())) mJ := by
  obtain ⟨stJ, dDead, Fac, hwfJ, hExtJ, hFne, hFrt, hFu, hcov, hmS⟩ := hR1 hred1
  have hpS := withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocP)
    (fun _ h => fmpzPolyAtCap_to_slotCap h)
    (by framecalc using hmS : (WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ _) mJ)
  have hfAt := withDom_mono_pred (P' := FmpzPolyAt stJ facPtr Fac)
    (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hpS : (WithDom (FmpzPolyAtCap stJ facPtr Fac 3) dDead ⋆ _) mJ)
  have hEmpF := sep_mono (P' := MemDom (fun _ => False)) (fun _ h => q_factor_memDom_emp h)
    (by framecalc using hfAt : (emp ⋆ _) mJ)
  refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stJ, ar1,
    Fac, allocP, dP, fun _ => False, _, hwfJ, hwfAr1, by rw [htopMod]; exact htopLe1,
    by rw [htopMod]; exact harTop8,
    Or.inl ⟨dDead, fun k => by
      rw [htopMod, hExtAr1Buf];
      simpa [ArenaState.clearRetired] using hcov k, by framecalc using hEmpF⟩,
    fun rcC arC allocC dPC m5 _ hwfArC hExtArC hConsC _ =>
      ⟨fun h1C hm5 => ?_, fun h0C _ _ hm5 => ?_⟩⟩
  · subst h1C; rw [hSavedEq] at hExtArC hConsC; dsimp only; wp_unfold
    obtain ⟨hwfArF, hExtArF, hConsF, hm5ret⟩ :=
      q_factor_qqbarCtx_restore_retired hwfArC hExtArC hConsC
      (by framecalc using hm5 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arC scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m5)
    exact (hQ 1#64 stJ _ allocC dPC Fac vz m5 (Or.inr rfl) hwfJ hExtJ hwfArF hExtArF hConsF).1
      rfl hFne hFrt hcon hFu (by framecalc using hm5ret)
  · subst h0C; rw [hSavedEq] at hm5; dsimp only; wp_unfold
    obtain ⟨hwfArF, hExtArF, hConsF, hm5ret⟩ := q_factor_qqbarCtx_restore_retired hwfAr0
      (ArenaState.Extends.refl ar.clearRetired) (ArenaState.Conserves.refl ar.clearRetired dP)
      (by framecalc using hm5 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ ar.clearRetired scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m5)
    have hzS := q_acbAt_to_slot_sep (by framecalc using hm5ret : (AcbAt stJ zPtr vz ⋆ _) m5)
    exact (hQ 0#64 stJ _ allocP dP [] (.indet, .indet) m5 (Or.inl rfl)
      hwfJ hExtJ hwfArF hExtArF hConsF).2 rfl (by framecalc using hzS)

theorem quad_complex_fac_slot_pack {facPtr : BitVec 64} {ar : ArenaState} {ar1 : ArenaState}
    {R' : Mem 64 → Prop} {m1 : Mem 64}
    (h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3)
    (hfacRes : (facPtr = 0#64 ∧
        ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False) ∧ R' m1) ∨
      (∃ (wsF : List (BitVec 64)),
        facPtr = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ facPtr ≠ 0#64 ∧
        ar1 =
          ar.clearRetired.bump (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat)) ∧
        wsF.length = (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) ∧
        (WithDom (FmpzPolyBufAt facPtr 0 wsF)
          (inRange facPtr (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat))) ⋆ R') m1)) :
    (QuadFacSlot facPtr ⋆ R') m1 := by
  rcases hfacRes with ⟨rfl, _, h⟩ | ⟨wsF, _, hne, _, hwsFL, h⟩
  · have hm : (emp ⋆ R') m1 := by framecalc using h
    unfold QuadFacSlot; simp only [↓reduceIte]; framecalc using hm
  · rw [h3Sz] at hwsFL h
    exact sep_mono (P' := QuadFacSlot facPtr)
      (fun _ hx => by unfold QuadFacSlot; simp only [hne, ↓reduceIte]; exact ⟨wsF, hwsFL, hx⟩) h

theorem quad_complex_fac_dead {facPtr : BitVec 64} {ar ar1 : ArenaState}
    {R' : Mem 64 → Prop} {m' : Mem 64}
    (h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3)
    (hfacRes : (facPtr = 0#64 ∧ ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False)) ∨
      (facPtr = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ facPtr ≠ 0#64 ∧
        ar1 =
          ar.clearRetired.bump (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat))))
    (hm' : (QuadFacSlot facPtr ⋆ R') m') :
    ∃ dDead : BitVec 64 → Prop,
      (∀ k,
        (dDead k ∨ ar1.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
      (MemDom dDead ⋆ R') m' := by
  unfold QuadFacSlot at hm'
  rcases hfacRes with ⟨rfl, hCons1⟩ | ⟨hfacEq, hfacNe, har1Eq⟩
  · simp only [↓reduceIte] at hm'
    exact ⟨fun _ => False,
      fun k => by simpa [ArenaState.clearRetired, ArenaState.Delta] using hCons1 k,
      sep_mono (P' := MemDom (fun _ => False)) (fun _ h => q_factor_memDom_emp h) hm'⟩
  · rw [h3Sz] at har1Eq; simp only [hfacNe, ↓reduceIte] at hm'
    exact ⟨inRange facPtr (24 + 8 * 3),
      fun k => by
        rw [har1Eq, hfacEq];
        simp only [ArenaState.bump, ArenaState.clearRetired, or_false, Nat.add_sub_cancel_left],
      sep_mono (P' := MemDom (inRange facPtr (24 + 8 * 3))) (fun _ ⟨_, _, h⟩ => h.2) hm'⟩

theorem quad_complex_sl_fail_pack {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap used : Nat} {st : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hcap58 : scrCap - used < 2 ^ 58) (hscrPos : 0 < (scrPtr + BitVec.ofNat 64 used).toNat)
    (hscrFit : (scrPtr + BitVec.ofNat 64 used).toNat + (scrCap - used) < 2 ^ 64)
    (hwfSt : st.Wf) (hle : used ≤ scrCap)
    (hDead : ∃ dDead : BitVec 64 → Prop,
      (∀ k,
        (dDead k ∨ ar1.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
      (MemDom dDead ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 used) ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - used)) ⋆
       region (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m3) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m3 := by
  obtain ⟨dDead, hcov, hmd⟩ := hDead
  have hctx := qqbarCtxPtrs_pack (m := m3) hcap58 hscrPos hscrFit (by framecalc using hmd)
  exact ⟨st, used, dDead, [], Or.inl rfl, hwfSt, PoolState.Extends.refl st, hle, hcov,
    fun h => absurd h (by decide), fun _ => by framecalc using hctx⟩

theorem quad_complex_fail256 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap : Nat} {st stF : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {allocP : Nat} {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {c0 c1 : BitVec 64} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hmF : (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) c0 ⋆ cell64 (scrPtr + 248#64) c1 ⋆
      MemDom dF ⋆ WithDom (FmpzPolyAtCap stF pPtr P allocP) dP ⋆ AcbAt stF zPtr vz ⋆ R) mF) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 mF := by
  have hr :=
    quad_arb6_collapse (p := scrPtr) (w0 := c0) (w1 := c1) (m := mF) (by framecalc using hmF)
  have hctx := q_factor_qqbarCtx_of_arbCtx (m := mF) (by framecalc using hr)
  exact ⟨stF, 256, dF, [], Or.inl rfl, hwfF, hExtF, h256Le, hcovF,
    fun h => absurd h (by decide), fun _ => by framecalc using hctx⟩

theorem quad_complex_failbuf256 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap : Nat} {st stF : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {allocP : Nat} {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {c0 c1 : BitVec 64} {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hmF : (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) c0 ⋆ cell64 (scrPtr + 248#64) c1 ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ WithDom (FmpzPolyAtCap stF pPtr P allocP) dP ⋆
      ArbAt stF zPtr vz.1 ⋆ ArbAt stF (zPtr + 40#64) vz.2 ⋆ R) mF) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 mF := by
  have hzp := q_acbAt_pack (by framecalc using hmF :
    (ArbAt stF zPtr vz.1 ⋆ ArbAt stF (zPtr + 40#64) vz.2 ⋆ _) mF)
  have hdF := sep_mono (P' := MemDom dF) (fun _ h => h.2)
    (by framecalc using hzp : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ _) mF)
  exact quad_complex_fail256 hwfF hExtF h256Le hcovF (by framecalc using hdF)

theorem quad_complex_arb_sqr_wp {rs : List Ty} {Γ : Env}
    (hArbSqr : Γ.Has "arb_sqr" arbSqrFullSpec)
    {arbPtr poolPtr dst src scrEnd wpArg : BitVec 64} {rem : Nat}
    {st : PoolState} {vsrc : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrEnd rem ⋆ ArbSlot dst ⋆ ArbAt st src vsrc ⋆ R) m)
    (hOk : ∀ st1 vdst m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs arbPtr poolPtr st1 scrEnd rem ⋆ ArbAt st1 dst vdst ⋆ ArbAt st1 src vsrc ⋆ R) m1 →
      wp Γ Q X (k (1#64, ())) m1)
    (hFail : ∀ st1 m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs arbPtr poolPtr st1 scrEnd rem ⋆ ArbSlot dst ⋆ ArbAt st1 src vsrc ⋆ R) m1 →
      wp Γ Q X (k (0#64, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_sqr"
      (Arg.var arbPtr, Arg.var dst, Arg.var src, Arg.var wpArg, ()) k) m := by
  obtain ⟨hne, hpre⟩ :=
    q_arbUnaryPre_of_disj (by framecalc using hm : (ArbSlot dst ⋆ ArbAt st src vsrc ⋆ _) m)
  refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrEnd, st, rem, vsrc, _, hwf, by framecalc using hpre,
    fun rc1 st1 va1 m1 _ hwf1 hExt1 => ⟨fun h1 _ _ hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1
    have hm1r := q_arbUnaryRest_of_disj hne
      (by framecalc using hm1 : (ArbUnaryRest st1 dst src vsrc ⋆ _) m1)
    exact hOk st1 va1 m1 hwf1 hExt1 (by framecalc using hm1r)
  · subst h0
    have hm1r := q_arbUnaryRest_of_disj hne
      (by framecalc using hm1 : (ArbUnaryRest st1 dst src vsrc ⋆ _) m1)
    exact hFail st1 m1 hwf1 hExt1 (by framecalc using hm1r)

theorem quad_complex_arb_add_wp {rs : List Ty} {Γ : Env}
    (hArbAdd : Γ.Has "arb_add" arbAddFullSpec)
    {arbPtr poolPtr dst s1 s2 scrEnd wpArg : BitVec 64} {rem : Nat}
    {st : PoolState} {v1 v2 : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrEnd rem ⋆ ArbSlot dst ⋆
      ArbAt st s1 v1 ⋆ ArbAt st s2 v2 ⋆ R) m)
    (hOk : ∀ st1 vdst m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs arbPtr poolPtr st1 scrEnd rem ⋆ ArbAt st1 dst vdst ⋆
       ArbAt st1 s1 v1 ⋆ ArbAt st1 s2 v2 ⋆ R) m1 →
      wp Γ Q X (k (1#64, ())) m1)
    (hFail : ∀ st1 m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs arbPtr poolPtr st1 scrEnd rem ⋆ ArbSlot dst ⋆
       ArbAt st1 s1 v1 ⋆ ArbAt st1 s2 v2 ⋆ R) m1 →
      wp Γ Q X (k (0#64, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
      (Arg.var arbPtr, Arg.var dst, Arg.var s1, Arg.var s2, Arg.var wpArg, ()) k) m := by
  have hne31 : dst ≠ s1 :=
    q_quad_arbSlot_arbAt_ne (by framecalc using hm : (ArbSlot dst ⋆ ArbAt st s1 v1 ⋆ _) m)
  have hne32 : dst ≠ s2 :=
    q_quad_arbSlot_arbAt_ne (by framecalc using hm : (ArbSlot dst ⋆ ArbAt st s2 v2 ⋆ _) m)
  have hne12 : s1 ≠ s2 :=
    q_quad_arbAt_arbAt_ne (by framecalc using hm : (ArbAt st s1 v1 ⋆ ArbAt st s2 v2 ⋆ _) m)
  refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrEnd, st, rem, v1, v2, _, hwf,
    by unfold ArbBinPre; simp only [hne31, hne32, hne12, ↓reduceIte]; framecalc using hm,
    fun rc3 st3 va3 m7 _ hwf3 hExt3 => ⟨fun h1 _ _ hm7 => ?_, fun h0 hm7 => ?_⟩⟩
  · subst h1; unfold ArbBinRest at hm7; simp only [hne31, hne32, hne12, ↓reduceIte] at hm7
    exact hOk st3 va3 m7 hwf3 hExt3 (by framecalc using hm7)
  · subst h0; unfold ArbBinRest at hm7; simp only [hne31, hne32, hne12, ↓reduceIte] at hm7
    exact hFail st3 m7 hwf3 hExt3 (by framecalc using hm7)

theorem quad_complex_arb_mul_wp {rs : List Ty} {Γ : Env}
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    {arbPtr poolPtr dst s1 s2 scrEnd wpArg : BitVec 64} {rem : Nat}
    {st : PoolState} {v1 v2 : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrEnd rem ⋆ ArbSlot dst ⋆
      ArbAt st s1 v1 ⋆ ArbAt st s2 v2 ⋆ R) m)
    (hOk : ∀ st1 vdst m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs arbPtr poolPtr st1 scrEnd rem ⋆ ArbAt st1 dst vdst ⋆
       ArbAt st1 s1 v1 ⋆ ArbAt st1 s2 v2 ⋆ R) m1 →
      wp Γ Q X (k (1#64, ())) m1)
    (hFail : ∀ st1 m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs arbPtr poolPtr st1 scrEnd rem ⋆ ArbSlot dst ⋆
       ArbAt st1 s1 v1 ⋆ ArbAt st1 s2 v2 ⋆ R) m1 →
      wp Γ Q X (k (0#64, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
      (Arg.var arbPtr, Arg.var dst, Arg.var s1, Arg.var s2, Arg.var wpArg, ()) k) m := by
  have hne31 : dst ≠ s1 :=
    q_quad_arbSlot_arbAt_ne (by framecalc using hm : (ArbSlot dst ⋆ ArbAt st s1 v1 ⋆ _) m)
  have hne32 : dst ≠ s2 :=
    q_quad_arbSlot_arbAt_ne (by framecalc using hm : (ArbSlot dst ⋆ ArbAt st s2 v2 ⋆ _) m)
  have hne12 : s1 ≠ s2 :=
    q_quad_arbAt_arbAt_ne (by framecalc using hm : (ArbAt st s1 v1 ⋆ ArbAt st s2 v2 ⋆ _) m)
  refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrEnd, st, rem, v1, v2, _, hwf,
    by unfold ArbBinPre; simp only [hne31, hne32, hne12, ↓reduceIte]; framecalc using hm,
    fun rc3 st3 va3 m7 _ hwf3 hExt3 => ⟨fun h1 _ _ hm7 => ?_, fun h0 hm7 => ?_⟩⟩
  · subst h1; unfold ArbBinRest at hm7; simp only [hne31, hne32, hne12, ↓reduceIte] at hm7
    exact hOk st3 va3 m7 hwf3 hExt3 (by framecalc using hm7)
  · subst h0; unfold ArbBinRest at hm7; simp only [hne31, hne32, hne12, ↓reduceIte] at hm7
    exact hFail st3 m7 hwf3 hExt3 (by framecalc using hm7)

theorem quad_complex_fpack {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st st7 st8 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {allocP : Nat} {dP dF : BitVec 64 → Prop} {vz : AcbVal}
    {k1 k0 lcV : Int} {lcNz : lcV ≠ 0} {lcH s1H nbH s0H : BitVec 64}
    {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m13 : Mem 64}
    (hExt78 : st7.Extends st8) (hExt18 : st.Extends st8) (hwsFLen : wsF.length = 3)
    (hk1D : BigInt.Denotes st7 s1H k1) (hDenNb : BigInt.Denotes st8 nbH (-k0))
    (hlcDen : BigInt.Denotes st lcH lcV)
    (hm13 : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
      AcbCtxPtrs arbPtr poolPtr st8 (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP ⋆ AcbAt st7 zPtr vz ⋆ R) m13) :
    ∃ (fBuf : BitVec 64),
      loadVal m13 i64 facPtr = some fBuf ∧
      loadVal m13 i64 (scrPtr + 248#64) = some s1H ∧
      storeOk m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) ∧
      let mS0 := storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H
      loadVal mS0 i64 facPtr = some fBuf ∧
      storeOk mS0 i64 (fBuf + BitVec.ofNat 64 (8 * 1)) ∧
      let mS1 := storeMem mS0 i64 (fBuf + BitVec.ofNat 64 (8 * 1)) nbH
      loadVal mS1 i64 facPtr = some fBuf ∧
      storeOk mS1 i64 (fBuf + BitVec.ofNat 64 (8 * 2)) ∧
      let mS2 := storeMem mS1 i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH
      storeOk mS2 i64 (facPtr + 8#64) ∧
      let mS3 := storeMem mS2 i64 (facPtr + 8#64) 3#64
      loadVal mS3 i64 ctx = some polyPtr ∧
      (WithDom (FmpzPolyAtCap st8 facPtr [k1, -k0, lcV] 3) dF ⋆
       cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
       BiPool.At poolPtr st8 ⋆ region (scrPtr + 256#64) (scrCap - 256) ⋆
       FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
       ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
       cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
       WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ AcbAt st8 zPtr vz ⋆ R) mS3 := by
  obtain ⟨fBuf, _, hfLt, hdomF, hfFlat⟩ := q_fmpzPolyBufAt_withDom_unpack
    (by framecalc using hm13 : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ _) m13)
  obtain ⟨hok0, ms0⟩ := store_array64 (i := 0) s1H (by omega)
    (by framecalc using hfFlat : (array64 fBuf wsF ⋆ _) m13)
  obtain ⟨hok1, ms1⟩ := store_array64 (i := 1) nbH (by simp; omega)
    (by framecalc using ms0 :
      (array64 fBuf (wsF.set 0 s1H) ⋆ _) (storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H))
  obtain ⟨hok2, ms2⟩ := store_array64 (i := 2) lcH (by simp; omega)
    (by framecalc using ms1 :
      (array64 fBuf ((wsF.set 0 s1H).set 1 nbH) ⋆ _)
        (storeMem (storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H) i64 (fBuf +
          BitVec.ofNat 64 (8 * 1)) nbH))
  obtain ⟨hokL, ms3⟩ := store_cell64 3#64
    (by framecalc using ms2 :
      (cell64 (facPtr + 8#64) 0#64 ⋆ _)
        (storeMem
          (storeMem (storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H) i64 (fBuf +
            BitVec.ofNat 64 (8 * 1)) nbH) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH))
  have hwsF3 : ((wsF.set 0 s1H).set 1 nbH).set 2 lcH = [s1H, nbH, lcH] ++ wsF.drop 3 := by
    rcases wsF with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hwsFLen ⊢
  have hFpack := q_fmpzPolyAtCap_withDom_pack
    (m :=
      storeMem
        (storeMem
          (storeMem (storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H) i64 (fBuf +
            BitVec.ofNat 64 (8 * 1)) nbH) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH) i64 (facPtr +
              8#64) 3#64)
    (p := facPtr) (cPtr := fBuf) (d := dF) (hs := [s1H, nbH, lcH]) (P := [k1, -k0, lcV])
    (tail := wsF.drop 3) (alloc := 3)
    (q_factor_zPolyIsNormal_three lcNz) rfl (by simp; omega) (by decide)
    ⟨BigInt.Denotes.mono hExt78 hk1D, hDenNb, BigInt.Denotes.mono hExt18 hlcDen, trivial⟩
    (by intro k; rw [← hwsFLen]; exact hdomF k) (by rw [← hwsF3]; framecalc using ms3)
  have hp8 := sep_mono (P' := WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt78 h)
    (by framecalc using hFpack :
      (WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP ⋆ _)
        (storeMem
          (storeMem
            (storeMem (storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H) i64 (fBuf +
              BitVec.ofNat 64 (8 * 1)) nbH) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH) i64 (facPtr +
                8#64) 3#64))
  have hz8 := sep_mono (P' := AcbAt st8 zPtr vz) (fun _ h => q_acbAt_mono hExt78 h)
    (by framecalc using hp8 :
      (AcbAt st7 zPtr vz ⋆ _)
        (storeMem
          (storeMem
            (storeMem (storeMem m13 i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H) i64 (fBuf +
              BitVec.ofNat 64 (8 * 1)) nbH) i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH) i64 (facPtr +
                8#64) 3#64))
  unfold AcbCtxPtrs at hz8
  exact ⟨fBuf, loadVal_cell64 (by framecalc using hfFlat),
    loadVal_cell64 (by framecalc using hfFlat),
    hok0, loadVal_cell64 (by framecalc using ms0), hok1, loadVal_cell64 (by framecalc using ms1),
    hok2, hokL, loadVal_cell64 (by framecalc using hz8), by framecalc using hz8⟩

theorem quad_complex_primpart_ok {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP allocP' : Nat} {st8 st9 : PoolState} {ar ar1 arP : ArenaState}
    {P : FmpzPoly} {dP dF dF' : BitVec 64 → Prop} {vz : AcbVal}
    {k1 k0 lcV : Int} {s0H s1H : BitVec 64} {R : Mem 64 → Prop} {m14 : Mem 64}
    (hs2 : scrCap - 256 < 2 ^ 58 ∧ 0 < (scrPtr + 256#64).toNat ∧
      (scrPtr + 256#64).toNat + (scrCap - 256) < 2 ^ 64)
    (hExt9 : st8.Extends st9)
    (hNoRe : (3 : Nat) ≤ 3 → arP = ar1 ∧ allocP' = 3 ∧ dF' = dF)
    (hm14 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st9 arP ⋆
      FmpzPolyUnaryCapPost st9 facPtr facPtr [k1, -k0,
        lcV] (zPolyPrimitivePart [k1, -k0, lcV]) allocP' 3 dF' dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
      region (scrPtr + 256#64) (scrCap - 256) ⋆ MemDom ar.retired ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
      WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ AcbAt st8 zPtr vz ⋆ R) m14) :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st9 ar1 (scrPtr + 256#64) (scrCap - 256) ⋆
     WithDom (FmpzPolyAtCap st9 facPtr (zPolyPrimitivePart [k1, -k0, lcV]) 3) dF ⋆
     ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
     ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
     cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆ MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆ AcbAt st9 zPtr vz ⋆ R) m14 := by
  unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm14; simp only [↓reduceIte] at hm14
  have hnr := hNoRe (by simp)
  rw [hnr.1, hnr.2.1, hnr.2.2] at hm14
  have hp9 := sep_mono (P' := WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt9 h)
    (by framecalc using hm14 : (WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ _) m14)
  have hz9 := sep_mono (P' := AcbAt st9 zPtr vz) (fun _ h => q_acbAt_mono hExt9 h)
    (by framecalc using hp9 : (AcbAt st8 zPtr vz ⋆ _) m14)
  have hctx14 :=
    q_factor_qqbarCtx_of_polyCtx (m := m14) hs2.1 hs2.2.1 hs2.2.2 (by framecalc using hz9)
  framecalc using hctx14

theorem quad_complex_primpart_fail {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP allocP' : Nat} {st st8 st9 : PoolState} {ar ar1 arP : ArenaState}
    {P : FmpzPoly} {dP dF dF' : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {k1 k0 lcV : Int} {s0H s1H : BitVec 64} {R : Mem 64 → Prop} {m14 : Mem 64}
    (hs2 : scrCap - 256 < 2 ^ 58 ∧ 0 < (scrPtr + 256#64).toNat ∧
      (scrPtr + 256#64).toNat + (scrCap - 256) < 2 ^ 64)
    (hwf9 : st9.Wf) (hExt18 : st.Extends st8) (hExt9 : st8.Extends st9) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hNoRe : (3 : Nat) ≤ 3 → arP = ar1 ∧ allocP' = 3 ∧ dF' = dF)
    (hm14 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st9 arP ⋆
      FmpzPolyUnaryCapFail st9 facPtr facPtr [k1, -k0, lcV] allocP' 3 dF' dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
      region (scrPtr + 256#64) (scrCap - 256) ⋆ MemDom ar.retired ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
      WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ AcbAt st8 zPtr vz ⋆ R) m14) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m14 := by
  unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm14; simp only [↓reduceIte] at hm14
  have hnr := hNoRe (by simp)
  rw [hnr.1, hnr.2.1, hnr.2.2] at hm14
  have hExt19 := PoolState.Extends.trans hExt18 hExt9
  have hp9 := sep_mono (P' := WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt9 h)
    (by framecalc using hm14 : (WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ _) m14)
  have hz9 := sep_mono (P' := AcbAt st9 zPtr vz) (fun _ h => q_acbAt_mono hExt9 h)
    (by framecalc using hp9 : (AcbAt st8 zPtr vz ⋆ _) m14)
  have hdF' := q_factor_fmpzPolySlotCap_to_memDom
    (by framecalc using hz9 : (WithDom (FmpzPolySlotCap facPtr 3) dF ⋆ _) m14)
  have hr256 := quad_arb6_collapse (p := scrPtr) (w0 := s0H) (w1 := s1H) (m := m14)
    (by framecalc using hdF')
  have hctx14 := q_factor_qqbarCtx_of_polyCtx (m := m14) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hr256)
  exact ⟨st9, 256, dF, [], Or.inl rfl, hwf9, hExt19, h256Le, hcovF,
    (fun h => by cases h), fun _ => by framecalc using hctx14⟩

theorem quad_complex_verdiv_done {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st9 st10 : PoolState} {ar ar1 : ArenaState}
    {P Fac : FmpzPoly} {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex}
    {s0H s1H rcV : BitVec 64} {R : Mem 64 → Prop} {m15 : Mem 64}
    (h01V : rcV = 0#64 ∨ rcV = 1#64) (hwf10 : st10.Wf) (hExt19 : st.Extends st9)
    (hExt10 : st9.Extends st10) (h256Le : 256 ≤ scrCap) (hroot : evalZPolyC P z0 = (0, 0))
    (hcon : vz.contains z0) (huniq : ∀ w, vz.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hVerSnd : rcV = 1#64 → Fac ≠ [] ∧ ∃ Cof, zPolyMul Cof Fac = P ∧ ∀ w : CComplex,
      vz.contains w → evalZPolyC Cof w ≠ (0, 0))
    (hm15 :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st10 ar1 (scrPtr + 256#64) (scrCap - 256) ⋆
      WithDom (FmpzPolyAtCap st10 facPtr Fac 3) dF ⋆
      WithDom (FmpzPolyAtCap st10 pPtr P allocP) dP ⋆ AcbAt st10 zPtr vz ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆ MemDom ar.retired ⋆ R) m15) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R rcV m15 := by
  have hExt110 := PoolState.Extends.trans hExt19 hExt10
  have hr256 := quad_arb6_collapse (p := scrPtr) (w0 := s0H) (w1 := s1H) (m := m15)
    (by framecalc using hm15)
  rcases h01V with rfl | rfl
  · have hdF' := q_factor_fmpzPolyAtCap_to_memDom
      (by framecalc using hr256 : (WithDom (FmpzPolyAtCap st10 facPtr _ 3) dF ⋆ _) m15)
    exact ⟨st10, 256, dF, [], Or.inl rfl, hwf10, hExt110, h256Le, hcovF,
      (fun h => by cases h), fun _ => by framecalc using hdF'⟩
  · obtain ⟨hFne, Cof, hMul, hCofNz⟩ := hVerSnd rfl
    obtain ⟨hFne', hFrt, hFu⟩ := quad_verified_iso_body hFne hMul hCofNz hroot hcon huniq
    exact ⟨st10, 256, dF, Fac, Or.inr rfl, hwf10, hExt110, h256Le, hcovF,
      fun _ => ⟨hFne', hFrt, hFu, by framecalc using hr256⟩, fun h => by cases h⟩

theorem quad_even_copy_load_args {qpPtr pPtr qBuf : BitVec 64} {qlen : Nat} {st : PoolState}
    {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {wsL : List (BitVec 64)}
    {i : BitVec 64} {R' : Mem 64 → Prop} {mL : Mem 64}
    (hqLt : qlen < 2 ^ 58) (hiNat : i.toNat < qlen) (h2iLt : 2 * i.toNat < P.length)
    (hwsLLen : wsL.length = qlen)
    (hmL : (cell64 qpPtr qBuf ⋆ array64 qBuf wsL ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R') mL) :
    ∃ (cPtrL elem : BitVec 64),
      BigInt.Denotes st elem (P[2 * i.toNat]'(by omega)) ∧
      loadVal mL i64 qpPtr = some qBuf ∧ loadVal mL i64 pPtr = some cPtrL ∧
      loadVal mL i64 (cPtrL + (2#64 * i) * 8) = some elem ∧
      storeOk mL i64 (qBuf + BitVec.ofNat 64 (8 * i.toNat)) ∧
      i * 8 = BitVec.ofNat 64 (8 * i.toNat) ∧
      (array64 qBuf (wsL.set i.toNat elem) ⋆
        cell64 qpPtr qBuf ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R')
        (storeMem mL i64 (qBuf + BitVec.ofNat 64 (8 * i.toNat)) elem) := by
  have hReadsL := fmpzPolyAtCap_reads (m := mL) (by
    have h1 :=
      withDom_elim (by framecalc using hmL : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) mL)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) mL)
  obtain ⟨cPtrL, hsL, _, _, hhsLL, _, _, hdenPL, hldCL, _, _, hldEL⟩ := hReadsL
  have h2i8 : (2#64 * i) * 8 = BitVec.ofNat 64 (8 * (2 * i.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hpiLoad : loadVal mL i64 (cPtrL + (2#64 * i) * 8) = some (hsL[2 * i.toNat]'(by omega)) := by
    rw [h2i8]; exact hldEL (2 * i.toNat) (by omega)
  have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨hokS, mS⟩ := store_array64 (i := i.toNat) (hsL[2 * i.toNat]'(by omega)) (by omega)
    (by framecalc using hmL : (array64 qBuf wsL ⋆ _) mL)
  exact ⟨cPtrL, hsL[2 * i.toNat]'(by omega),
    BigIntListDenotes.getElem hdenPL (2 * i.toNat) (by omega) (by omega),
    loadVal_cell64 (by framecalc using hmL), hldCL, hpiLoad, hokS, hi8, by framecalc using mS⟩

theorem quad_even_top_eqs {ar ar1 ar2 : ArenaState}
    (hwfAr : ar.Wf) (hExtAr1 : ar.clearRetired.Extends ar1) (hExtAr2 : ar1.Extends ar2) :
    (BitVec.ofNat 64 ar.top).toNat = ar.top ∧
    ArenaState.mk ar2.bufPtr (BitVec.ofNat 64 ar.top).toNat ar2.cap (fun _ =>
      False) = ar.clearRetired := by
  have htopMod : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwfAr.1; have := hwfAr.2.1; omega)]
  have hSavedEq : ArenaState.mk ar2.bufPtr (BitVec.ofNat 64 ar.top).toNat ar2.cap (fun _ =>
    False) = ar.clearRetired := by
    rw [htopMod, hExtAr2.1.trans hExtAr1.1, hExtAr2.2.1.trans hExtAr1.2.1]; rfl
  exact ⟨htopMod, hSavedEq⟩

theorem quad_complex_unpack256 {arbPtr poolPtr zPtr facPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {vz : AcbVal}
    {R' : Mem 64 → Prop} {m3 : Mem 64}
    (hfacNe : facPtr ≠ 0#64) (hs2 : scrCap - 256 < 2 ^ 58 ∧ 0 < (scrPtr + 256#64).toNat ∧
      (scrPtr + 256#64).toNat + (scrCap - 256) < 2 ^ 64)
    (hm3 : (QuadFacSlot facPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
      region (scrPtr + 256#64) (scrCap - 256) ⋆ region (scrPtr + 240#64) 16 ⋆
      region scrPtr 240 ⋆ BiPool.At poolPtr st ⋆ AcbAt st zPtr vz ⋆ R') m3) :
    ∃ (w0 w1 : BitVec 64) (wsF : List (BitVec 64)), wsF.length = 3 ∧
      (WithDom (FmpzPolyBufAt facPtr 0 wsF) (inRange facPtr (24 + 8 * 3)) ⋆
       ArbCtxPtrs arbPtr poolPtr st (scrPtr + 256#64) (scrCap - 256) ⋆
       ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
       ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
       cell64 (scrPtr + 240#64) w0 ⋆ cell64 (scrPtr + 248#64) w1 ⋆
       ArbAt st zPtr vz.1 ⋆ ArbAt st (zPtr + 40#64) vz.2 ⋆ R') m3 := by
  unfold QuadFacSlot at hm3; simp only [hfacNe, ↓reduceIte] at hm3
  obtain ⟨mF1, mF2, huF, hdF, ⟨wsF, hwsFLen, hbufF⟩, hmF2⟩ := sep_iff.mp
    (by framecalc using hm3 :
      ((fun m' => ∃ wsF : List (BitVec 64), wsF.length = 3 ∧
        WithDom (FmpzPolyBufAt facPtr 0 wsF) (inRange facPtr (24 + 8 * 3)) m') ⋆ _) m3)
  have hm3' : (WithDom (FmpzPolyBufAt facPtr 0 wsF) (inRange facPtr (24 + 8 * 3)) ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
      region (scrPtr + 256#64) (scrCap - 256) ⋆ region (scrPtr + 240#64) 16 ⋆
      region scrPtr 240 ⋆ BiPool.At poolPtr st ⋆ AcbAt st zPtr vz ⋆ R') m3 := by
    have h0 := sep_iff.mpr ⟨mF1, mF2, huF, hdF, hbufF, hmF2⟩
    framecalc using h0
  obtain ⟨w0, w1, hm3s⟩ := quad_arb6_split (p := scrPtr) (m := m3)
    (by framecalc using hm3' : (region scrPtr 240 ⋆ region (scrPtr + 240#64) 16 ⋆ _) m3)
  have hm3a := acbCtxPtrs_to_arbCtx (m := m3) hs2.1 hs2.2.1 hs2.2.2
    (by unfold AcbCtxPtrs; framecalc using hm3s : (AcbCtxPtrs arbPtr poolPtr st _ _ ⋆ _) m3)
  have hm3z := q_acbAt_unpack (by framecalc using hm3a : (AcbAt st zPtr vz ⋆ _) m3)
  exact ⟨w0, w1, wsF, hwsFLen, by framecalc using hm3z⟩

theorem quad_complex_fail_s1 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st1 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {w0 w1 : BitVec 64}
    {wsF : List (BitVec 64)} {lcV : Int} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm5 : (ArbCtxPtrs arbPtr poolPtr st1 (scrPtr + 256#64) (scrCap - 256) ⋆
      ArbSlot (scrPtr + 40#64) ⋆ ArbAt st1 zPtr vz.1 ⋆
      ArbAt st scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
      ArbSlot (scrPtr + 80#64) ⋆ ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ cell64 (scrPtr + 240#64) w0 ⋆ cell64 (scrPtr + 248#64) w1 ⋆
      ArbAt st (zPtr + 40#64) vz.2 ⋆ WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m5) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m5 := by
  have hm5d := q_arbAt_to_slot_sep (by framecalc using hm5 : (ArbAt st scrPtr _ ⋆ _) m5)
  have hm5z2 := sep_mono (P' := ArbAt st1 (zPtr + 40#64) vz.2)
    (fun _ h => q_arbAt_mono hExt1 h)
    (by framecalc using hm5d : (ArbAt st (zPtr + 40#64) vz.2 ⋆ _) m5)
  have hm5p := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hm5z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m5)
  exact quad_complex_failbuf256 hwf1 hExt1 h256Le hcovF (by framecalc using hm5p)

theorem quad_complex_fail_s2 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st1 st2 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {w0 w1 : BitVec 64}
    {wsF : List (BitVec 64)} {va1 : ArbVal} {lcV : Int} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwf2 : st2.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm6 : (ArbCtxPtrs arbPtr poolPtr st2 (scrPtr + 256#64) (scrCap - 256) ⋆
      ArbSlot (scrPtr + 80#64) ⋆ ArbAt st2 (zPtr + 40#64) vz.2 ⋆
      ArbAt st1 (scrPtr + 40#64) va1 ⋆ ArbAt st1 zPtr vz.1 ⋆
      ArbAt st scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) w0 ⋆ cell64 (scrPtr + 248#64) w1 ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m6) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m6 := by
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  have hm6d := q_arbAt_to_slot_sep (by framecalc using hm6 : (ArbAt st scrPtr _ ⋆ _) m6)
  have hm6d :=
    q_arbAt_to_slot_sep (by framecalc using hm6d : (ArbAt st1 (scrPtr + 40#64) va1 ⋆ _) m6)
  have hm6z1 := sep_mono (P' := ArbAt st2 zPtr vz.1)
    (fun _ h => q_arbAt_mono hExt2 h)
    (by framecalc using hm6d : (ArbAt st1 zPtr vz.1 ⋆ _) m6)
  have hm6p := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
    (by framecalc using hm6z1 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m6)
  exact quad_complex_failbuf256 hwf2 hExt12 h256Le hcovF (by framecalc using hm6p)

theorem quad_complex_fail_s3 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st1 st2 st3 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {w0 w1 : BitVec 64}
    {wsF : List (BitVec 64)} {va1 va2 : ArbVal} {lcV : Int} {R : Mem 64 → Prop} {m7 : Mem 64}
    (hwf3 : st3.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm7 : (ArbCtxPtrs arbPtr poolPtr st3 (scrPtr + 256#64) (scrCap - 256) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbAt st3 (scrPtr + 40#64) va1 ⋆ ArbAt st3 (scrPtr + 80#64) va2 ⋆
      ArbAt st2 (zPtr + 40#64) vz.2 ⋆ ArbAt st1 zPtr vz.1 ⋆
      ArbAt st scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
      ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) w0 ⋆ cell64 (scrPtr + 248#64) w1 ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m7) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m7 := by
  have hExt13 := PoolState.Extends.trans (PoolState.Extends.trans hExt1 hExt2) hExt3
  have hm7d := q_arbAt_to_slot_sep (by framecalc using hm7 : (ArbAt st scrPtr _ ⋆ _) m7)
  have hm7d :=
    q_arbAt_to_slot_sep (by framecalc using hm7d : (ArbAt st3 (scrPtr + 40#64) va1 ⋆ _) m7)
  have hm7d :=
    q_arbAt_to_slot_sep (by framecalc using hm7d : (ArbAt st3 (scrPtr + 80#64) va2 ⋆ _) m7)
  have hm7z1 := sep_mono (P' := ArbAt st3 zPtr vz.1)
    (fun _ h => q_arbAt_mono (PoolState.Extends.trans hExt2 hExt3) h)
    (by framecalc using hm7d : (ArbAt st1 zPtr vz.1 ⋆ _) m7)
  have hm7z2 := sep_mono (P' := ArbAt st3 (zPtr + 40#64) vz.2)
    (fun _ h => q_arbAt_mono hExt3 h)
    (by framecalc using hm7z1 : (ArbAt st2 (zPtr + 40#64) vz.2 ⋆ _) m7)
  have hm7p := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt13 h)
    (by framecalc using hm7z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m7)
  exact quad_complex_failbuf256 hwf3 hExt13 h256Le hcovF (by framecalc using hm7p)

theorem quad_complex_fail_s4 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st1 st2 st3 st4 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {w0 w1 : BitVec 64}
    {wsF : List (BitVec 64)} {va1 va2 va3 : ArbVal} {lcV : Int} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hwf4 : st4.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm8 : (ArbCtxPtrs arbPtr poolPtr st4 (scrPtr + 256#64) (scrCap - 256) ⋆
      ArbSlot (scrPtr + 160#64) ⋆ ArbAt st4 scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
      ArbAt st4 zPtr vz.1 ⋆ ArbAt st3 (scrPtr + 120#64) va3 ⋆
      ArbAt st3 (scrPtr + 40#64) va1 ⋆ ArbAt st3 (scrPtr + 80#64) va2 ⋆
      ArbAt st2 (zPtr + 40#64) vz.2 ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) w0 ⋆ cell64 (scrPtr + 248#64) w1 ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m8) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m8 := by
  have hExt14 :=
    PoolState.Extends.trans
      (PoolState.Extends.trans (PoolState.Extends.trans hExt1 hExt2) hExt3) hExt4
  have hm8d := q_arbAt_to_slot_sep (by framecalc using hm8 : (ArbAt st4 scrPtr _ ⋆ _) m8)
  have hm8d :=
    q_arbAt_to_slot_sep (by framecalc using hm8d : (ArbAt st3 (scrPtr + 40#64) va1 ⋆ _) m8)
  have hm8d :=
    q_arbAt_to_slot_sep (by framecalc using hm8d : (ArbAt st3 (scrPtr + 80#64) va2 ⋆ _) m8)
  have hm8d :=
    q_arbAt_to_slot_sep (by framecalc using hm8d : (ArbAt st3 (scrPtr + 120#64) va3 ⋆ _) m8)
  have hm8z2 := sep_mono (P' := ArbAt st4 (zPtr + 40#64) vz.2)
    (fun _ h => q_arbAt_mono (PoolState.Extends.trans hExt3 hExt4) h)
    (by framecalc using hm8d : (ArbAt st2 (zPtr + 40#64) vz.2 ⋆ _) m8)
  have hm8p := sep_mono (P' := WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt14 h)
    (by framecalc using hm8z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m8)
  exact quad_complex_failbuf256 hwf4 hExt14 h256Le hcovF (by framecalc using hm8p)

theorem quad_complex_fail_s5 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st1 st2 st3 st4 st5 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {w0 w1 : BitVec 64}
    {wsF : List (BitVec 64)} {va1 va2 va3 va4 : ArbVal} {lcV : Int} {R : Mem 64 → Prop} {m9 :
      Mem 64}
    (hwf5 : st5.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5) (h256Le : 256 ≤
      scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm9 : (ArbCtxPtrs arbPtr poolPtr st5 (scrPtr + 256#64) (scrCap - 256) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ ArbAt st5 scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
      ArbAt st5 (scrPtr + 120#64) va3 ⋆ ArbAt st4 (scrPtr + 160#64) va4 ⋆
      ArbAt st4 zPtr vz.1 ⋆ ArbAt st3 (scrPtr + 40#64) va1 ⋆ ArbAt st3 (scrPtr + 80#64) va2 ⋆
      ArbAt st2 (zPtr + 40#64) vz.2 ⋆ cell64 (scrPtr + 240#64) w0 ⋆ cell64 (scrPtr + 248#64) w1 ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m9) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m9 := by
  have hExt15 := PoolState.Extends.trans (PoolState.Extends.trans (PoolState.Extends.trans
    (PoolState.Extends.trans hExt1 hExt2) hExt3) hExt4) hExt5
  have hm9d := q_arbAt_to_slot_sep (by framecalc using hm9 : (ArbAt st5 scrPtr _ ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st3 (scrPtr + 40#64) va1 ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st3 (scrPtr + 80#64) va2 ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st5 (scrPtr + 120#64) va3 ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st4 (scrPtr + 160#64) va4 ⋆ _) m9)
  have hm9z1 := sep_mono (P' := ArbAt st5 zPtr vz.1) (fun _ h => q_arbAt_mono hExt5 h)
    (by framecalc using hm9d : (ArbAt st4 zPtr vz.1 ⋆ _) m9)
  have hm9z2 := sep_mono (P' := ArbAt st5 (zPtr + 40#64) vz.2)
    (fun _ h =>
      q_arbAt_mono (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)) h)
    (by framecalc using hm9z1 : (ArbAt st2 (zPtr + 40#64) vz.2 ⋆ _) m9)
  have hm9p := sep_mono (P' := WithDom (FmpzPolyAtCap st5 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt15 h)
    (by framecalc using hm9z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m9)
  exact quad_complex_failbuf256 hwf5 hExt15 h256Le hcovF (by framecalc using hm9p)

theorem quad_complex_fail_s6 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st2 st3 st4 st5 st6 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {w1 s0H : BitVec 64}
    {wsF : List (BitVec 64)} {va4' va5 : ArbVal} {R : Mem 64 → Prop} {m11 : Mem 64}
    (hwf6 : st6.Wf) (hExt15 : st.Extends st5) (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4)
    (hExt5 : st4.Extends st5) (hExt6 : st5.Extends st6) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm11 : (ArbCtxPtrs arbPtr poolPtr st6 (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ ArbAt st6 (scrPtr + 160#64) va4' ⋆
      ArbAt st5 (scrPtr + 200#64) va5 ⋆ ArbAt st4 zPtr vz.1 ⋆ ArbAt st2 (zPtr + 40#64) vz.2 ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ cell64 (scrPtr + 248#64) w1 ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m11) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m11 := by
  have hExt16 := PoolState.Extends.trans hExt15 hExt6
  have hm11d :=
    q_arbAt_to_slot_sep (by framecalc using hm11 : (ArbAt st6 (scrPtr + 160#64) va4' ⋆ _) m11)
  have hm11d :=
    q_arbAt_to_slot_sep (by framecalc using hm11d : (ArbAt st5 (scrPtr + 200#64) va5 ⋆ _) m11)
  have hm11z1 := sep_mono (P' := ArbAt st6 zPtr vz.1)
    (fun _ h => q_arbAt_mono (PoolState.Extends.trans hExt5 hExt6) h)
    (by framecalc using hm11d : (ArbAt st4 zPtr vz.1 ⋆ _) m11)
  have hm11z2 := sep_mono (P' := ArbAt st6 (zPtr + 40#64) vz.2)
    (fun _ h =>
      q_arbAt_mono
        (PoolState.Extends.trans hExt3
          (PoolState.Extends.trans hExt4 (PoolState.Extends.trans hExt5 hExt6))) h)
    (by framecalc using hm11z1 : (ArbAt st2 (zPtr + 40#64) vz.2 ⋆ _) m11)
  have hm11p := sep_mono (P' := WithDom (FmpzPolyAtCap st6 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt16 h)
    (by framecalc using hm11z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m11)
  exact quad_complex_failbuf256 hwf6 hExt16 h256Le hcovF (by framecalc using hm11p)

theorem quad_complex_fail_s7 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st2 st3 st4 st5 st6 st7 : PoolState} {ar ar1 : ArenaState} {P :
      FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {s0H s1H : BitVec 64}
    {wsF : List (BitVec 64)} {va4' va5 : ArbVal} {R : Mem 64 → Prop} {m12 : Mem 64}
    (hwf7 : st7.Wf) (hExt16 : st.Extends st6) (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4)
    (hExt5 : st4.Extends st5) (hExt6 : st5.Extends st6) (hExt7 : st6.Extends st7) (h256Le : 256 ≤
      scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm12 : (ArbCtxPtrs arbPtr poolPtr st7 (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 (scrPtr + 248#64) s1H ⋆ ArbAt st7 (scrPtr + 200#64) va5 ⋆
      ArbAt st6 (scrPtr + 160#64) va4' ⋆ ArbAt st4 zPtr vz.1 ⋆ ArbAt st2 (zPtr + 40#64) vz.2 ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ cell64 (scrPtr + 240#64) s0H ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m12) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m12 := by
  have hExt17 := PoolState.Extends.trans hExt16 hExt7
  have hm12d :=
    q_arbAt_to_slot_sep (by framecalc using hm12 : (ArbAt st6 (scrPtr + 160#64) va4' ⋆ _) m12)
  have hm12d :=
    q_arbAt_to_slot_sep (by framecalc using hm12d : (ArbAt st7 (scrPtr + 200#64) va5 ⋆ _) m12)
  have hm12z1 := sep_mono (P' := ArbAt st7 zPtr vz.1)
    (fun _ h =>
      q_arbAt_mono (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7)) h)
    (by framecalc using hm12d : (ArbAt st4 zPtr vz.1 ⋆ _) m12)
  have hm12z2 := sep_mono (P' := ArbAt st7 (zPtr + 40#64) vz.2)
    (fun _ h =>
      q_arbAt_mono
        (PoolState.Extends.trans hExt3
          (PoolState.Extends.trans hExt4
            (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7)))) h)
    (by framecalc using hm12z1 : (ArbAt st2 (zPtr + 40#64) vz.2 ⋆ _) m12)
  have hm12p := sep_mono (P' := WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt17 h)
    (by framecalc using hm12z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m12)
  exact quad_complex_failbuf256 hwf7 hExt17 h256Le hcovF (by framecalc using hm12p)

theorem quad_complex_fail_nb {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st7 st8 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {s0H s1H : BitVec 64}
    {wsF : List (BitVec 64)} {R : Mem 64 → Prop} {m13 : Mem 64}
    (hs2 : scrCap - 256 < 2 ^ 58 ∧ 0 < (scrPtr + 256#64).toNat ∧
      (scrPtr + 256#64).toNat + (scrCap - 256) < 2 ^ 64)
    (hwf8 : st8.Wf) (hExt17 : st.Extends st7) (hExt8 : st7.Extends st8) (h256Le : 256 ≤ scrCap)
    (hcovF : ∀ k,
      (dF k ∨ ar1.retired k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm13 : (AcbCtxPtrs arbPtr poolPtr st8 (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP ⋆
      AcbAt st7 zPtr vz ⋆ R) m13) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m13 := by
  have hExt18 := PoolState.Extends.trans hExt17 hExt8
  have hp8 := sep_mono (P' := WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt8 h)
    (by framecalc using hm13 : (WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP ⋆ _) m13)
  have hz8 := sep_mono (P' := AcbAt st8 zPtr vz) (fun _ h => q_acbAt_mono hExt8 h)
    (by framecalc using hp8 : (AcbAt st7 zPtr vz ⋆ _) m13)
  have hdF' := sep_mono (P' := MemDom dF) (fun _ h => h.2)
    (by framecalc using hz8 : (WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆ _) m13)
  have ha8 := acbCtxPtrs_to_arbCtx (m := m13) hs2.1 hs2.2.1 hs2.2.2 (by framecalc using hdF')
  exact quad_complex_fail256 hwf8 hExt18 h256Le hcovF (by framecalc using ha8)

theorem quad_complex_pre_bineg {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st st2 st3 st4 st5 st6 st7 : PoolState} {ar ar1 : ArenaState}
    {P : FmpzPoly} {dP dF : BitVec 64 → Prop} {vz : AcbVal}
    {s0H s1H : BitVec 64} {wsF : List (BitVec 64)} {va4' va5 : ArbVal} {R : Mem 64 → Prop} {m12 :
      Mem 64}
    (hExt16 : st.Extends st6) (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4)
    (hExt5 : st4.Extends st5) (hExt6 : st5.Extends st6) (hExt7 : st6.Extends st7)
    (hm12 : (ArbCtxPtrs arbPtr poolPtr st7 (scrPtr + 256#64) (scrCap - 256) ⋆
      cell64 (scrPtr + 248#64) s1H ⋆ ArbAt st7 (scrPtr + 200#64) va5 ⋆
      ArbAt st6 (scrPtr + 160#64) va4' ⋆ ArbAt st4 zPtr vz.1 ⋆ ArbAt st2 (zPtr + 40#64) vz.2 ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ cell64 (scrPtr + 240#64) s0H ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m12) :
    loadVal m12 i64 (scrPtr + 240#64) = some s0H ∧
    (AcbCtxPtrs arbPtr poolPtr st7 (scrPtr + 256#64) (scrCap - 256) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
      WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP ⋆ AcbAt st7 zPtr vz ⋆ R) m12 := by
  have hExt17 := PoolState.Extends.trans hExt16 hExt7
  have hm12d :=
    q_arbAt_to_slot_sep (by framecalc using hm12 : (ArbAt st6 (scrPtr + 160#64) va4' ⋆ _) m12)
  have hm12d :=
    q_arbAt_to_slot_sep (by framecalc using hm12d : (ArbAt st7 (scrPtr + 200#64) va5 ⋆ _) m12)
  have hm12z1 := sep_mono (P' := ArbAt st7 zPtr vz.1)
    (fun _ h =>
      q_arbAt_mono (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7)) h)
    (by framecalc using hm12d : (ArbAt st4 zPtr vz.1 ⋆ _) m12)
  have hm12z2 := sep_mono (P' := ArbAt st7 (zPtr + 40#64) vz.2)
    (fun _ h =>
      q_arbAt_mono
        (PoolState.Extends.trans hExt3
          (PoolState.Extends.trans hExt4
            (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7)))) h)
    (by framecalc using hm12z1 : (ArbAt st2 (zPtr + 40#64) vz.2 ⋆ _) m12)
  have hm12p := sep_mono (P' := WithDom (FmpzPolyAtCap st7 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt17 h)
    (by framecalc using hm12z2 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m12)
  have hm12zP := q_acbAt_pack
    (by framecalc using hm12p : (ArbAt st7 zPtr vz.1 ⋆ ArbAt st7 (zPtr + 40#64) vz.2 ⋆ _) m12)
  obtain ⟨_, _, _, hm12a⟩ :=
    arbCtxPtrs_to_acbCtx (by framecalc using hm12zP : (ArbCtxPtrs arbPtr poolPtr st7 _ _ ⋆ _) m12)
  exact ⟨loadVal_cell64 (by framecalc using hm12a : (cell64 (scrPtr + 240#64) s0H ⋆ _) m12), by
    framecalc using hm12a⟩

theorem quad_complex_pre_mul2exp {scrPtr : BitVec 64}
    {st3 st4 st5 : PoolState}
    {va1 va2 va3 va4 va5 : ArbVal} {lcV : Int}
    {R' : Mem 64 → Prop} {m9 : Mem 64}
    (hExt5 : st4.Extends st5)
    (hm9 : (ArbAt st5 scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
      ArbAt st5 (scrPtr + 120#64) va3 ⋆ ArbAt st4 (scrPtr + 160#64) va4 ⋆
      ArbAt st3 (scrPtr + 40#64) va1 ⋆ ArbAt st3 (scrPtr + 80#64) va2 ⋆
      ArbAt st5 (scrPtr + 200#64) va5 ⋆ R') m9) :
    (ArbAt st5 (scrPtr + 160#64) va4 ⋆ ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆
      ArbSlot (scrPtr + 80#64) ⋆ ArbSlot (scrPtr + 120#64) ⋆
      ArbAt st5 (scrPtr + 200#64) va5 ⋆ R') m9 := by
  have hm9d := q_arbAt_to_slot_sep (by framecalc using hm9 : (ArbAt st5 scrPtr _ ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st3 (scrPtr + 40#64) va1 ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st3 (scrPtr + 80#64) va2 ⋆ _) m9)
  have hm9d :=
    q_arbAt_to_slot_sep (by framecalc using hm9d : (ArbAt st5 (scrPtr + 120#64) va3 ⋆ _) m9)
  have hm9a4 := sep_mono (P' := ArbAt st5 (scrPtr + 160#64) va4) (fun _ h => q_arbAt_mono hExt5 h)
    (by framecalc using hm9d : (ArbAt st4 (scrPtr + 160#64) va4 ⋆ _) m9)
  framecalc using hm9a4

theorem quad_complex_top_eqs {ar ar1 : ArenaState} (hwfAr : ar.Wf) (hExtAr1 :
  ar.clearRetired.Extends ar1) :
    (BitVec.ofNat 64 ar.top).toNat = ar.top ∧
    ArenaState.mk ar1.bufPtr (BitVec.ofNat 64 ar.top).toNat ar1.cap (fun _ =>
      False) = ar.clearRetired := by
  have htopMod : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwfAr.1; have := hwfAr.2.1; omega)]
  have hSavedEq : ArenaState.mk ar1.bufPtr (BitVec.ofNat 64 ar.top).toNat ar1.cap (fun _ =>
    False) = ar.clearRetired := by
    rw [htopMod, hExtAr1.1, hExtAr1.2.1]; rfl
  exact ⟨htopMod, hSavedEq⟩

theorem quad_complex_pre_mul1 {st st1 st2 st3 : PoolState} {scrPtr zPtr : BitVec 64}
    {vz : AcbVal} {lcV : Int} {R' : Mem 64 → Prop} {m7 : Mem 64}
    (hExt13 : st.Extends st3) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hm7 : (ArbAt st scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆ ArbAt st1 zPtr vz.1 ⋆ R') m7) :
    (ArbAt st3 scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆ ArbAt st3 zPtr vz.1 ⋆ R') m7 := by
  have hm7a0 := sep_mono (P' := ArbAt st3 scrPtr (.ball (RatBall.point (lcV : Rat))))
    (fun _ h => q_arbAt_mono hExt13 h) (by framecalc using hm7 : (ArbAt st scrPtr _ ⋆ _) m7)
  have hm7z1 := sep_mono (P' := ArbAt st3 zPtr vz.1)
    (fun _ h => q_arbAt_mono (PoolState.Extends.trans hExt2 hExt3) h)
    (by framecalc using hm7a0 : (ArbAt st1 zPtr vz.1 ⋆ _) m7)
  framecalc using hm7z1

theorem quad_complex_sl_fail_none {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop}
    {slPtr : BitVec 64} {m3 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfSt : st.Wf)
    (h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3)
    (h16Al :
      (((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) + 7) / 8) * 8 = 16)
    (hfacRes : (facPtr = 0#64 ∧ ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False)) ∨
      (facPtr = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ facPtr ≠ 0#64 ∧
        ar1 =
          ar.clearRetired.bump (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat))))
    (hslRes : (slPtr = 0#64 ∧ (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
        BiPool.At poolPtr st ⋆ QuadFacSlot facPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
        cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
        cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m3) ∨
      (slPtr = scrPtr ∧ slPtr ≠ 0#64 ∧
        (((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) + 7) / 8) * 8 ≤
          scrCap ∧
        (cell64 arbPtr poolPtr ⋆
          cell64 (arbPtr + 8#64) (scrPtr +
            BitVec.ofNat 64
              ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
                7) / 8) * 8)) ⋆
         cell64 (arbPtr + 16#64)
           (BitVec.ofNat 64 (scrCap -
             ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
               7) / 8) * 8))) ⋆
         region (scrPtr +
           BitVec.ofNat 64
             ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
               7) / 8) * 8)) (scrCap -
                 ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
                   7) / 8) * 8)) ⋆
         region scrPtr
           ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
             7) / 8) * 8) ⋆
         BiPool.At poolPtr st ⋆ QuadFacSlot facPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
         cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m3)) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m3 := by
  rcases hslRes with ⟨_, hm3⟩ | ⟨_, _, h16Le, hm3⟩
  · obtain ⟨dDead, hcov, hmd⟩ := quad_complex_fac_dead (m' := m3) h3Sz hfacRes
      (R' := cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
        cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R)
      (by framecalc using hm3)
    exact quad_complex_sl_fail_pack hcap58 (by simpa using hscrPos) (by simpa using hscrFit) hwfSt
      (Nat.zero_le _)
      ⟨dDead, hcov, by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
        framecalc using hmd⟩
  · rw [h16Al] at h16Le hm3; have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
    obtain ⟨dDead, hcov, hmd⟩ := quad_complex_fac_dead (m' := m3) h3Sz hfacRes
      (R' := cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
        region (scrPtr + 16#64) (scrCap - 16) ⋆ region scrPtr 16 ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
        cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R)
      (by framecalc using hm3)
    exact quad_complex_sl_fail_pack hs1.1 hs1.2.1 hs1.2.2 hwfSt h16Le
      ⟨dDead, hcov, by framecalc using hmd⟩

theorem quad_complex_sl_fail_240 {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop}
    {slPtr : BitVec 64} {m3 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (h240Le : 240 ≤ scrCap) (hwfSt : st.Wf)
    (h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3)
    (h16Al :
      (((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) + 7) / 8) * 8 = 16)
    (hfacRes : (facPtr = 0#64 ∧ ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False)) ∨
      (facPtr = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ facPtr ≠ 0#64 ∧
        ar1 =
          ar.clearRetired.bump (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat))))
    (hslRes : (slPtr = 0#64 ∧ (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 240#64) ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 240)) ⋆
        region (scrPtr + 240#64) (scrCap - 240) ⋆ region scrPtr 240 ⋆
        BiPool.At poolPtr st ⋆ QuadFacSlot facPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
        cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
        cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m3) ∨
      (slPtr = scrPtr + 240#64 ∧ slPtr ≠ 0#64 ∧
        (((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) + 7) / 8) * 8 ≤
          scrCap - 240 ∧
        (cell64 arbPtr poolPtr ⋆
          cell64 (arbPtr + 8#64) ((scrPtr + 240#64) +
            BitVec.ofNat 64
              ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
                7) / 8) * 8)) ⋆
         cell64 (arbPtr + 16#64)
           (BitVec.ofNat 64 ((scrCap - 240) -
             ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
               7) / 8) * 8))) ⋆
         region ((scrPtr + 240#64) +
           BitVec.ofNat 64
             ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
               7) / 8) * 8)) ((scrCap - 240) -
                 ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
                   7) / 8) * 8)) ⋆
         region (scrPtr + 240#64)
           ((((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) +
             7) / 8) * 8) ⋆
         region scrPtr 240 ⋆ BiPool.At poolPtr st ⋆ QuadFacSlot facPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
         cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m3)) :
    QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar ar1
      P allocP dP vz z0 R 0#64 m3 := by
  have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h240Le
  rcases hslRes with ⟨_, hm3⟩ | ⟨_, _, h16Le, hm3⟩
  · obtain ⟨dDead, hcov, hmd⟩ := quad_complex_fac_dead (m' := m3) h3Sz hfacRes
      (R' := cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 240#64) ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 240)) ⋆
        region (scrPtr + 240#64) (scrCap - 240) ⋆ region scrPtr 240 ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
        cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R)
      (by framecalc using hm3)
    exact quad_complex_sl_fail_pack hs1.1 hs1.2.1 hs1.2.2 hwfSt h240Le
      ⟨dDead, hcov, by framecalc using hmd⟩
  · rw [h16Al] at h16Le hm3; have h256Le : 256 ≤ scrCap := by omega
    have hs2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h256Le
    rw [show scrPtr + 240#64 + 16#64 = scrPtr + 256#64 by rw [BitVec.add_assoc]; rfl,
        show scrCap - 240 - 16 = scrCap - 256 by omega] at hm3
    have h256 := region_merge_step (m := m3) (a := 240) (b := 16) (by decide)
      (by framecalc using hm3 : (region scrPtr 240 ⋆ region (scrPtr + 240#64) 16 ⋆ _) m3)
    obtain ⟨dDead, hcov, hmd⟩ := quad_complex_fac_dead (m' := m3) h3Sz hfacRes
      (R' := cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
        region (scrPtr + 256#64) (scrCap - 256) ⋆ region scrPtr 256 ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
        cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R)
      (by framecalc using h256)
    exact quad_complex_sl_fail_pack hs2.1 hs2.2.1 hs2.2.2 hwfSt h256Le
      ⟨dDead, hcov, by framecalc using hmd⟩

theorem quad_complex_read_lc {st : PoolState} {cPtr : BitVec 64} {hs : List (BitVec 64)}
    {P : FmpzPoly} {m : Mem 64}
    (hPlen4 : 4 ≤ P.length) (hltP : P.length < 2 ^ 58) (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hhsLen : hs.length = P.length) (hdenP : BigIntListDenotes st hs P)
    (hldE : ∀ i, i < P.length → ∀ hih : i < hs.length,
      loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * i)) = some (hs[i]'hih)) :
    loadVal m i64 (cPtr + (BitVec.ofNat 64 P.length - 1#64) * 8) =
      some (hs[P.length - 1]'(by rw [hhsLen]; omega)) ∧
    BigInt.Denotes st (hs[P.length - 1]'(by omega)) (P[P.length - 1]'(by omega)) ∧
    P[P.length - 1]'(by omega) ≠ 0 := by
  have hdeg8 : (BitVec.ofNat 64 P.length - 1#64) * 8 = BitVec.ofNat 64 (8 * (P.length - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h1Le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨by rw [hdeg8]; exact hldE (P.length - 1) (by omega) _,
    BigIntListDenotes.getElem hdenP (P.length - 1) (by omega) (by omega), ?_⟩
  have h := zPolyIsNormal_last_ne_zero hPnorm hPne
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h; exact h


end

end LeanQbe.T.Examples.Flint.Proofs
