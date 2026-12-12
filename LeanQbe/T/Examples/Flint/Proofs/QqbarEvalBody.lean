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
# Private Helpers for FLINT `qqbar` Eval & Krawczyk (`QqbarEval.lean`)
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

/-! ## Private Scratch-Array Carve/Collapse Helpers for `QqbarEval` -/

@[expose] def acbSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => AcbSlot p ⋆ acbSlotsAt (p + 80#64) n

@[expose] def magSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => MagSlot p ⋆ magSlotsAt (p + 16#64) n

theorem region_to_acbSlotsAtQ :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      80 * n ≤ 2 ^ 64 → (region p (80 * n) ⋆ R) m → (acbSlotsAt p n ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [acbSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    have hsum : 80 + 80 * n = 80 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    have h1 := sep_mono (P' := AcbSlot p) (fun _ h => q_region80_to_acbSlot h)
      (by framecalc using hm : (region p 80 ⋆ _) m)
    have h2 := region_to_acbSlotsAtQ n (p + 80#64) (by omega)
      (by framecalc using h1 : (region (p + 80#64) (80 * n) ⋆ _) m)
    unfold acbSlotsAt; framecalc using h2

theorem acbSlotsAt_to_regionQ :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      80 * n ≤ 2 ^ 64 → (acbSlotsAt p n ⋆ R) m → (region p (80 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [acbSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    unfold acbSlotsAt at hm
    have h1 := sep_mono (P' := region p 80) (fun _ h => q_acbSlot_to_region80 h)
      (by framecalc using hm : (AcbSlot p ⋆ _) m)
    have h2 := acbSlotsAt_to_regionQ n (p + 80#64) (by omega)
      (by framecalc using h1 : (acbSlotsAt (p + 80#64) n ⋆ _) m)
    have hsum : 80 + 80 * n = 80 * (n + 1) := by omega
    rw [← hsum]; exact region_merge_step (m := m) (a := 80) (b := 80 * n) (by omega)
      (by framecalc using h2 : (region p 80 ⋆ region (p + 80#64) (80 * n) ⋆ _) m)

theorem region_to_magSlotsAtQ :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      16 * n ≤ 2 ^ 64 → (region p (16 * n) ⋆ R) m → (magSlotsAt p n ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [magSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    have hsum : 16 + 16 * n = 16 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    have h1 := sep_mono (P' := MagSlot p) (fun _ h => region16_to_magSlot h)
      (by framecalc using hm : (region p 16 ⋆ _) m)
    have h2 := region_to_magSlotsAtQ n (p + 16#64) (by omega)
      (by framecalc using h1 : (region (p + 16#64) (16 * n) ⋆ _) m)
    unfold magSlotsAt; framecalc using h2

theorem magSlotsAt_to_regionQ :
    ∀ (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64},
      16 * n ≤ 2 ^ 64 → (magSlotsAt p n ⋆ R) m → (region p (16 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by simpa [magSlotsAt, region_zero] using hm
  | n + 1, p, R, m, hfit, hm => by
    unfold magSlotsAt at hm
    have h1 := sep_mono (P' := region p 16) (fun _ h => magSlot_to_region16 h)
      (by framecalc using hm : (MagSlot p ⋆ _) m)
    have h2 := magSlotsAt_to_regionQ n (p + 16#64) (by omega)
      (by framecalc using h1 : (magSlotsAt (p + 16#64) n ⋆ _) m)
    have hsum : 16 + 16 * n = 16 * (n + 1) := by omega
    rw [← hsum]; exact region_merge_step (m := m) (a := 16) (b := 16 * n) (by omega)
      (by framecalc using h2 : (region p 16 ⋆ region (p + 16#64) (16 * n) ⋆ _) m)

@[expose] def evalZPolyRat : FmpzPoly → Rat → Rat
  | [], _ => 0
  | c :: cs, x => (c : Rat) + x * evalZPolyRat cs x

theorem evalZPolyComplex_ofRat_real : ∀ (Q : FmpzPoly) (x : Rat),
    evalZPolyComplex Q (CReal.ofRat x, 0) = (CReal.ofRat (evalZPolyRat Q x), 0)
  | [], _ => rfl
  | c :: cs, x => by
    change CComplex.cAdd (CReal.ofRat (c : Rat), 0)
        (CComplex.cMul (CReal.ofRat x, 0) (evalZPolyComplex cs (CReal.ofRat x, 0))) =
      (CReal.ofRat ((c : Rat) + x * evalZPolyRat cs x), 0)
    rw [evalZPolyComplex_ofRat_real cs x]
    apply Prod.ext
    · change CReal.ofRat (c : Rat) + (CReal.ofRat x * CReal.ofRat (evalZPolyRat cs x) - 0 * 0) = _
      rw [CReal.mul_zero, CReal.sub_zero, ← CReal.ofRat_mul, ← CReal.ofRat_add]
    · change (0 : CReal) + (CReal.ofRat x * 0 + 0 * CReal.ofRat (evalZPolyRat cs x)) = 0
      grind

theorem rat_abs_mul_nonneg {x y : Rat} (hx : 0 ≤ x) : (x * y).abs = x * y.abs := by
  unfold Rat.abs
  split
  · rename_i hxy
    split
    · rfl
    · rename_i hy
      have hnp : x * y ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_left (show y ≤ 0 by grind) hx
        rw [Rat.mul_zero] at h; exact h
      grind
  · rename_i hxy
    split
    · rename_i hy; exact absurd (Rat.mul_nonneg hx hy) hxy
    · grind

theorem zPolyIsNormal_tail {c : Int} {cs : FmpzPoly} (hcs : cs ≠ [])
    (hnorm : zPolyIsNormal (c :: cs)) : zPolyIsNormal cs := by
  unfold zPolyIsNormal at hnorm ⊢
  have hstep : zPolyNormalise (c :: cs) =
      match zPolyNormalise cs with | [] => if c = 0 then [] else [c] | cs' => c :: cs' := rfl
  rw [hstep] at hnorm
  cases h : zPolyNormalise cs with
  | nil =>
    rw [h] at hnorm
    by_cases hc : c = 0 <;> simp only [hc, ↓reduceIte] at hnorm
    · cases hnorm
    · cases hnorm; exact absurd rfl hcs
  | cons y ys => rw [h] at hnorm; exact (List.cons.inj hnorm).2

theorem evalZPolyRat_unbounded :
    ∀ (Q : FmpzPoly), zPolyIsNormal Q → 2 ≤ Q.length →
      ∀ B : Rat, ∃ x : Rat, 1 ≤ x ∧ B < (evalZPolyRat Q x).abs
  | [], _, hlen, _ => by simp at hlen
  | [_], _, hlen, _ => by simp at hlen
  | [c, a], hnorm, _, B => by
    have haNz : a ≠ 0 := by have := zPolyIsNormal_last_ne_zero hnorm (by simp); simpa using this
    have haAbs : (1 : Rat) ≤ (a : Rat).abs := by
      have h : (1 : Int) ≤ a ∨ a ≤ -1 := by omega
      rcases h with h1 | h1
      · have hr : ((1 : Int) : Rat) ≤ (a : Rat) := by exact_mod_cast h1
        unfold Rat.abs; split <;> grind
      · have hr : (a : Rat) ≤ ((-1 : Int) : Rat) := by exact_mod_cast h1
        unfold Rat.abs; split <;> grind
    let x : Rat := max 1 ((c : Rat).abs + B.abs + 1)
    have hx1 : 1 ≤ x := by dsimp only [x]; grind
    have hax : (c : Rat).abs + B.abs + 1 ≤ (x * (a : Rat)).abs := by
      have h1 : x * 1 ≤ x * (a : Rat).abs := Rat.mul_le_mul_of_nonneg_left haAbs (by grind)
      rw [rat_abs_mul_nonneg (by grind)]; dsimp only [x] at *; grind
    refine ⟨x, hx1, ?_⟩
    simp only [evalZPolyRat, Rat.mul_zero, Rat.add_zero]
    unfold Rat.abs at hax ⊢; split at hax <;> split <;> grind
  | c :: d :: e :: cs, hnorm, _, B => by
    have hsubNorm : zPolyIsNormal (d :: e :: cs) := zPolyIsNormal_tail (by simp) hnorm
    obtain ⟨x, hx1, hxB⟩ := evalZPolyRat_unbounded (d :: e :: cs) hsubNorm (by simp)
      ((c : Rat).abs + B.abs + 1)
    have hmul : (evalZPolyRat (d :: e :: cs) x).abs ≤ (x * evalZPolyRat (d :: e :: cs) x).abs := by
      have h1 : 1 * (evalZPolyRat (d :: e :: cs) x).abs ≤ x * (evalZPolyRat (d :: e :: cs) x).abs :=
        Rat.mul_le_mul_of_nonneg_right hx1 (by unfold Rat.abs; split <;> grind)
      rw [rat_abs_mul_nonneg (by grind)]; grind
    refine ⟨x, hx1, ?_⟩
    simp only [evalZPolyRat]
    have htri : (x * evalZPolyRat (d :: e :: cs) x).abs - (c : Rat).abs ≤
        ((c : Rat) + x * evalZPolyRat (d :: e :: cs) x).abs := by
      unfold Rat.abs; split <;> split <;> split <;> grind
    have hB : B ≤ B.abs := by unfold Rat.abs; split <;> grind
    have hlt1 : B < (x * evalZPolyRat (d :: e :: cs) x).abs - (c : Rat).abs := by grind
    exact Classical.byContradiction fun h =>
      Rat.not_lt.mpr (Rat.le_trans htri (Rat.not_lt.mp h)) hlt1

theorem zPolyDerivAux_normal :
    ∀ (k : Nat) (cs : FmpzPoly), 1 ≤ k → zPolyIsNormal cs → cs ≠ [] →
      zPolyIsNormal (zPolyDerivAux k cs) ∧ (zPolyDerivAux k cs).length = cs.length
  | _, [], _, _, hne => absurd rfl hne
  | k, [a], hk, hnorm, _ => by
    have ha : a ≠ 0 := by have := zPolyIsNormal_last_ne_zero hnorm (by simp); simpa using this
    have hka : (k : Int) * a ≠ 0 := Int.mul_ne_zero (by omega) ha
    refine ⟨?_, rfl⟩
    unfold zPolyIsNormal zPolyDerivAux
    show [(k : Int) * a] =
      match zPolyNormalise [] with
      | [] => if (k : Int) * a = 0 then [] else [(k : Int) * a]
      | cs' => (k : Int) * a :: cs'
    simp only [zPolyNormalise, hka, ↓reduceIte]
  | k, a :: b :: rest, hk, hnorm, _ => by
    have hsub : zPolyIsNormal (b :: rest) := zPolyIsNormal_tail (by simp) hnorm
    obtain ⟨hn, hl⟩ := zPolyDerivAux_normal (k + 1) (b :: rest) (by omega) hsub (by simp)
    refine ⟨?_, by rw [zPolyDerivAux, List.length_cons, hl]; rfl⟩
    unfold zPolyIsNormal at hn ⊢
    rw [zPolyDerivAux]
    have hstep : zPolyNormalise ((k : Int) * a :: zPolyDerivAux (k + 1) (b :: rest)) =
        match zPolyNormalise (zPolyDerivAux (k + 1) (b :: rest)) with
        | [] => if (k : Int) * a = 0 then [] else [(k : Int) * a]
        | cs' => (k : Int) * a :: cs' := rfl
    rw [hstep, ← hn]
    cases h : zPolyDerivAux (k + 1) (b :: rest) with
    | nil => simp [h] at hl
    | cons y ys => rfl

theorem krawczyk_deriv_indet_false {P : FmpzPoly} {vIm : ArbVal} {w6 : AcbVal}
    (hPnorm : zPolyIsNormal P) (hPlen : 3 ≤ P.length)
    (hIm0 : vIm.contains 0)
    (hw6 : ∀ u : CComplex, AcbVal.contains u (ArbVal.indet, vIm) →
      w6.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hw6_nz : ¬ w6.contains (0, 0)) : False := by
  have h0in : w6.contains (evalZPolyComplex (zPolyDeriv P) (CReal.ofRat 0, 0)) :=
    hw6 (CReal.ofRat 0, 0) ⟨trivial, hIm0⟩
  rw [evalZPolyComplex_ofRat_real] at h0in
  have hw6im0 : w6.2.contains 0 := h0in.2
  cases hw6re : w6.1 with
  | indet => exact hw6_nz ⟨by rw [hw6re]; trivial, hw6im0⟩
  | ball b =>
    rcases P with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩ <;> simp at hPlen
    have hsub : zPolyIsNormal (c1 :: c2 :: rest) := zPolyIsNormal_tail (by simp) hPnorm
    obtain ⟨hDn, hDl⟩ := zPolyDerivAux_normal 1 (c1 :: c2 :: rest) (by omega) hsub (by simp)
    have hDeq : zPolyDeriv (c0 :: c1 :: c2 :: rest) = zPolyDerivAux 1 (c1 :: c2 :: rest) := by
      unfold zPolyDeriv; exact hDn.symm
    have hDnorm : zPolyIsNormal (zPolyDeriv (c0 :: c1 :: c2 :: rest)) := hDeq ▸ hDn
    have hDlen : 2 ≤ (zPolyDeriv (c0 :: c1 :: c2 :: rest)).length := by
      rw [hDeq, hDl]; simp
    obtain ⟨x, _, hxB⟩ := evalZPolyRat_unbounded _ hDnorm hDlen (b.mid.abs + b.rad)
    have hxin := hw6 (CReal.ofRat x, 0) ⟨trivial, hIm0⟩
    rw [evalZPolyComplex_ofRat_real] at hxin
    have hre := hxin.1; rw [hw6re] at hre
    have hlo := (CReal.ofRat_le_iff _ _).mp hre.1
    have hhi := (CReal.ofRat_le_iff _ _).mp hre.2
    have hbabs : b.mid ≤ b.mid.abs ∧ -b.mid ≤ b.mid.abs := by unfold Rat.abs; split <;> grind
    unfold Rat.abs at hxB; split at hxB <;> grind

/-! ## 15–18. `qqbar_eval_poly_core`, `eval_poly_acb`, `eval_poly_deriv_acb`, `poly_max_bits` -/

theorem eval_collapse200 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ ArbSlot (p + 160#64) ⋆ R) m) :
    (region p 200 ⋆ R) m := by
  have hr1 :=
    acbSlotsAt_to_regionQ 2 p (m := m) (by decide) (by simp only [acbSlotsAt]; framecalc using h)
  have hr2 := sep_mono (P' := region (p + 160#64) 40) (fun _ x => q_arbSlot_to_region40 x)
    (by framecalc using hr1 : (ArbSlot (p + 160#64) ⋆ _) m)
  have hr200 := region_merge_step (m := m) (a := 160) (b := 40) (by decide)
    (by framecalc using hr2 : (region p 160 ⋆ region (p + 160#64) 40 ⋆ _) m)
  framecalc using hr200

@[expose] def EvalJoinInv (ctx pool resPtr pPtr zPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal)
    (isDeriv : BitVec 64) (R : Mem 64 → Prop) (okJ : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (used : Nat) (vresJ : AcbVal),
    (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
    (okJ = 1#64 →
      (∀ u : CComplex, vz.contains u →
        vresJ.contains (evalZPolyC (if isDeriv = 0#64 then P else zPolyDeriv P) u)) ∧
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ AcbAt stJ resPtr vresJ ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) ∧
    (okJ = 0#64 →
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ)

@[expose] def EvalPostInv (ctx pool resPtr pPtr zPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal)
    (isDeriv : BitVec 64) (R : Mem 64 → Prop) (okE : BitVec 64) (mE : Mem 64) : Prop :=
  ∃ (stE : PoolState) (vwE : AcbVal),
    (okE = 0#64 ∨ okE = 1#64) ∧ stE.Wf ∧ st.Extends stE ∧
    (okE = 1#64 →
      (∀ u : CComplex, vz.contains u →
        vwE.contains (evalZPolyC (if isDeriv = 0#64 then P else zPolyDeriv P) u)) ∧
      (ArbCtxPtrs ctx pool stE (scrPtr + 200#64) (scrCap - 200) ⋆
       AcbAt stE scrPtr vwE ⋆ AcbAt stE (scrPtr + 80#64) vz ⋆
       ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stE pPtr P allocP) dP ⋆ AcbAt stE zPtr vz ⋆ R) mE) ∧
    (okE = 0#64 →
      (ArbCtxPtrs ctx pool stE (scrPtr + 200#64) (scrCap - 200) ⋆
       AcbSlot scrPtr ⋆ AcbAt stE (scrPtr + 80#64) vz ⋆
       ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stE pPtr P allocP) dP ⋆ AcbAt stE zPtr vz ⋆ R) mE)

@[expose] def EvalLoopInv (ctx pool resPtr pPtr zPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal)
    (isDeriv : BitVec 64) (isD : Bool) (R : Mem 64 → Prop) (i okL : BitVec 64)
    (mL : Mem 64) : Prop :=
  ∃ (stL : PoolState) (vw0 : AcbVal),
    stL.Wf ∧ st.Extends stL ∧ (okL = 0#64 ∨ okL = 1#64) ∧
    isDeriv.toNat ≤ i.toNat ∧ i.toNat ≤ P.length - 1 ∧
    (okL = 1#64 →
      (∀ u : CComplex, vz.contains u → vw0.contains (hornerSuffix P isD i.toNat u)) ∧
      (ArbCtxPtrs ctx pool stL (scrPtr + 200#64) (scrCap - 200) ⋆
       AcbAt stL scrPtr vw0 ⋆ AcbAt stL (scrPtr + 80#64) vz ⋆
       ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) mL) ∧
    (okL = 0#64 →
      (ArbCtxPtrs ctx pool stL (scrPtr + 200#64) (scrCap - 200) ⋆
       AcbSlot scrPtr ⋆ AcbAt stL (scrPtr + 80#64) vz ⋆
       ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) mL)

theorem q_eval_denotes_zero_eq {st : PoolState} {z : Int}
    (hd : BigInt.Denotes st 1#64 z) : z = 0 := by
  rcases hd with ⟨hz, heq⟩ | ⟨_, _, heven, _⟩
  · have h1 := congrArg BitVec.toNat heq
    have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1n, encodeInline_toNat hz] at h1
    unfold isInlineInt at hz; split at h1 <;> omega
  · exact absurd heven (by decide)

theorem q_poly_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st' p P alloc) d ⋆ R) m :=
  sep_mono (P' := WithDom (FmpzPolyAtCap st' p P alloc) d)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) hm

theorem eval_mono_w0 {st1 st2 : PoolState} {p zPtr pPtr : BitVec 64} {vw vz : AcbVal}
    {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st1.Extends st2)
    (hm : (AcbAt st1 p vw ⋆ AcbAt st1 (p + 80#64) vz ⋆ AcbAt st1 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R) m) :
    (AcbAt st2 p vw ⋆ AcbAt st2 (p + 80#64) vz ⋆ AcbAt st2 zPtr vz ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m := by
  have h1 :=
    sep_mono (P' := AcbAt st2 p vw) (fun _ h =>
      q_acbAt_mono hExt h) (by framecalc using hm : (AcbAt st1 p vw ⋆ _) m)
  have h2 :=
    sep_mono (P' := AcbAt st2 (p + 80#64) vz) (fun _ h =>
      q_acbAt_mono hExt h) (by framecalc using h1 : (AcbAt st1 (p + 80#64) vz ⋆ _) m)
  have h3 :=
    sep_mono (P' := AcbAt st2 zPtr vz) (fun _ h =>
      q_acbAt_mono hExt h) (by framecalc using h2 : (AcbAt st1 zPtr vz ⋆ _) m)
  have h4 :=
    q_poly_mono hExt (by framecalc using h3 : (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m)
  framecalc using h4

/-! ## 19–21. `qqbar_krawczyk_cert`, `qqbar_point_newton_to_box`, & `qqbar_refine_enclosure` -/

theorem dyadicVal_1_pos (e : Int) : 0 < dyadicVal 1 e := by
  unfold dyadicVal
  have h1 : ((1 : Int) : Rat) = 1 := rfl
  rw [h1]
  split
  · rw [Rat.one_mul]; exact Rat.pow_pos (by decide)
  · rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

theorem krawczyk_cert_finish_sound {P : FmpzPoly} {mRe mIm : Rat} {rOpt : Option Rat}
    {isReal : Bool} {w1 w2 w3 w4 w5 w6 w7 w8 w9 : AcbVal}
    (hPnorm : zPolyIsNormal P) (hPlen : 2 ≤ P.length)
    (hrPos : ∀ r : Rat, rOpt = some r → 0 < r)
    (hrealM : isReal = true → mIm = 0)
    (hw1 : w1.contains (evalZPolyComplex P (CReal.ofRat mRe, CReal.ofRat mIm)))
    (hw2 : w2.contains (evalZPolyComplex (zPolyDeriv P) (CReal.ofRat mRe, CReal.ofRat mIm)))
    (hw2_nz : ¬ w2.contains (0, 0))
    (hw3 : ∀ u v : CComplex, w1.contains u → w2.contains v → v ≠ (0, 0) →
      w3.contains (cComplexDiv u v))
    (hw4Eq : (rOpt = none → w4 = (.indet, if isReal then .ball (RatBall.point 0) else .indet)) ∧
      (∀ r : Rat, rOpt = some r → ∃ hnn : 0 ≤ r, w4 = (.ball ⟨mRe, r, hnn⟩,
        if isReal then .ball (RatBall.point 0) else .ball ⟨mIm, r, hnn⟩)))
    (hw5Eq : (rOpt = none → w5 = (.indet, if isReal then .ball (RatBall.point 0) else .indet)) ∧
      (∀ r : Rat, rOpt = some r → ∃ hnn : 0 ≤ r, w5 = (.ball ⟨0, r, hnn⟩,
        if isReal then .ball (RatBall.point 0) else .ball ⟨0, r, hnn⟩)))
    (hw6 : ∀ u : CComplex, w4.contains u → w6.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hw6_nz : ¬ w6.contains (0, 0))
    (hw7 : ∀ d v δ : CComplex, w6.contains d → w2.contains v → v ≠ (0, 0) → w5.contains δ →
      w7.contains (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv d v)) δ))
    (hw8 : ∀ s : CComplex, w3.contains s →
      w8.contains (CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) s))
    (hw9 : ∀ a b : CComplex, w8.contains a → w7.contains b →
      w9.contains (CComplex.cAdd a b) ∨
        (isReal = true ∧ w9.1.contains (CComplex.cAdd a b).1 ∧ w9.2 = .ball (RatBall.point 0)))
    (hsub : ∀ u : CComplex, w9.contains u → w4.contains u) :
    ∃ z0 : CComplex, w9.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
      ∀ u : CComplex, w9.contains u → evalZPolyC P u = (0, 0) → u = z0 := by
  cases rOpt with
  | some r =>
    have hrp : 0 < r := hrPos r rfl
    obtain ⟨_, hw4⟩ := hw4Eq.2 r rfl
    obtain ⟨_, hw5⟩ := hw5Eq.2 r rfl
    have hw9' : ∀ a b : CComplex, w8.contains a → w7.contains b →
        (isReal = true → (CComplex.cAdd a b).2 = 0) → w9.contains (CComplex.cAdd a b) := by
      intro a b ha hb hIm
      rcases hw9 a b ha hb with h | ⟨hR, h1, h2⟩
      · exact h
      · exact ⟨h1, by rw [h2, hIm hR]; exact ArbVal.contains_point 0⟩
    have hK := qqbar_krawczyk_exists_unique hrp hrealM hw1 hw2 hw2_nz hw3
      (by rwa [← hw4]) hw6_nz (by rwa [← hw5]) hw8 hw9' (by rwa [← hw4])
    obtain ⟨⟨z0, hcon, hroot, huniq⟩, _⟩ := hK
    exact ⟨z0, hcon, by rwa [evalZPolyC_eq_evalZPolyComplex],
      fun u hu hpu => huniq u hu (by rwa [evalZPolyC_eq_evalZPolyComplex] at hpu)⟩
  | none =>
    have hw4 := hw4Eq.1 rfl
    have hw5 := hw5Eq.1 rfl
    by_cases h3 : 3 ≤ P.length
    · have hIm0 : (if isReal then ArbVal.ball (RatBall.point 0) else ArbVal.indet).contains 0 := by
        cases isReal
        · trivial
        · exact ArbVal.contains_point 0
      rw [hw4] at hw6
      exact False.elim (krawczyk_deriv_indet_false hPnorm h3 hIm0 hw6 hw6_nz)
    · have h2 : P.length = 2 := by omega
      rcases P with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at h2
      have hc1Nz : c1 ≠ 0 := by
        have := zPolyIsNormal_last_ne_zero hPnorm (by simp); simpa using this
      let z0 : CComplex := (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0)
      have hroot : evalZPolyComplex [c0, c1] z0 = (0, 0) :=
        (evalZPolyComplex_linear_iff hc1Nz z0).mpr rfl
      have huniq : ∀ u : CComplex, evalZPolyComplex [c0, c1] u = (0, 0) → u = z0 :=
        fun u hu => (evalZPolyComplex_linear_iff hc1Nz u).mp hu
      have hm_in4 : w4.contains (CReal.ofRat mRe, CReal.ofRat mIm) := by
        rw [hw4]; cases hR : isReal with
        | false => exact ⟨trivial, trivial⟩
        | true => rw [hrealM hR]; exact ⟨trivial, ArbVal.contains_point 0⟩
      have h0_in5 : w5.contains (0, 0) := by
        rw [hw5]; cases isReal with
        | false => exact ⟨trivial, trivial⟩
        | true => exact ⟨trivial, ArbVal.contains_point 0⟩
      have hd_eq : ∀ u : CComplex, evalZPolyComplex (zPolyDeriv [c0, c1]) u =
        (CReal.ofRat (c1 : Rat), 0) := fun u => by
        have hdn : zPolyDeriv [c0, c1] = [c1] := by
          change zPolyNormalise ((1 : Int) * c1 :: []) = [c1]
          rw [Int.one_mul]
          change (if c1 = 0 then [] else [c1]) = [c1]
          simp [hc1Nz]
        rw [hdn]; change CComplex.ofRat (c1 : Rat) + u * 0 = CComplex.ofRat (c1 : Rat); grind
      have hc1C_ne : (CReal.ofRat (c1 : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
        have h1 := congrArg Prod.fst h
        have h2' : (c1 : Rat) = 0 := CReal.ofRat_inj.mp h1
        exact hc1Nz (by exact_mod_cast h2')
      have hd_in2 : w2.contains (CReal.ofRat (c1 : Rat), 0) := by
        rwa [← hd_eq (CReal.ofRat mRe, CReal.ofRat mIm)]
      have hd_in6 : w6.contains (CReal.ofRat (c1 : Rat), 0) := by
        rw [← hd_eq (CReal.ofRat mRe, CReal.ofRat mIm)]; exact hw6 _ hm_in4
      have hPm : evalZPolyComplex [c0, c1] (CReal.ofRat mRe, CReal.ofRat mIm) =
          CComplex.cMul (CReal.ofRat (c1 : Rat),
            0) (CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) z0) := by
        change CComplex.ofRat (c0 : Rat) + (CReal.ofRat mRe,
          CReal.ofRat mIm) * (CComplex.ofRat (c1 : Rat) + _ * 0) =
          CComplex.ofRat (c1 : Rat) * ((CReal.ofRat mRe, CReal.ofRat mIm) - z0)
        change CComplex.ofRat (c0 : Rat) + z0 * (CComplex.ofRat (c1 : Rat) + z0 * 0) =
          (0 : CComplex) at hroot
        grind
      have hdiv3 : cComplexDiv (evalZPolyComplex [c0, c1] (CReal.ofRat mRe, CReal.ofRat mIm))
          (CReal.ofRat (c1 : Rat), 0) = CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) z0 := by
        rw [hPm, cComplexDiv_eq_cDiv]
        have hinv := CComplex.cInv_cMul_cancel hc1C_ne
        change CComplex.cInv (CReal.ofRat (c1 : Rat), 0) * (CReal.ofRat (c1 : Rat), 0) =
          (1 : CComplex) at hinv
        change ((CReal.ofRat (c1 : Rat), 0) * ((CReal.ofRat mRe, CReal.ofRat mIm) - z0)) *
          CComplex.cInv (CReal.ofRat (c1 : Rat), 0) = _
        grind
      have hz0_in8 : w8.contains z0 := by
        have h3in := hw3 _ _ hw1 hd_in2 hc1C_ne; rw [hdiv3] at h3in
        have h8in := hw8 _ h3in
        have heq : CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm)
            (CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) z0) = z0 := by
          change (CReal.ofRat mRe, CReal.ofRat mIm) - ((CReal.ofRat mRe, CReal.ofRat mIm) - z0) =
            z0; grind
        rwa [heq] at h8in
      have h0_in7 : w7.contains (0, 0) := by
        have h7in := hw7 _ _ _ hd_in6 hd_in2 hc1C_ne h0_in5
        have h0eq :
          CComplex.cMul (CComplex.cSub (1,
            0) (cComplexDiv (CReal.ofRat (c1 : Rat), 0) (CReal.ofRat (c1 : Rat), 0))) (0, 0) = (0,
              0) := by
          change _ * (0 : CComplex) = (0 : CComplex); grind
        rwa [h0eq] at h7in
      have hz0_in9 : w9.contains z0 := by
        have hadd : CComplex.cAdd z0 (0, 0) = z0 := by change z0 + (0 : CComplex) = z0; grind
        rcases hw9 z0 (0, 0) hz0_in8 h0_in7 with h | ⟨_, h1, h2'⟩
        · rwa [hadd] at h
        · rw [hadd] at h1; exact ⟨h1, by rw [h2']; exact ArbVal.contains_point 0⟩
      refine ⟨z0, hz0_in9, by rwa [evalZPolyC_eq_evalZPolyComplex], fun u _ hu => ?_⟩
      rw [evalZPolyC_eq_evalZPolyComplex] at hu; exact huniq u hu

theorem krawczyk_merge848 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 800 ⋆ region (p + 800#64) 48 ⋆ R) m) : (region p 848 ⋆ R) m := by
  have u := region_merge_step (m := m) (a := 800) (b := 48) (by decide)
    (by framecalc using h : (region p 800 ⋆ region (p + 800#64) 48 ⋆ _) m)
  framecalc using u

theorem krawczyk_split_s1 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 848 ⋆ R) m) :
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 240#64) ⋆
     region (p + 320#64) 528 ⋆ R) m := by
  have h1 : (region p (320 + 528) ⋆ R) m := h
  rw [region_split (by decide)] at h1
  have h2 :=
    region_to_acbSlotsAtQ 4 p (m := m) (by decide) (by framecalc using h1 : (region p 320 ⋆ _) m)
  simp only [acbSlotsAt] at h2
  rw [show p + 80#64 + 80#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl,
      show p + 160#64 + 80#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl] at h2
  framecalc using h2

theorem krawczyk_collapse_s1 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 240#64) ⋆
     region (p + 320#64) 528 ⋆ R) m) : (region p 848 ⋆ R) m := by
  have h1 := acbSlotsAt_to_regionQ 4 p (m := m) (by decide) (by
    simp only [acbSlotsAt]
    rw [show p + 80#64 + 80#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl,
        show p + 160#64 + 80#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using h)
  have u := region_merge_step (m := m) (a := 320) (b := 528) (by decide)
    (by framecalc using h1 : (region p 320 ⋆ region (p + 320#64) 528 ⋆ _) m)
  framecalc using u

theorem krawczyk_split_s2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 320#64) 528 ⋆ R) m) :
    (AcbSlot (p + 320#64) ⋆ AcbSlot (p + 400#64) ⋆ region (p + 480#64) 320 ⋆
     MagSlot (p + 800#64) ⋆ MagSlot (p + 816#64) ⋆ MagSlot (p + 832#64) ⋆ R) m := by
  have h1 : (region (p + 320#64) (160 + 368) ⋆ R) m := h
  rw [region_split (by decide), show p + 320#64 + 160#64 = p + 480#64 by
    rw [BitVec.add_assoc]; rfl] at h1
  have h2 :=
    region_to_acbSlotsAtQ 2 (p + 320#64) (m :=
      m) (by decide) (by framecalc using h1 : (region (p + 320#64) 160 ⋆ _) m)
  simp only [acbSlotsAt] at h2
  rw [show p + 320#64 + 80#64 = p + 400#64 by rw [BitVec.add_assoc]; rfl] at h2
  have h3 :
    (region (p + 480#64) (320 + 48) ⋆ (AcbSlot (p + 320#64) ⋆ AcbSlot (p + 400#64) ⋆ R)) m := by
      framecalc using h2
  rw [region_split (by decide), show p + 480#64 + 320#64 = p + 800#64 by
    rw [BitVec.add_assoc]; rfl] at h3
  have h4 :=
    region_to_magSlotsAtQ 3 (p + 800#64) (m :=
      m) (by decide) (by framecalc using h3 : (region (p + 800#64) 48 ⋆ _) m)
  simp only [magSlotsAt] at h4
  rw [show p + 800#64 + 16#64 = p + 816#64 by rw [BitVec.add_assoc]; rfl,
      show p + 816#64 + 16#64 = p + 832#64 by rw [BitVec.add_assoc]; rfl] at h4
  framecalc using h4

theorem krawczyk_merge_mw {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (MagSlot (p + 800#64) ⋆ MagSlot (p + 816#64) ⋆ MagSlot (p + 832#64) ⋆ R) m) :
    (region (p + 800#64) 48 ⋆ R) m := by
  have h1 := magSlotsAt_to_regionQ 3 (p + 800#64) (m := m) (by decide) (by
    simp only [magSlotsAt]
    rw [show p + 800#64 + 16#64 = p + 816#64 by rw [BitVec.add_assoc]; rfl,
        show p + 816#64 + 16#64 = p + 832#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using h)
  framecalc using h1

theorem krawczyk_split_s3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 480#64) 320 ⋆ R) m) :
    (AcbSlot (p + 480#64) ⋆ AcbSlot (p + 560#64) ⋆ AcbSlot (p + 640#64) ⋆ AcbSlot (p + 720#64) ⋆
      R) m := by
  have h1 := region_to_acbSlotsAtQ 4 (p + 480#64) (m := m) (by decide) h
  simp only [acbSlotsAt] at h1
  rw [show p + 480#64 + 80#64 = p + 560#64 by rw [BitVec.add_assoc]; rfl,
      show p + 560#64 + 80#64 = p + 640#64 by rw [BitVec.add_assoc]; rfl,
      show p + 640#64 + 80#64 = p + 720#64 by rw [BitVec.add_assoc]; rfl] at h1
  framecalc using h1

theorem krawczyk_collapse_s3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ AcbSlot (p + 240#64) ⋆
     AcbSlot (p + 320#64) ⋆ AcbSlot (p + 400#64) ⋆ AcbSlot (p + 480#64) ⋆ AcbSlot (p + 560#64) ⋆
     AcbSlot (p + 640#64) ⋆ AcbSlot (p + 720#64) ⋆ region (p + 800#64) 48 ⋆ R) m) :
    (region p 848 ⋆ R) m := by
  have h1 := acbSlotsAt_to_regionQ 10 p (m := m) (by decide) (by
    simp only [acbSlotsAt]
    rw [show p + 80#64 + 80#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl,
        show p + 160#64 + 80#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl,
        show p + 240#64 + 80#64 = p + 320#64 by rw [BitVec.add_assoc]; rfl,
        show p + 320#64 + 80#64 = p + 400#64 by rw [BitVec.add_assoc]; rfl,
        show p + 400#64 + 80#64 = p + 480#64 by rw [BitVec.add_assoc]; rfl,
        show p + 480#64 + 80#64 = p + 560#64 by rw [BitVec.add_assoc]; rfl,
        show p + 560#64 + 80#64 = p + 640#64 by rw [BitVec.add_assoc]; rfl,
        show p + 640#64 + 80#64 = p + 720#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using h)
  exact krawczyk_merge848 (m := m) (by framecalc using h1)

theorem krawczyk_ptrs {w mw p : BitVec 64} (hw : w = p) (hmw : mw = p + 800#64) :
    (w + BitVec.signExtend 64 (1 : BitVec 32) * 80 = p + 80#64) ∧
    (w + BitVec.signExtend 64 (2 : BitVec 32) * 80 = p + 160#64) ∧
    (w + BitVec.signExtend 64 (3 : BitVec 32) * 80 = p + 240#64) ∧
    (w + BitVec.signExtend 64 (4 : BitVec 32) * 80 = p + 320#64) ∧
    (w + BitVec.signExtend 64 (5 : BitVec 32) * 80 = p + 400#64) ∧
    (w + BitVec.signExtend 64 (6 : BitVec 32) * 80 = p + 480#64) ∧
    (w + BitVec.signExtend 64 (7 : BitVec 32) * 80 = p + 560#64) ∧
    (w + BitVec.signExtend 64 (8 : BitVec 32) * 80 = p + 640#64) ∧
    (w + BitVec.signExtend 64 (9 : BitVec 32) * 80 = p + 720#64) ∧
    (mw + BitVec.signExtend 64 (1 : BitVec 32) * 16 = p + 816#64) ∧
    (mw + BitVec.signExtend 64 (2 : BitVec 32) * 16 = p + 832#64) := by
  subst hw; subst hmw
  refine ⟨by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by decide],
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 by decide],
    by rw [show BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 by decide],
    by rw [show BitVec.signExtend 64 (4 : BitVec 32) * 80 = 320#64 by decide],
    by rw [show BitVec.signExtend 64 (5 : BitVec 32) * 80 = 400#64 by decide],
    by rw [show BitVec.signExtend 64 (6 : BitVec 32) * 80 = 480#64 by decide],
    by rw [show BitVec.signExtend 64 (7 : BitVec 32) * 80 = 560#64 by decide],
    by rw [show BitVec.signExtend 64 (8 : BitVec 32) * 80 = 640#64 by decide],
    by rw [show BitVec.signExtend 64 (9 : BitVec 32) * 80 = 720#64 by decide],
    by rw [show BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 by decide, BitVec.add_assoc]; rfl,
    by rw [show BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 by decide, BitVec.add_assoc]; rfl⟩

theorem krawczyk_mag_val_nonneg {man exp : BitVec 64} {r : Rat}
    (hval : MagWord.val man exp = some r) : 0 ≤ r := by
  unfold MagWord.val at hval; split at hval
  · simp at hval
  · split at hval
    · cases hval; decide
    · cases hval; unfold dyadicVal
      have hmR : (0 : Rat) ≤ ((man.toNat : Int) : Rat) := by
        rw [Rat.intCast_natCast]; exact @Rat.natCast_nonneg man.toNat
      split
      · exact Rat.mul_nonneg hmR (@Rat.pow_nonneg 2 (exp.toInt - 30).toNat (by decide))
      · rw [Rat.div_def];
        exact Rat.mul_nonneg hmR (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))

theorem krawczyk_pack_ball {st : PoolState} {p : BitVec 64} {q : Rat} {rOpt : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnn : ∀ r : Rat, rOpt = some r → 0 ≤ r)
    (hm : (ArfAt st p (.finite q) ⋆ MagAt (p + 24#64) rOpt ⋆ R) m) :
    ∃ v : ArbVal,
      ((rOpt = none → v = .indet) ∧
       (∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r, v = .ball ⟨q, r, h0⟩)) ∧
      (ArbAt st p v ⋆ R) m := by
  cases rOpt with
  | none =>
    exact ⟨.indet, ⟨fun _ => rfl, (fun _ h => by cases h)⟩,
      q_arbAt_pack (v := .indet) (Or.inr rfl) hm⟩
  | some r =>
    have h0 := hnn r rfl
    exact ⟨.ball ⟨q, r, h0⟩, ⟨(fun h => by cases h), (fun _ hr => by cases hr; exact ⟨h0, rfl⟩)⟩,
      q_arbAt_pack (v := .ball ⟨q, r, h0⟩) ⟨rfl, rfl⟩ hm⟩


@[expose] def EvalStepInv (ctx pool resPtr pPtr zPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal)
    (isD : Bool) (R : Mem 64 → Prop) (iNat : Nat) (okS : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ (stS : PoolState) (vwS : AcbVal),
    stS.Wf ∧ st.Extends stS ∧ (okS = 0#64 ∨ okS = 1#64) ∧
    (okS = 1#64 →
      (∀ u : CComplex, vz.contains u → vwS.contains (hornerSuffix P isD iNat u)) ∧
      (ArbCtxPtrs ctx pool stS (scrPtr + 200#64) (scrCap - 200) ⋆
       AcbAt stS scrPtr vwS ⋆ AcbAt stS (scrPtr + 80#64) vz ⋆
       ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stS pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) mS) ∧
    (okS = 0#64 →
      (ArbCtxPtrs ctx pool stS (scrPtr + 200#64) (scrCap - 200) ⋆
       AcbSlot scrPtr ⋆ AcbAt stS (scrPtr + 80#64) vz ⋆
       ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
       WithDom (FmpzPolyAtCap stS pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) mS)

theorem eval_al_consts :
    ((((if (2 * 80 : BitVec 64).toNat = 0 then 8 else (2 * 80 : BitVec 64).toNat) + 7) / 8) * 8 =
      160) ∧
    ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 = 40) :=
  ⟨by decide, by decide⟩

theorem eval_join_body {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {isDeriv : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (∀ z : CComplex, vz.contains z →
          vres.contains (evalZPolyC (if isDeriv = 0#64 then P else zPolyDeriv P) z)) →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
          WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
          WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
        Q (0#64, ()) m'))
    {okJ : BitVec 64} {mJ : Mem 64}
    (hInv :
      EvalJoinInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isDeriv R okJ mJ) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (okJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vresJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
    exact ⟨hok1, hok2, (hQ 0#64 stJ (.indet, .indet) _ (Or.inl rfl) hwfJ hExtJ).2 rfl
      (by framecalc using hmR)⟩
  · obtain ⟨hev, hm1⟩ := h1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
    exact ⟨hok1, hok2, (hQ 1#64 stJ vresJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl hev
      (by framecalc using hmR)⟩

theorem eval_oom0_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} (ct : BitVec 64)
    {scrCap : Nat} {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {isDeriv : BitVec 64} {R R' : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf : st.Wf)
    (h40Al : (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 =
      40)
    (hctRes :
      (ct = 0#64 ∧ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R') m2) ∨
      (ct = scrPtr ∧ ct ≠ 0#64 ∧
        (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 ≤
          scrCap ∧
        (cell64 ctx pool ⋆
          cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8)) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap -
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8))) ⋆
          region scrPtr
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8) ⋆
          region (scrPtr + BitVec.ofNat 64
            ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8))
            (scrCap -
              ((((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) +
                7) / 8) * 8)) ⋆
          R') m2))
    (hR' : ∀ m, R' m → (BiPool.At pool st ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m) :
    EvalJoinInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isDeriv R 0#64 m2 := by
  rcases hctRes with ⟨_, hm2⟩ | ⟨_, _, h40Le, hm2⟩
  · have hm2' := sep_mono (P' := BiPool.At pool st ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) hR'
      ((congrFun (sep_comm _ R') m2).mp hm2)
    refine ⟨st, 0, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st,
      Nat.zero_le _, fun h => absurd h (by decide), fun _ => by
        have ha := acbCtxPtrs_to_arbCtx (m := m2) hcap58 hscrPos hscrFit
          (by unfold AcbCtxPtrs; framecalc using hm2' :
            (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m2)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
        framecalc using ha⟩
  · rw [h40Al] at h40Le hm2
    have hb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h40Le
    have hm2' := sep_mono (P' := BiPool.At pool st ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) hR'
      ((congrFun (sep_comm _ R') m2).mp hm2)
    refine ⟨st, 40, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st, h40Le,
      fun h => absurd h (by decide), fun _ => by
        have ha := acbCtxPtrs_to_arbCtx (m := m2) hb.1 hb.2.1 hb.2.2
          (by unfold AcbCtxPtrs; framecalc using hm2' :
            (AcbCtxPtrs ctx pool st (scrPtr + 40#64) (scrCap - 40) ⋆ _) m2)
        framecalc using ha⟩

theorem eval_deg_consts {P : FmpzPoly} (hlenGt : 0 < P.length) (hP58 : P.length < 2 ^ 58) :
    (BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 (P.length - 1)) ∧
    ((BitVec.ofNat 64 P.length - 1#64) * 8 = BitVec.ofNat 64 (8 * (P.length - 1))) := by
  have hP64 : P.length < 2 ^ 64 := by omega
  have hdegBv : BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 (P.length - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlt2 : P.length - 1 < 2 ^ 64 := by omega
    have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP64]
      omega
    rw [BitVec.toNat_sub_of_le h1Le]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP64, Nat.mod_eq_of_lt hlt2, h1Nat]
  refine ⟨hdegBv, ?_⟩
  rw [hdegBv]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem eval_init_w0_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stC : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {isDeriv ok0 : BitVec 64} {isD : Bool} {R : Mem 64 → Prop} {m4 : Mem 64} {topVal : Int}
    (hs2 : scrCap - 200 < 2 ^ 58 ∧ 0 < (scrPtr + 200#64).toNat ∧
      (scrPtr + 200#64).toNat + (scrCap - 200) < 2 ^ 64)
    (hwfC : stC.Wf) (hExtC : st.Extends stC) (hok01 : ok0 = 0#64 ∨ ok0 = 1#64)
    (hP64 : P.length < 2 ^ 64) (hlenGt : (if isD then 1 else 0) < P.length)
    (hdegBv : BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 (P.length - 1))
    (hisD : isDeriv = 0#64 ∨ isDeriv = 1#64) (hisDEq : isD = (isDeriv != 0#64))
    (htopVal : topVal = if isD then P.getD (P.length - 1) 0 * ((P.length - 1 : Nat) : Int)
      else P.getD (P.length - 1) 0)
    (hm4 : (ArbAt stC (scrPtr + 40#64) (.ball (RatBall.point 0)) ⋆
      (if ok0 = 1#64 then
        (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆
         ArbAt stC scrPtr (.ball (RatBall.point (topVal : Rat))) ⋆
         AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
         AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R)
      else
        (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆
         ArbSlot scrPtr ⋆ AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
         AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R)))
      m4) :
    EvalLoopInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isDeriv isD R
      (BitVec.ofNat 64 P.length - 1#64) ok0 m4 := by
  have hlt1 : P.length - 1 < 2 ^ 64 := by omega
  refine ⟨stC, (.ball (RatBall.point (topVal : Rat)), .ball (RatBall.point 0)),
    hwfC, hExtC, hok01,
    by rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
       rcases hisD with rfl | rfl <;> simp [hisDEq] at hlenGt ⊢ <;> omega,
    by rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]; exact Nat.le_refl _,
    fun h1 => ?_, fun h0 => ?_⟩
  · subst h1; simp only [↓reduceIte] at hm4
    have hw0P := q_acbAt_pack (by framecalc using hm4 :
      (ArbAt stC scrPtr (.ball (RatBall.point (topVal : Rat))) ⋆
       ArbAt stC (scrPtr + 40#64) (.ball (RatBall.point 0)) ⋆ _) m4)
    have hm4ctx := acbCtxPtrs_to_arbCtx (m := m4) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hw0P : (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆ _) m4)
    refine ⟨fun u _ => by
      rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, hornerSuffix_top hlenGt]
      rw [htopVal]; cases isD <;> exact AcbVal.contains_point _, by framecalc using hm4ctx⟩
  · subst h0; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hm4
    have hs := q_arbAt_to_slot_sep (by framecalc using hm4 : (ArbAt stC (scrPtr + 40#64) _ ⋆ _) m4)
    have hslot0 :=
      q_acbSlot_pack (by framecalc using hs : (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ _) m4)
    have hm4ctx := acbCtxPtrs_to_arbCtx (m := m4) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hslot0 :
        (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆ _) m4)
    framecalc using hm4ctx

theorem eval_step_reads_ci {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stL stM : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwM : AcbVal} {R : Mem 64 → Prop} {mM : Mem 64} {i : BitVec 64}
    (hs2 : scrCap - 200 < 2 ^ 58 ∧ 0 < (scrPtr + 200#64).toNat ∧
      (scrPtr + 200#64).toNat + (scrCap - 200) < 2 ^ 64)
    (hExtL : st.Extends stL) (hExtM : stL.Extends stM) (hiPos : 0 < i.toNat)
    (hiLe : i.toNat ≤ P.length - 1)
    (hmM : (AcbCtxPtrs ctx pool stM (scrPtr + 200#64) (scrCap - 200) ⋆
      AcbAt stM scrPtr vwM ⋆ AcbAt stM (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
      AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) mM) :
    st.Extends stM ∧
    ∃ (cPtrM cValH : BitVec 64),
      P.length < 2 ^ 58 ∧
      loadVal mM i64 pPtr = some cPtrM ∧
      loadVal mM i64 (cPtrM + (i - 1#64) * 8) = some cValH ∧
      BigInt.Denotes stM cValH (P.getD (i.toNat - 1) 0) ∧
      (ArbCtxPtrs ctx pool stM (scrPtr + 200#64) (scrCap - 200) ⋆
        AcbAt stM scrPtr vwM ⋆ AcbAt stM (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
        AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stM pPtr P allocP) dP ⋆
        AcbAt stM zPtr vz ⋆ R) mM := by
  have hExtLM := PoolState.Extends.trans hExtL hExtM
  have hmMb := sep_mono (P' := AcbAt stM zPtr vz) (fun _ h => q_acbAt_mono hExtM h)
    (by framecalc using hmM : (AcbAt stL zPtr vz ⋆ _) mM)
  have hmMc := q_poly_mono hExtM
    (by framecalc using hmMb : (WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ _) mM)
  have hmMctx := acbCtxPtrs_to_arbCtx (m := mM) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hmMc : (AcbCtxPtrs ctx pool stM (scrPtr + 200#64) (scrCap - 200) ⋆ _) mM)
  have hReadsM := fmpzPolyAtCap_reads (m := mM) (by
    have h1 := withDom_elim
      (by framecalc using hmMctx : (WithDom (FmpzPolyAtCap stM pPtr P allocP) dP ⋆ _) mM)
    framecalc using h1 : (FmpzPolyAtCap stM pPtr P allocP ⋆ _) mM)
  obtain ⟨cPtrM, hsM, _, _, hhsML, hPlenLe, hltM, hdenM, hldCM, _, _, hldEM⟩ := hReadsM
  have hP58 : P.length < 2 ^ 58 := by omega
  have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
  have hiSub : (i - 1#64).toNat = i.toNat - 1 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  have hi18 : (i - 1#64) * 8 = BitVec.ofNat 64 (8 * (i.toNat - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hiSub, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hciLoad :
      loadVal mM i64 (cPtrM + (i - 1#64) * 8) = some (hsM[i.toNat - 1]'(by omega)) := by
    rw [hi18]; exact hldEM (i.toNat - 1) (by omega)
  have hciDen : BigInt.Denotes stM (hsM[i.toNat - 1]'(by omega)) (P.getD (i.toNat - 1) 0) := by
    rw [list_getD_lt (by omega)]
    exact BigIntListDenotes.getElem hdenM (i.toNat - 1) (by omega) (by omega)
  exact ⟨hExtLM, cPtrM, hsM[i.toNat - 1]'(by omega), hP58, hldCM, hciLoad, hciDen,
    by framecalc using hmMctx⟩

theorem eval_step_reads_ci_fail {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stL stM : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz : AcbVal} {R : Mem 64 → Prop} {mM : Mem 64} {i : BitVec 64}
    (hs2 : scrCap - 200 < 2 ^ 58 ∧ 0 < (scrPtr + 200#64).toNat ∧
      (scrPtr + 200#64).toNat + (scrCap - 200) < 2 ^ 64)
    (hExtL : st.Extends stL) (hExtM : stL.Extends stM) (hiPos : 0 < i.toNat)
    (hiLe : i.toNat ≤ P.length - 1)
    (hmM : (AcbCtxPtrs ctx pool stM (scrPtr + 200#64) (scrCap - 200) ⋆
      AcbSlot scrPtr ⋆ AcbAt stM (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
      AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) mM) :
    st.Extends stM ∧
    ∃ (cPtrM cValH : BitVec 64),
      loadVal mM i64 pPtr = some cPtrM ∧
      loadVal mM i64 (cPtrM + (i - 1#64) * 8) = some cValH ∧
      (ArbCtxPtrs ctx pool stM (scrPtr + 200#64) (scrCap - 200) ⋆
        AcbSlot scrPtr ⋆ AcbAt stM (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
        AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stM pPtr P allocP) dP ⋆
        AcbAt stM zPtr vz ⋆ R) mM := by
  have hExtLM := PoolState.Extends.trans hExtL hExtM
  have hmMb := sep_mono (P' := AcbAt stM zPtr vz) (fun _ h => q_acbAt_mono hExtM h)
    (by framecalc using hmM : (AcbAt stL zPtr vz ⋆ _) mM)
  have hmMc := q_poly_mono hExtM
    (by framecalc using hmMb : (WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ _) mM)
  have hmMctx := acbCtxPtrs_to_arbCtx (m := mM) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hmMc : (AcbCtxPtrs ctx pool stM (scrPtr + 200#64) (scrCap - 200) ⋆ _) mM)
  have hReadsM := fmpzPolyAtCap_reads (m := mM) (by
    have h1 := withDom_elim
      (by framecalc using hmMctx : (WithDom (FmpzPolyAtCap stM pPtr P allocP) dP ⋆ _) mM)
    framecalc using h1 : (FmpzPolyAtCap stM pPtr P allocP ⋆ _) mM)
  obtain ⟨cPtrM, hsM, _, _, hhsML, hPlenLe, hltM, _, hldCM, _, _, hldEM⟩ := hReadsM
  have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
  have hiSub : (i - 1#64).toNat = i.toNat - 1 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  have hi18 : (i - 1#64) * 8 = BitVec.ofNat 64 (8 * (i.toNat - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hiSub, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hciLoad :
      loadVal mM i64 (cPtrM + (i - 1#64) * 8) = some (hsM[i.toNat - 1]'(by omega)) := by
    rw [hi18]; exact hldEM (i.toNat - 1) (by omega)
  exact ⟨hExtLM, cPtrM, hsM[i.toNat - 1]'(by omega), hldCM, hciLoad,
    by framecalc using hmMctx⟩

theorem eval_step_add_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stCi stA : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwM vw0 : AcbVal} {vrA : ArbVal} {R : Mem 64 → Prop} {mA : Mem 64}
    {isD : Bool} {iNat : Nat} {cVal : Int}
    (hwfA : stA.Wf) (hExtSCi : st.Extends stCi) (hExtA : stCi.Extends stA)
    (hiPos : 0 < iNat) (hiLt : iNat < P.length)
    (hcVal : cVal = if isD then P.getD (iNat - 1) 0 * ((iNat - 1 : Nat) : Int)
      else P.getD (iNat - 1) 0)
    (hInv1 : ∀ u : CComplex, vz.contains u → vw0.contains (hornerSuffix P isD iNat u))
    (hMul : ∀ x y : CComplex, vw0.contains x → vz.contains y → y = y →
      vwM.contains (CComplex.cMul x y))
    (hAdd : ∀ x y : CReal, vwM.1.contains x →
      ArbVal.contains y (.ball (RatBall.point (cVal : Rat))) →
      (.ball (RatBall.point (cVal : Rat)) : ArbVal) = .ball (RatBall.point (cVal : Rat)) →
      vrA.contains (x + y))
    (hmA : (ArbCtxPtrs ctx pool stA (scrPtr + 200#64) (scrCap - 200) ⋆
      ArbAt stA scrPtr vrA ⋆ ArbAt stA (scrPtr + 160#64) (.ball (RatBall.point (cVal : Rat))) ⋆
      ArbAt stCi (scrPtr + 40#64) vwM.2 ⋆ AcbAt stCi (scrPtr + 80#64) vz ⋆
      AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stCi pPtr P allocP) dP ⋆ AcbAt stCi zPtr vz ⋆ R) mA) :
    EvalStepInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isD R (iNat - 1)
      1#64 mA := by
  have hmAa := sep_mono (P' := ArbAt stA (scrPtr + 40#64) vwM.2) (fun _ h => q_arbAt_mono hExtA h)
    (by framecalc using hmA : (ArbAt stCi (scrPtr + 40#64) vwM.2 ⋆ _) mA)
  have hmAb := sep_mono (P' := AcbAt stA (scrPtr + 80#64) vz) (fun _ h => q_acbAt_mono hExtA h)
    (by framecalc using hmAa : (AcbAt stCi (scrPtr + 80#64) vz ⋆ _) mA)
  have hmAc := sep_mono (P' := AcbAt stA zPtr vz) (fun _ h => q_acbAt_mono hExtA h)
    (by framecalc using hmAb : (AcbAt stCi zPtr vz ⋆ _) mA)
  have hmAd := q_poly_mono hExtA
    (by framecalc using hmAc : (WithDom (FmpzPolyAtCap stCi pPtr P allocP) dP ⋆ _) mA)
  have hctDrop := q_arbAt_to_slot_sep
    (by framecalc using hmAd : (ArbAt stA (scrPtr + 160#64) _ ⋆ _) mA)
  have hw0p := q_acbAt_pack
    (by framecalc using hctDrop : (ArbAt stA scrPtr vrA ⋆ ArbAt stA (scrPtr + 40#64) vwM.2 ⋆ _) mA)
  refine ⟨stA, (vrA, vwM.2), hwfA, PoolState.Extends.trans hExtSCi hExtA, Or.inr rfl,
    fun _ => ⟨fun u hu => ?_, by framecalc using hw0p⟩, fun h => absurd h (by decide)⟩
  have hstep := hornerSuffix_step (P := P) (isDeriv := isD) (i := iNat - 1) (z := u) (by omega)
  rw [show iNat - 1 + 1 = iNat by omega] at hstep
  dsimp only at hstep
  have hcEq : (if isD = true then P.getD (iNat - 1) 0 * ((iNat - 1 : Nat) : Int)
      else P.getD (iNat - 1) 0) = cVal := by
    rw [hcVal]
  rw [hcEq] at hstep
  have hmulU := hMul _ _ (hInv1 u hu) hu rfl
  have haddRe := hAdd (CComplex.cMul (hornerSuffix P isD iNat u) u).1 (CReal.ofRat (cVal : Rat))
    hmulU.1 (ArbVal.contains_point (cVal : Rat)) rfl
  rw [hstep]
  refine ⟨haddRe, ?_⟩
  change vwM.2.contains ((CComplex.cMul (hornerSuffix P isD iNat u) u).2 + 0)
  rw [show (CComplex.cMul (hornerSuffix P isD iNat u) u).2 + 0 =
    (CComplex.cMul (hornerSuffix P isD iNat u) u).2 by grind]
  exact hmulU.2

theorem eval_step_fail_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stCi stA : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {vz vwM : AcbVal} {R : Mem 64 → Prop} {mA : Mem 64} {iNat : Nat} {isD : Bool} {cVal : Int}
    (hwfA : stA.Wf) (hExtSCi : st.Extends stCi) (hExtA : stCi.Extends stA)
    (hmA : (ArbCtxPtrs ctx pool stA (scrPtr + 200#64) (scrCap - 200) ⋆
      ArbSlot scrPtr ⋆ ArbAt stA (scrPtr + 160#64) (.ball (RatBall.point (cVal : Rat))) ⋆
      ArbAt stCi (scrPtr + 40#64) vwM.2 ⋆ AcbAt stCi (scrPtr + 80#64) vz ⋆
      AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stCi pPtr P allocP) dP ⋆ AcbAt stCi zPtr vz ⋆ R) mA) :
    EvalStepInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isD R (iNat - 1)
      0#64 mA := by
  have hmAb := sep_mono (P' := AcbAt stA (scrPtr + 80#64) vz) (fun _ h => q_acbAt_mono hExtA h)
    (by framecalc using hmA : (AcbAt stCi (scrPtr + 80#64) vz ⋆ _) mA)
  have hmAc := sep_mono (P' := AcbAt stA zPtr vz) (fun _ h => q_acbAt_mono hExtA h)
    (by framecalc using hmAb : (AcbAt stCi zPtr vz ⋆ _) mA)
  have hmAd := q_poly_mono hExtA
    (by framecalc using hmAc : (WithDom (FmpzPolyAtCap stCi pPtr P allocP) dP ⋆ _) mA)
  have hctDrop := q_arbAt_to_slot_sep
    (by framecalc using hmAd : (ArbAt stA (scrPtr + 160#64) _ ⋆ _) mA)
  have hw0imDrop := q_arbAt_to_slot_sep
    (by framecalc using hctDrop : (ArbAt stCi (scrPtr + 40#64) vwM.2 ⋆ _) mA)
  have hw0Slot := q_acbSlot_pack
    (by framecalc using hw0imDrop : (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ _) mA)
  exact ⟨stA, (.indet, .indet), hwfA, PoolState.Extends.trans hExtSCi hExtA, Or.inl rfl,
    fun h => absurd h (by decide), fun _ => by framecalc using hw0Slot⟩

theorem eval_step_zero_sound {P : FmpzPoly} {vz vw0 vwM : AcbVal} {isD : Bool} {iNat : Nat}
    (hiPos : 0 < iNat) (hiLt : iNat < P.length) (hc0 : P.getD (iNat - 1) 0 = 0)
    (hInv1 : ∀ u : CComplex, vz.contains u → vw0.contains (hornerSuffix P isD iNat u))
    (hMul : ∀ x y : CComplex, vw0.contains x → vz.contains y → y = y →
      vwM.contains (CComplex.cMul x y)) :
    ∀ u : CComplex, vz.contains u → vwM.contains (hornerSuffix P isD (iNat - 1) u) := by
  intro u hu
  have hstep := hornerSuffix_step (P := P) (isDeriv := isD) (i := iNat - 1) (z := u) (by omega)
  rw [show iNat - 1 + 1 = iNat by omega, hc0] at hstep
  dsimp only at hstep
  have hterm0 : (if isD = true then (0 : Int) * ((iNat - 1 : Nat) : Int) else 0) = 0 := by
    cases isD <;> simp
  rw [hterm0] at hstep
  have hmulU := hMul _ _ (hInv1 u hu) hu rfl
  have heq : hornerSuffix P isD (iNat - 1) u = CComplex.cMul (hornerSuffix P isD iNat u) u := by
    rw [hstep]; change _ * _ + (0 : CComplex) = _; grind
  rwa [heq]

theorem eval_ctop_mono_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stD stP : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz : AcbVal}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hExtD : st.Extends stD) (hExtP : stD.Extends stP)
    (hmP : (AcbCtxPtrs ctx pool stP (scrPtr + 200#64) (scrCap - 200) ⋆ AcbSlot scrPtr ⋆
      AcbAt st (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) mP) :
    st.Extends stP ∧
    (AcbCtxPtrs ctx pool stP (scrPtr + 200#64) (scrCap - 200) ⋆ AcbSlot scrPtr ⋆
      AcbAt stP (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap stP pPtr P allocP) dP ⋆ AcbAt stP zPtr vz ⋆ R) mP := by
  have hExtSP := PoolState.Extends.trans hExtD hExtP
  have hmPa := sep_mono (P' := AcbAt stP (scrPtr + 80#64) vz) (fun _ h => q_acbAt_mono hExtSP h)
    (by framecalc using hmP : (AcbAt st (scrPtr + 80#64) vz ⋆ _) mP)
  have hmPb := sep_mono (P' := AcbAt stP zPtr vz) (fun _ h => q_acbAt_mono hExtSP h)
    (by framecalc using hmPa : (AcbAt st zPtr vz ⋆ _) mP)
  have hmPc := q_poly_mono hExtSP
    (by framecalc using hmPb : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) mP)
  exact ⟨hExtSP, by framecalc using hmPc⟩

theorem eval_ci_mono_pack {ctx pool resPtr pPtr zPtr scrPtr : BitVec 64} {scrCap : Nat}
    {stM stI stP : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {vz vwM :
      AcbVal}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hs2 : scrCap - 200 < 2 ^ 58 ∧ 0 < (scrPtr + 200#64).toNat ∧
      (scrPtr + 200#64).toNat + (scrCap - 200) < 2 ^ 64)
    (hExtI : stM.Extends stI) (hExtP : stI.Extends stP)
    (hmP : (AcbCtxPtrs ctx pool stP (scrPtr + 200#64) (scrCap - 200) ⋆ AcbAt stM scrPtr vwM ⋆
      AcbAt stM (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap stM pPtr P allocP) dP ⋆ AcbAt stM zPtr vz ⋆ R) mP) :
    stM.Extends stP ∧
    (ArbCtxPtrs ctx pool stP (scrPtr + 200#64) (scrCap - 200) ⋆ AcbAt stP scrPtr vwM ⋆
      AcbAt stP (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap stP pPtr P allocP) dP ⋆ AcbAt stP zPtr vz ⋆ R) mP := by
  have hExtMP := PoolState.Extends.trans hExtI hExtP
  have hmPa := sep_mono (P' := AcbAt stP scrPtr vwM) (fun _ h => q_acbAt_mono hExtMP h)
    (by framecalc using hmP : (AcbAt stM scrPtr vwM ⋆ _) mP)
  have hmPb := sep_mono (P' := AcbAt stP (scrPtr + 80#64) vz) (fun _ h => q_acbAt_mono hExtMP h)
    (by framecalc using hmPa : (AcbAt stM (scrPtr + 80#64) vz ⋆ _) mP)
  have hmPc := sep_mono (P' := AcbAt stP zPtr vz) (fun _ h => q_acbAt_mono hExtMP h)
    (by framecalc using hmPb : (AcbAt stM zPtr vz ⋆ _) mP)
  have hmPd := q_poly_mono hExtMP
    (by framecalc using hmPc : (WithDom (FmpzPolyAtCap stM pPtr P allocP) dP ⋆ _) mP)
  have hmPctx := acbCtxPtrs_to_arbCtx (m := mP) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hmPd : (AcbCtxPtrs ctx pool stP (scrPtr + 200#64) (scrCap - 200) ⋆ _) mP)
  exact ⟨hExtMP, by framecalc using hmPctx⟩

@[expose] def KrawczykJoinInv (ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop)
    (bPtR bPtI : RatBall) (R : Mem 64 → Prop) (certJ : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (used : Nat) (vBoxJ : AcbVal),
    (certJ = 0#64 ∨ certJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
    (certJ = 1#64 →
      (∃ z0 : CComplex, vBoxJ.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
        ∀ u : CComplex, vBoxJ.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ AcbAt stJ boxPtr vBoxJ ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆
       AcbAt stJ ptPtr (.ball bPtR, .ball bPtI) ⋆ R) mJ) ∧
    (certJ = 0#64 →
      (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆
       AcbAt stJ ptPtr (.ball bPtR, .ball bPtI) ⋆ R) mJ)

theorem krawczyk_al_consts :
    ((((if (10 * 80 : BitVec 64).toNat = 0 then 8 else (10 * 80 : BitVec 64).toNat) + 7) / 8) * 8 =
      800) ∧
    ((((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) + 7) / 8) * 8 =
      48) :=
  ⟨by decide, by decide⟩

theorem krawczyk_join_body {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vPt : AcbVal} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hvPt : vPt = (.ball bPtR, .ball bPtI))
    (hQ : ∀ (cert : BitVec 64) (st' : PoolState) (vbox : AcbVal) (m' : Mem 64),
      cert = 0#64 ∨ cert = 1#64 → st'.Wf → st.Extends st' →
      (cert = 1#64 →
        (∃ z0 : CComplex, vbox.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
          ∀ z : CComplex, vbox.contains z → evalZPolyC P z = (0, 0) → z = z0) →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbAt st' boxPtr vbox ⋆
          WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' ptPtr vPt ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (cert = 0#64 →
        (ArbCtxPtrs ctx pool st' scrPtr scrCap ⋆ AcbSlot boxPtr ⋆
          WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' ptPtr vPt ⋆ R) m' →
        Q (0#64, ()) m'))
    {certJ : BitVec 64} {mJ : Mem 64}
    (hInv : KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R
      certJ mJ) :
    storeOk mJ i64 (ctx + 8#64) ∧
    storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (certJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  rcases hInv with ⟨stJ, used, vBoxJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
    exact ⟨hok1, hok2, (hQ 0#64 stJ (.indet, .indet) _ (Or.inl rfl) hwfJ hExtJ).2 rfl
      (by rw [hvPt]; framecalc using hmR)⟩
  · obtain ⟨hUniq, hm1⟩ := h1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
      hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
    exact ⟨hok1, hok2, (hQ 1#64 stJ vBoxJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl hUniq
      (by rw [hvPt]; framecalc using hmR)⟩

theorem krawczyk_oom0_pack {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} (mw : BitVec 64)
    {scrCap : Nat} {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {R R' : Mem 64 → Prop} {m2 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwf : st.Wf)
    (h48Al :
      (((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) + 7) / 8) * 8 =
      48)
    (hmwRes :
      (mw = 0#64 ∧ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R') m2) ∨
      (mw = scrPtr ∧ mw ≠ 0#64 ∧
        (((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) + 7) / 8) * 8 ≤
          scrCap ∧
        (cell64 ctx pool ⋆
          cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64
            ((((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) +
              7) / 8) *
              8)) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap -
            ((((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) +
              7) / 8) *
              8))) ⋆
          region scrPtr
            ((((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) +
              7) / 8) *
              8) ⋆
          region (scrPtr + BitVec.ofNat 64
            ((((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) +
              7) / 8) *
              8))
            (scrCap -
              ((((if (3 * 16 : BitVec 64).toNat = 0 then 8 else (3 * 16 : BitVec 64).toNat) + 7) /
                8) * 8)) ⋆
          R') m2))
    (hR' : ∀ m, R' m → (BiPool.At pool st ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆
        R) m) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m2 :=
      by
  rcases hmwRes with ⟨_, hm2⟩ | ⟨_, _, h48Le, hm2⟩
  · have hm2' := sep_mono (P' := BiPool.At pool st ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R)
      hR' ((congrFun (sep_comm _ R') m2).mp hm2)
    refine ⟨st, 0, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st,
      Nat.zero_le _, fun h => absurd h (by decide), fun _ => by
        have ha := acbCtxPtrs_to_arbCtx (m := m2) hcap58 hscrPos hscrFit
          (by unfold AcbCtxPtrs; framecalc using hm2' :
            (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m2)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
        framecalc using ha⟩
  · rw [h48Al] at h48Le hm2
    have hb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h48Le
    have hm2' := sep_mono (P' := BiPool.At pool st ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R)
      hR' ((congrFun (sep_comm _ R') m2).mp hm2)
    refine ⟨st, 48, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st, h48Le,
      fun h => absurd h (by decide), fun _ => by
        have ha := acbCtxPtrs_to_arbCtx (m := m2) hb.1 hb.2.1 hb.2.2
          (by unfold AcbCtxPtrs; framecalc using hm2' :
            (AcbCtxPtrs ctx pool st (scrPtr + 48#64) (scrCap - 48) ⋆ _) m2)
        framecalc using ha⟩

theorem krawczyk_arf_get_mag_wp {rs : List Ty} {Γ : Env}
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    {pool dst src : BitVec 64} {st : PoolState} {vSrc : ArfVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hwf : st.Wf) (hm : (BiPool.At pool st ⋆ ArfAt st src vSrc ⋆ MagSlot dst ⋆ R) m)
    (hCont : ∀ vr m', (BiPool.At pool st ⋆ ArfAt st src vSrc ⋆ MagAt dst vr ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
      (Arg.var pool, Arg.var dst, Arg.var src, ()) (fun _ => k)) m := by
  refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vSrc, _, hwf, arfReads_of_arfAt (by framecalc using hm : (ArfAt st src vSrc ⋆ _) m),
    by framecalc using hm, fun vr m' _ _ hm' => hCont vr m' (by framecalc using hm')⟩

theorem krawczyk_mag_add_wp {rs : List Ty} {Γ : Env}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    {dst src : BitVec 64} {vd vs : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt dst vd ⋆ MagAt src vs ⋆ R) m)
    (hCont : ∀ res m', magLe (magAddOpt vd vs) res → (MagAt dst res ⋆ MagAt src vs ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var dst, Arg.var dst, Arg.var src, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt dst vd ⋆ _) m)
  obtain ⟨bm, be, hwb, hvb, hb0, hb1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt src vs ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, bm, be, _, ha0, ha1, hb0, hb1, hwa, hwb,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt dst vd ⋆ _) m),
    fun res m' h1 hm' => hCont res m' (by rw [← hva, ← hvb]; exact h1) (by framecalc using hm')⟩

theorem krawczyk_mag_add_nn_wp {rs : List Ty} {Γ : Env}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    {dst src : BitVec 64} {vd vs : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt dst vd ⋆ MagAt src vs ⋆ R) m)
    (hCont : ∀ res m',
      (∀ v1 v2 r, vd = some v1 → vs = some v2 → res = some r → 0 ≤ v1 ∧ 0 ≤ v2 ∧ v1 + v2 ≤ r) →
      (MagAt dst res ⋆ MagAt src vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var dst, Arg.var dst, Arg.var src, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt dst vd ⋆ _) m)
  obtain ⟨bm, be, hwb, hvb, hb0, hb1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt src vs ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, bm, be, _, ha0, ha1, hb0, hb1, hwa, hwb,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt dst vd ⋆ _) m),
    fun res m' h1 hm' => ?_⟩
  refine hCont res m' (fun v1 v2 r h1e h2e hr => ?_) (by framecalc using hm')
  rw [h1e] at hva; rw [h2e] at hvb; rw [hr, hva, hvb] at h1
  obtain ⟨av, bv, hae, hbe, hle⟩ := magAddOpt_some_le h1
  exact ⟨by have := krawczyk_mag_val_nonneg (hva.trans hae); grind,
         by have := krawczyk_mag_val_nonneg (hvb.trans hbe); grind, by grind⟩

theorem krawczyk_mag_mul2_wp {rs : List Ty} {Γ : Env}
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    {dst : BitVec 64} {vd : Option Rat} {e : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagAt dst vd ⋆ R) m)
    (hCont : ∀ res m', (MagAt dst res ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul_2exp_si"
      (Arg.var dst, Arg.var dst, Arg.imm e, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, _, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt dst vd ⋆ _) m)
  refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, _, ha0, ha1, hwa,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt dst vd ⋆ _) m),
    fun res m' _ hm' => hCont res m' (by framecalc using hm')⟩

theorem krawczyk_mag_set_wp {rs : List Ty} {Γ : Env}
    (hMagSet : Γ.Has "mag_set" magSetSpec)
    {dst src : BitVec 64} {vs : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hm : (MagSlot dst ⋆ MagAt src vs ⋆ R) m)
    (hCont : ∀ m', (MagAt dst vs ⋆ MagAt src vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_set"
      (Arg.var dst, Arg.var src, ()) (fun _ => k)) m := by
  obtain ⟨rm, re, hwr, hvr, hl0, hl1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt src vs ⋆ _) m)
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨rm, re, _, hl0, hl1, hwr, by framecalc using hm, fun m' hm' => by
    rw [hvr] at hm'; exact hCont m' (by framecalc using hm')⟩

theorem krawczyk_mag_add_pos_wp {rs : List Ty} {Γ : Env}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    {dst src : BitVec 64} {vd vs : Option Rat} {prec : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hvEps : magLe (dyadicVal 1 (-prec).toInt) vs)
    (hm : (MagAt dst vd ⋆ MagAt src vs ⋆ R) m)
    (hCont : ∀ res m', (∀ r, res = some r → 0 < r) →
      (MagAt dst res ⋆ MagAt src vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var dst, Arg.var dst, Arg.var src, ()) (fun _ => k)) m := by
  obtain ⟨am, ae, hwa, hva, ha0, ha1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt dst vd ⋆ _) m)
  obtain ⟨bm, be, hwb, hvb, hb0, hb1⟩ :=
    magAt_load_pair (by framecalc using hm : (MagAt src vs ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨am, ae, bm, be, _, ha0, ha1, hb0, hb1, hwa, hwb,
    magAt_to_slot_sepQ (by framecalc using hm : (MagAt dst vd ⋆ _) m),
    fun res m' h1 hm' => ?_⟩
  refine hCont res m' (fun r hr => ?_) (by framecalc using hm')
  rw [hr, hva, hvb] at h1
  obtain ⟨v5v, epv, hv5e, hepe, hle⟩ := magAddOpt_some_le h1
  have hv5nn : 0 ≤ v5v := krawczyk_mag_val_nonneg (hva.trans hv5e)
  rw [hepe] at hvEps
  have hepPos : 0 < epv := by
    have hd1 := dyadicVal_1_pos (-prec).toInt
    have hle1 : dyadicVal 1 (-prec).toInt ≤ epv := by simpa [magLe] using hvEps
    grind
  grind

theorem krawczyk_stage2_unpack {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw1 vw2 vw3 : AcbVal} {mIm : Rat} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hExt3 : st2.Extends st3)
    (hm6 : (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆
      AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 80#64) vw1 ⋆
      AcbAt st2 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m6) :
    ∃ m3r r3r m3i r3i,
      (match vw3.1 with
      | .ball b => m3r = .finite b.mid ∧ r3r = some b.rad
      | .indet => (∀ q, m3r ≠ .finite q) ∨ r3r = none) ∧
      (match vw3.2 with
      | .ball b => m3i = .finite b.mid ∧ r3i = some b.rad
      | .indet => (∀ q, m3i ≠ .finite q) ∨ r3i = none) ∧
      (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
       ArfAt st3 (scrPtr + 240#64) m3r ⋆ MagAt (scrPtr + 240#64 + 24#64) r3r ⋆
       ArfAt st3 (scrPtr + 240#64 + 40#64) m3i ⋆ MagAt (scrPtr + 240#64 + 40#64 + 24#64) r3i ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
       AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 320 ⋆
       MagSlot (scrPtr + 800#64) ⋆ MagSlot (scrPtr + 816#64) ⋆ MagSlot (scrPtr + 832#64) ⋆
       AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
       AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m6 := by
  have hs1d :=
    q_acbAt_to_slot_sep (by framecalc using hm6 : (AcbAt st3 (scrPtr + 80#64) vw1 ⋆ _) m6)
  have hm6w0 :=
    sep_mono (P' := AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)))
    (fun _ h => q_acbAt_mono hExt3 h) (by framecalc using hs1d : (AcbAt st2 scrPtr _ ⋆ _) m6)
  have hm6s2 := krawczyk_split_s2 (p := scrPtr) (m := m6)
    (by framecalc using hm6w0 : (region (scrPtr + 320#64) 528 ⋆ _) m6)
  have hw3u := q_acbAt_unpack (by framecalc using hm6s2 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m6)
  obtain ⟨m3r, r3r, h3r, hw3ru⟩ :=
    q_arbAt_unpack (by framecalc using hw3u : (ArbAt st3 (scrPtr + 240#64) vw3.1 ⋆ _) m6)
  obtain ⟨m3i, r3i, h3i, hw3iu⟩ :=
    q_arbAt_unpack (by framecalc using hw3ru : (ArbAt st3 (scrPtr + 240#64 + 40#64) vw3.2 ⋆ _) m6)
  exact ⟨m3r, r3r, m3i, r3i, h3r, h3i, by framecalc using hw3iu⟩

theorem krawczyk_stage2_repack {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 : AcbVal} {m3r m3i : ArfVal} {r3r r3i rOpt v3 vEps : Option Rat}
    {mIm : Rat} {R : Mem 64 → Prop} {m14 : Mem 64}
    (h3r : match vw3.1 with
      | .ball b => m3r = .finite b.mid ∧ r3r = some b.rad
      | .indet => (∀ q, m3r ≠ .finite q) ∨ r3r = none)
    (h3i : match vw3.2 with
      | .ball b => m3i = .finite b.mid ∧ r3i = some b.rad
      | .indet => (∀ q, m3i ≠ .finite q) ∨ r3i = none)
    (hm14 : (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      ArfAt st3 (scrPtr + 240#64) m3r ⋆ MagAt (scrPtr + 240#64 + 24#64) r3r ⋆
      ArfAt st3 (scrPtr + 240#64 + 40#64) m3i ⋆ MagAt (scrPtr + 240#64 + 40#64 + 24#64) r3i ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆ region (scrPtr + 480#64) 320 ⋆
      MagAt (scrPtr + 800#64) rOpt ⋆ MagAt (scrPtr + 816#64) v3 ⋆ MagAt (scrPtr + 832#64) vEps ⋆
      AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m14) :
    (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      ArfAt st3 scrPtr (.finite bPtR.mid) ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆
      ArfAt st3 (scrPtr + 40#64) (.finite mIm) ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆ AcbAt st3 (scrPtr + 240#64) vw3 ⋆
      ArfSlot (scrPtr + 320#64) ⋆ MagSlot (scrPtr + 320#64 + 24#64) ⋆
        ArbSlot (scrPtr + 320#64 + 40#64) ⋆
      ArfSlot (scrPtr + 400#64) ⋆ MagSlot (scrPtr + 400#64 + 24#64) ⋆
        ArbSlot (scrPtr + 400#64 + 40#64) ⋆
      region (scrPtr + 480#64) 320 ⋆
      MagAt (scrPtr + 800#64) rOpt ⋆ MagAt (scrPtr + 816#64) v3 ⋆ MagAt (scrPtr + 832#64) vEps ⋆
      AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m14 := by
  have hw3p1 := q_arbAt_pack (v := vw3.1) h3r
    (by framecalc using hm14 :
      (ArfAt st3 (scrPtr + 240#64) m3r ⋆ MagAt (scrPtr + 240#64 + 24#64) r3r ⋆ _) m14)
  have hw3p2 := q_arbAt_pack (v := vw3.2) h3i
    (by framecalc using hw3p1 :
      (ArfAt st3 (scrPtr + 240#64 + 40#64) m3i ⋆ MagAt (scrPtr + 240#64 + 40#64 + 24#64) r3i ⋆
        _) m14)
  have hw3P := q_acbAt_pack
    (by framecalc using hw3p2 :
      (ArbAt st3 (scrPtr + 240#64) vw3.1 ⋆ ArbAt st3 (scrPtr + 240#64 + 40#64) vw3.2 ⋆ _) m14)
  have hw0u := q_acbAt_unpack (by framecalc using hw3P : (AcbAt st3 scrPtr _ ⋆ _) m14)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hw0ru⟩ :=
    q_arbAt_unpack (by framecalc using hw0u :
      (ArbAt st3 scrPtr (.ball (RatBall.point bPtR.mid)) ⋆ _) m14)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hw0iu⟩ :=
    q_arbAt_unpack (by framecalc using hw0ru :
      (ArbAt st3 (scrPtr + 40#64) (.ball (RatBall.point mIm)) ⋆ _) m14)
  dsimp only [RatBall.point] at hw0iu
  have hw4u := q_acbSlot_unpack (by framecalc using hw0iu : (AcbSlot (scrPtr + 320#64) ⋆ _) m14)
  have hw4ru := q_arbSlot_unpack (by framecalc using hw4u : (ArbSlot (scrPtr + 320#64) ⋆ _) m14)
  have hw5u := q_acbSlot_unpack (by framecalc using hw4ru : (AcbSlot (scrPtr + 400#64) ⋆ _) m14)
  have hw5ru := q_arbSlot_unpack (by framecalc using hw5u : (ArbSlot (scrPtr + 400#64) ⋆ _) m14)
  framecalc using hw5ru

theorem krawczyk_stage2_finish {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 : AcbVal} {v4r v4i v5r v5i : ArbVal} {rOpt v3 vEps : Option Rat}
    {mIm : Rat} {R : Mem 64 → Prop} {m22 : Mem 64}
    (_hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt3 : st2.Extends st3) (hExt13 : st.Extends st3)
    (hm22 : (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      ArfAt st3 scrPtr (.finite bPtR.mid) ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆
      ArfAt st3 (scrPtr + 40#64) (.finite mIm) ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆ AcbAt st3 (scrPtr + 240#64) vw3 ⋆
      ArbAt st3 (scrPtr + 320#64) v4r ⋆ ArbAt st3 (scrPtr + 320#64 + 40#64) v4i ⋆
      ArbAt st3 (scrPtr + 400#64) v5r ⋆ ArbAt st3 (scrPtr + 400#64 + 40#64) v5i ⋆
      region (scrPtr + 480#64) 320 ⋆
      MagAt (scrPtr + 800#64) rOpt ⋆ MagAt (scrPtr + 816#64) v3 ⋆ MagAt (scrPtr + 832#64) vEps ⋆
      AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m22) :
    (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆ AcbAt st3 (scrPtr + 240#64) vw3 ⋆
      AcbAt st3 (scrPtr + 320#64) (v4r, v4i) ⋆ AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆
      region (scrPtr + 480#64) 320 ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m22 := by
  have hw0rp := q_arbAt_pack (v := .ball (RatBall.point bPtR.mid)) ⟨rfl, rfl⟩
    (by framecalc using hm22 :
      (ArfAt st3 scrPtr (.finite bPtR.mid) ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆ _) m22)
  have hw0ip := q_arbAt_pack (v := .ball (RatBall.point mIm)) ⟨rfl, rfl⟩
    (by framecalc using hw0rp :
      (ArfAt st3 (scrPtr + 40#64) (.finite mIm) ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆ _) m22)
  have hw0P :=
    q_acbAt_pack (by framecalc using hw0ip :
      (ArbAt st3 scrPtr _ ⋆ ArbAt st3 (scrPtr + 40#64) _ ⋆ _) m22)
  have hw4P :=
    q_acbAt_pack (by framecalc using hw0P :
      (ArbAt st3 (scrPtr + 320#64) v4r ⋆ ArbAt st3 (scrPtr + 320#64 + 40#64) v4i ⋆ _) m22)
  have hw5P :=
    q_acbAt_pack (by framecalc using hw4P :
      (ArbAt st3 (scrPtr + 400#64) v5r ⋆ ArbAt st3 (scrPtr + 400#64 + 40#64) v5i ⋆ _) m22)
  have hmw0 := magAt_to_slot_sepQ (by framecalc using hw5P : (MagAt (scrPtr + 800#64) rOpt ⋆ _) m22)
  have hmw1 := magAt_to_slot_sepQ (by framecalc using hmw0 : (MagAt (scrPtr + 816#64) v3 ⋆ _) m22)
  have hmw2 := magAt_to_slot_sepQ (by framecalc using hmw1 : (MagAt (scrPtr + 832#64) vEps ⋆ _) m22)
  have hmwR := krawczyk_merge_mw (p := scrPtr) (m := m22) (by framecalc using hmw2)
  have hp3 :=
    q_poly_mono hExt3 (by framecalc using hmwR :
      (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m22)
  have hpt3 :=
    sep_mono (P' := AcbAt st3 ptPtr (.ball bPtR, .ball bPtI)) (fun _ h => q_acbAt_mono hExt13 h)
    (by framecalc using hp3 : (AcbAt st ptPtr _ ⋆ _) m22)
  framecalc using hpt3

theorem krawczyk_s3_prep {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st3 st4 st5 st7 st8 st9 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw0 vw2 vw3 v4 v5 vw6 vw7c vw8 vw9 : AcbVal}
    {R : Mem 64 → Prop} {m26 : Mem 64}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt59 : st4.Extends st9) (hExt49 : st3.Extends st9)
    (hm26 : (AcbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st8 scrPtr vw0 ⋆ AcbSlot (scrPtr + 80#64) ⋆
      AcbAt st5 (scrPtr + 160#64) vw2 ⋆ AcbAt st8 (scrPtr + 240#64) vw3 ⋆
      AcbAt st4 (scrPtr + 320#64) v4 ⋆ AcbAt st7 (scrPtr + 400#64) v5 ⋆
      AcbAt st5 (scrPtr + 480#64) vw6 ⋆ AcbAt st9 (scrPtr + 560#64) vw7c ⋆
      AcbAt st9 (scrPtr + 640#64) vw8 ⋆ AcbAt st9 (scrPtr + 720#64) vw9 ⋆
      region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m26) :
    (ArbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
        AcbSlot (scrPtr + 240#64) ⋆
      AcbAt st9 (scrPtr + 320#64) v4 ⋆ AcbSlot (scrPtr + 400#64) ⋆ AcbSlot (scrPtr + 480#64) ⋆
      AcbSlot (scrPtr + 560#64) ⋆ AcbSlot (scrPtr + 640#64) ⋆ AcbAt st9 (scrPtr + 720#64) vw9 ⋆
      region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆
      AcbAt st9 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m26 := by
  have hm26ctx := acbCtxPtrs_to_arbCtx (m := m26) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hm26 : (AcbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m26)
  have hm26c := q_acbAt_to_slot_sep (by framecalc using hm26ctx : (AcbAt st8 scrPtr _ ⋆ _) m26)
  have hm26c :=
    q_acbAt_to_slot_sep (by framecalc using hm26c : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m26)
  have hm26c :=
    q_acbAt_to_slot_sep (by framecalc using hm26c : (AcbAt st8 (scrPtr + 240#64) vw3 ⋆ _) m26)
  have hm26c :=
    q_acbAt_to_slot_sep (by framecalc using hm26c : (AcbAt st7 (scrPtr + 400#64) v5 ⋆ _) m26)
  have hm26c :=
    q_acbAt_to_slot_sep (by framecalc using hm26c : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m26)
  have hm26c :=
    q_acbAt_to_slot_sep (by framecalc using hm26c : (AcbAt st9 (scrPtr + 560#64) vw7c ⋆ _) m26)
  have hm26c :=
    q_acbAt_to_slot_sep (by framecalc using hm26c : (AcbAt st9 (scrPtr + 640#64) vw8 ⋆ _) m26)
  have hm26w4 := sep_mono (P' := AcbAt st9 (scrPtr + 320#64) v4) (fun _ h => q_acbAt_mono hExt59 h)
    (by framecalc using hm26c : (AcbAt st4 (scrPtr + 320#64) v4 ⋆ _) m26)
  have hm26pt :=
    sep_mono (P' := AcbAt st9 ptPtr (.ball bPtR, .ball bPtI)) (fun _ h => q_acbAt_mono hExt49 h)
    (by framecalc using hm26w4 : (AcbAt st3 ptPtr _ ⋆ _) m26)
  have hm26p := q_poly_mono hExt59
    (by framecalc using hm26pt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m26)
  framecalc using hm26p

theorem krawczyk_s3_fail_collapse {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stF : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (h848Le : 848 ≤ scrCap)
    (hmF : (ArbCtxPtrs ctx pool stF (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
        AcbSlot (scrPtr + 240#64) ⋆
      AcbSlot (scrPtr + 320#64) ⋆ AcbSlot (scrPtr + 400#64) ⋆ AcbSlot (scrPtr + 480#64) ⋆
      AcbSlot (scrPtr + 560#64) ⋆ AcbSlot (scrPtr + 640#64) ⋆ AcbSlot (scrPtr + 720#64) ⋆
      region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap stF pPtr P allocP) dP ⋆
      AcbAt stF ptPtr (.ball bPtR, .ball bPtI) ⋆ R) mF) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 mF :=
  ⟨stF, 848, (.indet, .indet), Or.inl rfl, hwfF, hExtF, h848Le,
    fun h => absurd h (by decide), fun _ => by
      have hreg := krawczyk_collapse_s3 (p := scrPtr) (m := mF) (by framecalc using hmF)
      framecalc using hreg⟩

theorem krawczyk_s1_fail_collapse {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st stF : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {R : Mem 64 → Prop} {mF : Mem 64}
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (h848Le : 848 ≤ scrCap)
    (hmF : (ArbCtxPtrs ctx pool stF (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
        AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap stF pPtr P allocP) dP ⋆
      AcbAt stF ptPtr (.ball bPtR, .ball bPtI) ⋆ R) mF) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 mF :=
  ⟨stF, 848, (.indet, .indet), Or.inl rfl, hwfF, hExtF, h848Le,
    fun h => absurd h (by decide), fun _ => by
      have hreg := krawczyk_collapse_s1 (p := scrPtr) (m := mF) (by framecalc using hmF)
      framecalc using hreg⟩

theorem krawczyk_s3_deriv_wp {rs : List Ty} {Γ : Env}
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    {ctx pool boxPtr pPtr ptPtr scrPtr w6 w4 : BitVec 64} {scrCap : Nat}
    {st st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {wpArg : Arg Val i64} {R : Mem 64 → Prop} {m23 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hExt13 : st.Extends st3) (hwf3 : st3.Wf) (h848Le : 848 ≤ scrCap)
    (hw6 : w6 = scrPtr + 480#64) (hw4 : w4 = scrPtr + 320#64)
    (hm23 : (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st3 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbSlot (scrPtr + 480#64) ⋆
      AcbSlot (scrPtr + 560#64) ⋆
      AcbAt st3 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m23)
    (hOk : ∀ st4 vw6 m24, st4.Wf → st3.Extends st4 →
      (∀ u : CComplex, AcbVal.contains u (v4r, v4i) →
        vw6.contains (evalZPolyComplex (zPolyDeriv P) u)) →
      (ArbCtxPtrs ctx pool st4 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
       AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
       AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st4 (scrPtr + 480#64) vw6 ⋆
       AcbSlot (scrPtr + 560#64) ⋆
       AcbAt st3 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
       AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
       AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m24 →
      wp Γ Q X (k (1#64, ())) m24)
    (hFail : ∀ m24,
      KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m24 →
      wp Γ Q X (k (0#64, ())) m24) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb" (Arg.var ctx, Arg.var w6, Arg.var pPtr, Arg.var w4, wpArg, ()) k)
      m23 := by
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 848#64, scrCap - 848, st3, P, allocP, dP, (v4r, v4i), _, hwf3,
    by rw [hw6, hw4]; framecalc using hm23,
    fun rc st4 vw6 m24 _ hwf4 hExt4 => ⟨fun h1 hD6 hm24 => ?_, fun h0 hm24 => ?_⟩⟩
  · subst h1; rw [hw6, hw4] at hm24
    exact hOk st4 vw6 m24 hwf4 hExt4
      (fun u hu => by have h := hD6 u hu; rwa [evalZPolyC_eq_evalZPolyComplex] at h)
      (by framecalc using hm24)
  · subst h0; rw [hw6, hw4] at hm24
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm24 : (AcbAt st3 scrPtr _ ⋆ _) m24)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m24)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m24)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m24)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m24)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st3 (scrPtr + 640#64) _ ⋆ _) m24)
    have hpt := sep_mono (P' := AcbAt st4 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono hExt4 h) (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m24)
    exact hFail m24 (krawczyk_s3_fail_collapse hwf4 (PoolState.Extends.trans hExt13 hExt4) h848Le
      (by framecalc using hpt))

theorem krawczyk_s3_div_wp {rs : List Ty} {Γ : Env}
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    {ctx pool boxPtr pPtr ptPtr scrPtr w7 w6 w2 : BitVec 64} {scrCap : Nat}
    {st st3 st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 vw6 : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {wpArg : Arg Val i64} {R : Mem 64 → Prop} {m24 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt14 : st.Extends st4) (hExt4 : st3.Extends st4) (hwf4 : st4.Wf) (h848Le : 848 ≤ scrCap)
    (hw7 : w7 = scrPtr + 560#64) (hw6 : w6 = scrPtr + 480#64) (hw2 : w2 = scrPtr + 160#64)
    (hm24 : (AcbCtxPtrs ctx pool st4 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st4 (scrPtr + 480#64) vw6 ⋆
      AcbSlot (scrPtr + 560#64) ⋆
      AcbAt st3 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m24)
    (hOk : ∀ st5 vw7a m25, st5.Wf → st4.Extends st5 →
      (∀ u v : CComplex, vw6.contains u → vw2.contains v → v ≠ (0, 0) →
        vw7a.contains (cComplexDiv u v)) →
      (AcbCtxPtrs ctx pool st5 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
       AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
       AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
       AcbAt st5 (scrPtr + 560#64) vw7a ⋆
       AcbAt st3 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
       AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
       AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m25 →
      wp Γ Q X (k (1#64, ())) m25)
    (hFail : ∀ m25,
      KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m25 →
      wp Γ Q X (k (0#64, ())) m25) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "acb_div" (Arg.var ctx, Arg.var w7, Arg.var w6, Arg.var w2, wpArg, ()) k) m24 := by
  have hm24w2 := sep_mono (P' := AcbAt st4 (scrPtr + 160#64) vw2)
    (fun _ h => q_acbAt_mono hExt4 h)
    (by framecalc using hm24 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m24)
  refine wp_call_spec (hAcbDiv.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 848#64, scrCap - 848, st4, vw6, vw2, _, hwf4, hs2.1, hs2.2.1, hs2.2.2,
    by rw [hw7, hw6, hw2]; framecalc using hm24w2,
    fun rc st5 vw7a m25 _ hwf5 hExt5 => ⟨fun h1 hDiv7 hm25 => ?_, fun h0 hm25 => ?_⟩⟩
  · subst h1; rw [hw7, hw6, hw2] at hm25
    exact hOk st5 vw7a m25 hwf5 hExt5 (fun u v hu hv hvn => hDiv7 u v hu hv hvn)
      (by framecalc using hm25)
  · subst h0; rw [hw7, hw6, hw2] at hm25
    have hExt45 := PoolState.Extends.trans hExt4 hExt5
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm25 : (AcbAt st3 scrPtr _ ⋆ _) m25)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m25)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m25)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m25)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m25)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m25)
    have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 640#64) _ ⋆ _) m25)
    have hpt := sep_mono (P' := AcbAt st5 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono hExt45 h) (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m25)
    have hp := q_poly_mono hExt5
      (by framecalc using hpt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m25)
    have hctx := acbCtxPtrs_to_arbCtx (m := m25) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hp : (AcbCtxPtrs ctx pool st5 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m25)
    exact hFail m25 (krawczyk_s3_fail_collapse hwf5 (PoolState.Extends.trans hExt14 hExt5) h848Le
      (by framecalc using hctx))

theorem krawczyk_s3_sub1_wp {rs : List Ty} {Γ : Env}
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    {ctx pool boxPtr pPtr ptPtr scrPtr w7 w8 : BitVec 64} {scrCap : Nat}
    {st st3 st4 st5 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 vw6 vw7a : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {wpArg : Arg Val i64} {R : Mem 64 → Prop} {m25 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt14 : st.Extends st4) (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5)
    (hwf5 : st5.Wf) (h848Le : 848 ≤ scrCap) (hw7 : w7 = scrPtr + 560#64)
    (hw8 : w8 = scrPtr + 640#64)
    (hm25 : (AcbCtxPtrs ctx pool st5 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
      AcbAt st5 (scrPtr + 560#64) vw7a ⋆
      AcbAt st3 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m25)
    (hOk : ∀ st6 vw7b m26, st6.Wf → st5.Extends st6 →
      (∀ x y : CComplex, (1, 0) = x → vw7a.contains y →
        vw7b.contains (CComplex.cSub x y)) →
      (AcbCtxPtrs ctx pool st6 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
       AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
       AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
       AcbAt st6 (scrPtr + 560#64) vw7b ⋆
       AcbAt st6 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
       AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
       AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m26 →
      wp Γ Q X (k (1#64, ())) m26)
    (hFail : ∀ m26,
      KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m26 →
      wp Γ Q X (k (0#64, ())) m26) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "acb_sub" (Arg.var ctx, Arg.var w7, Arg.var w8, Arg.var w7, wpArg, ()) k) m25 := by
  have hExt45 := PoolState.Extends.trans hExt4 hExt5
  have hm25w8 := sep_mono
    (P' := AcbAt st5 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)))
    (fun _ h => q_acbAt_mono hExt45 h)
    (by framecalc using hm25 : (AcbAt st3 (scrPtr + 640#64) _ ⋆ _) m25)
  refine wp_call_spec (((hAcbSub.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
    Spec.le_or_left) ?_
  dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 848#64, scrCap - 848, st5,
    (.ball (RatBall.point 1), .ball (RatBall.point 0)), vw7a, _, rfl, hwf5,
    hs2.1, hs2.2.1, hs2.2.2, by rw [hw7, hw8]; framecalc using hm25w8,
    fun rc st6 vw7b m26 _ hwf6 hExt6 => ⟨fun h1 hSub7 hm26 => ?_, fun h0 hm26 => ?_⟩⟩
  · subst h1; rw [hw7, hw8] at hm26
    refine hOk st6 vw7b m26 hwf6 hExt6 ?_ (by framecalc using hm26)
    rintro x y rfl hy
    exact hSub7 (1, 0) y ⟨ArbVal.contains_point 1, ArbVal.contains_point 0⟩ hy trivial
  · subst h0; rw [hw7, hw8] at hm26
    have hExt46 := PoolState.Extends.trans hExt45 hExt6
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm26 : (AcbAt st3 scrPtr _ ⋆ _) m26)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m26)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m26)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m26)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m26)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m26)
    have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st6 (scrPtr + 640#64) _ ⋆ _) m26)
    have hpt := sep_mono (P' := AcbAt st6 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono hExt46 h) (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m26)
    have hp := q_poly_mono (PoolState.Extends.trans hExt5 hExt6)
      (by framecalc using hpt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m26)
    have hctx := acbCtxPtrs_to_arbCtx (m := m26) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hp : (AcbCtxPtrs ctx pool st6 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m26)
    exact hFail m26 (krawczyk_s3_fail_collapse hwf6 (PoolState.Extends.trans hExt14
      (PoolState.Extends.trans hExt5 hExt6)) h848Le (by framecalc using hctx))

theorem krawczyk_s3_mul_wp {rs : List Ty} {Γ : Env}
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    {ctx pool boxPtr pPtr ptPtr scrPtr w7 w5 : BitVec 64} {scrCap : Nat}
    {st st3 st4 st5 st6 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 vw6 vw7b : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {wpArg : Arg Val i64} {R : Mem 64 → Prop} {m26 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt14 : st.Extends st4) (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5)
    (hExt6 : st5.Extends st6) (hwf6 : st6.Wf) (h848Le : 848 ≤ scrCap)
    (hw7 : w7 = scrPtr + 560#64) (hw5 : w5 = scrPtr + 400#64)
    (hm26 : (AcbCtxPtrs ctx pool st6 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
      AcbAt st6 (scrPtr + 560#64) vw7b ⋆
      AcbAt st6 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m26)
    (hOk : ∀ st7 vw7c m27, st7.Wf → st6.Extends st7 →
      (∀ x y : CComplex, vw7b.contains x → AcbVal.contains y (v5r, v5i) →
        vw7c.contains (CComplex.cMul x y)) →
      (AcbCtxPtrs ctx pool st7 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
       AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
       AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
       AcbAt st7 (scrPtr + 560#64) vw7c ⋆
       AcbAt st6 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
       AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
       AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m27 →
      wp Γ Q X (k (1#64, ())) m27)
    (hFail : ∀ m27,
      KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m27 →
      wp Γ Q X (k (0#64, ())) m27) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "acb_mul" (Arg.var ctx, Arg.var w7, Arg.var w7, Arg.var w5, wpArg, ()) k) m26 := by
  have hExt46 := PoolState.Extends.trans hExt4 (PoolState.Extends.trans hExt5 hExt6)
  have hm26w5 := sep_mono (P' := AcbAt st6 (scrPtr + 400#64) (v5r, v5i))
    (fun _ h => q_acbAt_mono hExt46 h)
    (by framecalc using hm26 : (AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m26)
  refine wp_call_spec ((hAcbMul.of_le Spec.le_or_right).of_le Spec.le_or_left) ?_
  dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 848#64, scrCap - 848, st6, vw7b, (v5r, v5i), _, rfl, hwf6,
    hs2.1, hs2.2.1, hs2.2.2, by rw [hw7, hw5]; framecalc using hm26w5,
    fun rc st7 vw7c m27 _ hwf7 hExt7 => ⟨fun h1 hMul7 hm27 => ?_, fun h0 hm27 => ?_⟩⟩
  · subst h1; rw [hw7, hw5] at hm27
    exact hOk st7 vw7c m27 hwf7 hExt7 (fun x y hx hy => hMul7 x y hx hy trivial)
      (by framecalc using hm27)
  · subst h0; rw [hw7, hw5] at hm27
    have hExt47 := PoolState.Extends.trans hExt46 hExt7
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm27 : (AcbAt st3 scrPtr _ ⋆ _) m27)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m27)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m27)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m27)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m27)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m27)
    have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st6 (scrPtr + 640#64) _ ⋆ _) m27)
    have hpt := sep_mono (P' := AcbAt st7 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono hExt47 h) (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m27)
    have hp := q_poly_mono (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7))
      (by framecalc using hpt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m27)
    have hctx := acbCtxPtrs_to_arbCtx (m := m27) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hp : (AcbCtxPtrs ctx pool st7 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m27)
    exact hFail m27 (krawczyk_s3_fail_collapse hwf7 (PoolState.Extends.trans hExt14
      (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7))) h848Le
      (by framecalc using hctx))

theorem krawczyk_s3_sub2_wp {rs : List Ty} {Γ : Env}
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    {ctx pool boxPtr pPtr ptPtr scrPtr w8 w3 w0 : BitVec 64} {scrCap : Nat}
    {st st3 st4 st5 st6 st7 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 vw6 vw7c : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {wpArg : Arg Val i64} {R : Mem 64 → Prop} {m27 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt14 : st.Extends st4) (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5)
    (hExt6 : st5.Extends st6) (hExt7 : st6.Extends st7) (hwf7 : st7.Wf) (h848Le : 848 ≤ scrCap)
    (hw8 : w8 = scrPtr + 640#64) (hw3 : w3 = scrPtr + 240#64) (hw0 : w0 = scrPtr)
    (hm27 : (AcbCtxPtrs ctx pool st7 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
      AcbAt st7 (scrPtr + 560#64) vw7c ⋆
      AcbAt st6 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m27)
    (hOk : ∀ st8 vw8 m28, st8.Wf → st7.Extends st8 →
      (∀ s : CComplex, vw3.contains s →
        vw8.contains (CComplex.cSub (CReal.ofRat bPtR.mid, CReal.ofRat mIm) s)) →
      (AcbCtxPtrs ctx pool st8 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbAt st8 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
       AcbAt st8 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
       AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
       AcbAt st7 (scrPtr + 560#64) vw7c ⋆ AcbAt st8 (scrPtr + 640#64) vw8 ⋆
       AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
       AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m28 →
      wp Γ Q X (k (1#64, ())) m28)
    (hFail : ∀ m28,
      KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m28 →
      wp Γ Q X (k (0#64, ())) m28) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "acb_sub" (Arg.var ctx, Arg.var w8, Arg.var w0, Arg.var w3, wpArg, ()) k) m27 := by
  have hExt47 := PoolState.Extends.trans hExt4
    (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6 hExt7))
  have hm27w0 := sep_mono
    (P' := AcbAt st7 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)))
    (fun _ h => q_acbAt_mono hExt47 h) (by framecalc using hm27 : (AcbAt st3 scrPtr _ ⋆ _) m27)
  have hm27w3 := sep_mono (P' := AcbAt st7 (scrPtr + 240#64) vw3)
    (fun _ h => q_acbAt_mono hExt47 h)
    (by framecalc using hm27w0 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m27)
  have hm27w8s := q_acbAt_to_slot_sep
    (by framecalc using hm27w3 : (AcbAt st6 (scrPtr + 640#64) _ ⋆ _) m27)
  refine wp_call_spec (hAcbSub.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 848#64, scrCap - 848, st7,
    (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)), vw3, _, hwf7,
    hs2.1, hs2.2.1, hs2.2.2, by rw [hw8, hw3, hw0]; framecalc using hm27w8s,
    fun rc st8 vw8 m28 _ hwf8 hExt8 => ⟨fun h1 hSub8 hm28 => ?_, fun h0 hm28 => ?_⟩⟩
  · subst h1; rw [hw8, hw3, hw0] at hm28
    refine hOk st8 vw8 m28 hwf8 hExt8 ?_ (by framecalc using hm28)
    exact fun s hs => hSub8 _ s ⟨ArbVal.contains_point _, ArbVal.contains_point _⟩ hs trivial
  · subst h0; rw [hw8, hw3, hw0] at hm28
    have hExt48 := PoolState.Extends.trans hExt47 hExt8
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm28 : (AcbAt st8 scrPtr _ ⋆ _) m28)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m28)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st8 (scrPtr + 240#64) vw3 ⋆ _) m28)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m28)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m28)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m28)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st7 (scrPtr + 560#64) vw7c ⋆ _) m28)
    have hpt := sep_mono (P' := AcbAt st8 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono hExt48 h) (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m28)
    have hp := q_poly_mono
      (PoolState.Extends.trans hExt5
        (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8)))
      (by framecalc using hpt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m28)
    have hctx := acbCtxPtrs_to_arbCtx (m := m28) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hp : (AcbCtxPtrs ctx pool st8 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m28)
    exact hFail m28 (krawczyk_s3_fail_collapse hwf8 (PoolState.Extends.trans hExt14
      (PoolState.Extends.trans hExt5 (PoolState.Extends.trans hExt6
        (PoolState.Extends.trans hExt7 hExt8)))) h848Le (by framecalc using hctx))

theorem krawczyk_s3_add_wp {rs : List Ty} {Γ : Env}
    (hAcbAdd : Γ.Has "acb_add" acbAddFullSpec)
    {ctx pool boxPtr pPtr ptPtr scrPtr w9 w8 w7 : BitVec 64} {scrCap : Nat}
    {st st3 st4 st5 st7 st8 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 vw6 vw7c vw8 : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {wpArg : Arg Val i64} {R : Mem 64 → Prop} {m28 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt14 : st.Extends st4) (hExt34 : st3.Extends st4) (hExt48 : st4.Extends st8)
    (hExt8 : st7.Extends st8) (hwf8 : st8.Wf) (h848Le : 848 ≤ scrCap)
    (hw9 : w9 = scrPtr + 720#64) (hw8 : w8 = scrPtr + 640#64) (hw7 : w7 = scrPtr + 560#64)
    (hm28 : (AcbCtxPtrs ctx pool st8 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st8 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st5 (scrPtr + 160#64) vw2 ⋆
      AcbAt st8 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st5 (scrPtr + 480#64) vw6 ⋆
      AcbAt st7 (scrPtr + 560#64) vw7c ⋆ AcbAt st8 (scrPtr + 640#64) vw8 ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m28)
    (hOk : ∀ st9 vw9 m29, st9.Wf → st8.Extends st9 →
      (∀ a b : CComplex, vw8.contains a → vw7c.contains b → vw9.contains (CComplex.cAdd a b)) →
      (ArbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
       AcbSlot (scrPtr + 240#64) ⋆ AcbAt st9 (scrPtr + 320#64) (v4r, v4i) ⋆
       AcbSlot (scrPtr + 400#64) ⋆ AcbSlot (scrPtr + 480#64) ⋆ AcbSlot (scrPtr + 560#64) ⋆
       AcbSlot (scrPtr + 640#64) ⋆ AcbAt st9 (scrPtr + 720#64) vw9 ⋆
       region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆
       AcbAt st9 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m29 →
      wp Γ Q X (k (1#64, ())) m29)
    (hFail : ∀ m29,
      KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m29 →
      wp Γ Q X (k (0#64, ())) m29) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "acb_add" (Arg.var ctx, Arg.var w9, Arg.var w8, Arg.var w7, wpArg, ()) k) m28 := by
  have hm28w7 := sep_mono (P' := AcbAt st8 (scrPtr + 560#64) vw7c)
    (fun _ h => q_acbAt_mono hExt8 h)
    (by framecalc using hm28 : (AcbAt st7 (scrPtr + 560#64) vw7c ⋆ _) m28)
  refine wp_call_spec (hAcbAdd.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr + 848#64, scrCap - 848, st8, vw8, vw7c, _, hwf8, hs2.1, hs2.2.1, hs2.2.2,
    by rw [hw9, hw8, hw7]; framecalc using hm28w7,
    fun rc st9 vw9 m29 _ hwf9 hExt9 => ⟨fun h1 hAdd9 hm29 => ?_, fun h0 hm29 => ?_⟩⟩
  · subst h1; rw [hw9, hw8, hw7] at hm29
    have hExt49 := PoolState.Extends.trans hExt48 hExt9
    have hm29ctx := acbCtxPtrs_to_arbCtx (m := m29) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hm29 : (AcbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m29)
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm29ctx : (AcbAt st8 scrPtr _ ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st8 (scrPtr + 240#64) vw3 ⋆ _) m29)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st9 (scrPtr + 560#64) vw7c ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st9 (scrPtr + 640#64) vw8 ⋆ _) m29)
    have hw4 := sep_mono (P' := AcbAt st9 (scrPtr + 320#64) (v4r, v4i))
      (fun _ h => q_acbAt_mono hExt49 h)
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m29)
    have hpt := sep_mono (P' := AcbAt st9 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExt34 hExt49) h)
      (by framecalc using hw4 : (AcbAt st3 ptPtr _ ⋆ _) m29)
    have hp := q_poly_mono hExt49
      (by framecalc using hpt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m29)
    exact hOk st9 vw9 m29 hwf9 hExt9 (fun a b ha hb => hAdd9 a b ha hb trivial)
      (by framecalc using hp)
  · subst h0; rw [hw9, hw8, hw7] at hm29
    have hExt49 := PoolState.Extends.trans hExt48 hExt9
    have h1 := q_acbAt_to_slot_sep (by framecalc using hm29 : (AcbAt st8 scrPtr _ ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 160#64) vw2 ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st8 (scrPtr + 240#64) vw3 ⋆ _) m29)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m29)
    have h1 := q_acbAt_to_slot_sep
      (by framecalc using h1 : (AcbAt st7 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st5 (scrPtr + 480#64) vw6 ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st9 (scrPtr + 560#64) vw7c ⋆ _) m29)
    have h1 :=
      q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st9 (scrPtr + 640#64) vw8 ⋆ _) m29)
    have hpt := sep_mono (P' := AcbAt st9 ptPtr (.ball bPtR, .ball bPtI))
      (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExt34 hExt49) h)
      (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m29)
    have hp := q_poly_mono hExt49
      (by framecalc using hpt : (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m29)
    have hctx := acbCtxPtrs_to_arbCtx (m := m29) hs2.1 hs2.2.1 hs2.2.2
      (by framecalc using hp : (AcbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m29)
    exact hFail m29 (krawczyk_s3_fail_collapse hwf9 (PoolState.Extends.trans hExt14 hExt49) h848Le
      (by framecalc using hctx))

theorem krawczyk_s1_con0_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw1 vw2 : AcbVal} {mIm : Rat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hwf2 : st2.Wf) (hExt12 : st.Extends st2) (_hExt2 : st1.Extends st2) (h848Le : 848 ≤ scrCap)
    (hm5 : (ArbCtxPtrs ctx pool st2 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st1 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbAt st2 (scrPtr + 160#64) vw2 ⋆
      AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m5) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m5 :=
      by
  have h1 := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st1 scrPtr _ ⋆ _) m5)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st1 (scrPtr + 80#64) vw1 ⋆ _) m5)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st2 (scrPtr + 160#64) vw2 ⋆ _) m5)
  have hpt := sep_mono (P' := AcbAt st2 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt12 h) (by framecalc using h1 : (AcbAt st ptPtr _ ⋆ _) m5)
  exact krawczyk_s1_fail_collapse hwf2 hExt12 h848Le (by framecalc using hpt)

theorem krawczyk_s1_fin3_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw1 vw2 vw3 : AcbVal} {mIm : Rat} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hExt3 : st2.Extends st3) (h848Le : 848 ≤ scrCap)
    (hm6 : (AcbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st2 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbAt st3 (scrPtr + 80#64) vw1 ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m6) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m6 :=
      by
  have h1 := q_acbAt_to_slot_sep (by framecalc using hm6 : (AcbAt st2 scrPtr _ ⋆ _) m6)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 80#64) vw1 ⋆ _) m6)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m6)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m6)
  have hp := q_poly_mono hExt3
    (by framecalc using h1 : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m6)
  have hpt := sep_mono (P' := AcbAt st3 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt13 h) (by framecalc using hp : (AcbAt st ptPtr _ ⋆ _) m6)
  have hctx := acbCtxPtrs_to_arbCtx (m := m6) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hpt : (AcbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m6)
  exact krawczyk_s1_fail_collapse hwf3 hExt13 h848Le (by framecalc using hctx)

theorem krawczyk_s1_div_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw1 vw2 : AcbVal} {mIm : Rat} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hExt3 : st2.Extends st3) (h848Le : 848 ≤ scrCap)
    (hm6 : (AcbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st2 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbAt st3 (scrPtr + 80#64) vw1 ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m6) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m6 :=
      by
  have h1 := q_acbAt_to_slot_sep (by framecalc using hm6 : (AcbAt st2 scrPtr _ ⋆ _) m6)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 80#64) vw1 ⋆ _) m6)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m6)
  have hp := q_poly_mono hExt3
    (by framecalc using h1 : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m6)
  have hpt := sep_mono (P' := AcbAt st3 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt13 h) (by framecalc using hp : (AcbAt st ptPtr _ ⋆ _) m6)
  have hctx := acbCtxPtrs_to_arbCtx (m := m6) hs2.1 hs2.2.1 hs2.2.2
    (by framecalc using hpt : (AcbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆ _) m6)
  exact krawczyk_s1_fail_collapse hwf3 hExt13 h848Le (by framecalc using hctx)

theorem krawczyk_s1_deriv_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 st2 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw1 : AcbVal} {mIm : Rat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hwf2 : st2.Wf) (hExt12 : st.Extends st2) (h848Le : 848 ≤ scrCap)
    (hm5 : (ArbCtxPtrs ctx pool st2 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st1 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m5) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m5 :=
      by
  have h1 := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st1 scrPtr _ ⋆ _) m5)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st1 (scrPtr + 80#64) vw1 ⋆ _) m5)
  have hpt := sep_mono (P' := AcbAt st2 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt12 h) (by framecalc using h1 : (AcbAt st ptPtr _ ⋆ _) m5)
  exact krawczyk_s1_fail_collapse hwf2 hExt12 h848Le (by framecalc using hpt)

theorem krawczyk_s1_eval_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st1 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {mIm : Rat} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (h848Le : 848 ≤ scrCap)
    (hm4 : (ArbCtxPtrs ctx pool st1 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st1 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆
      region (scrPtr + 320#64) 528 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m4) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m4 :=
      by
  have h1 := q_acbAt_to_slot_sep (by framecalc using hm4 : (AcbAt st1 scrPtr _ ⋆ _) m4)
  have hpt := sep_mono (P' := AcbAt st1 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt1 h) (by framecalc using h1 : (AcbAt st ptPtr _ ⋆ _) m4)
  exact krawczyk_s1_fail_collapse hwf1 hExt1 h848Le (by framecalc using hpt)

theorem krawczyk_s3_con0_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st3 st4 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 vw6 : AcbVal} {v4r v4i v5r v5i : ArbVal} {mIm : Rat}
    {R : Mem 64 → Prop} {m24 : Mem 64}
    (hwf4 : st4.Wf) (hExt14 : st.Extends st4) (hExt4 : st3.Extends st4) (h848Le : 848 ≤ scrCap)
    (hm24 : (ArbCtxPtrs ctx pool st4 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
      AcbAt st3 (scrPtr + 240#64) vw3 ⋆ AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ AcbAt st4 (scrPtr + 480#64) vw6 ⋆
      AcbSlot (scrPtr + 560#64) ⋆
      AcbAt st3 (scrPtr + 640#64) (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbSlot (scrPtr + 720#64) ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
      AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m24) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m24 :=
      by
  have h1 := q_acbAt_to_slot_sep (by framecalc using hm24 : (AcbAt st3 scrPtr _ ⋆ _) m24)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 160#64) vw2 ⋆ _) m24)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 240#64) vw3 ⋆ _) m24)
  have h1 :=
    q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st4 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m24)
  have h1 :=
    q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆ _) m24)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st4 (scrPtr + 480#64) vw6 ⋆ _) m24)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h1 : (AcbAt st3 (scrPtr + 640#64) _ ⋆ _) m24)
  have hpt := sep_mono (P' := AcbAt st4 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt4 h) (by framecalc using h1 : (AcbAt st3 ptPtr _ ⋆ _) m24)
  exact krawczyk_s3_fail_collapse hwf4 hExt14 h848Le (by framecalc using hpt)

theorem krawczyk_s3_finish_bad {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st9 st10 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {v4r v4i : ArbVal} {vw9f : AcbVal} {R : Mem 64 → Prop} {m31 : Mem 64}
    (hwf10 : st10.Wf) (hExt19 : st.Extends st9) (hExt10 : st9.Extends st10) (h848Le : 848 ≤ scrCap)
    (hm31 : (ArbCtxPtrs ctx pool st10 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbAt st10 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ AcbSlot (scrPtr + 480#64) ⋆ AcbSlot (scrPtr + 560#64) ⋆
      AcbSlot (scrPtr + 640#64) ⋆ AcbAt st10 (scrPtr + 720#64) vw9f ⋆
      region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
      WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆
      AcbAt st9 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m31) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m31 :=
      by
  have hs4 := q_acbAt_to_slot_sep
    (by framecalc using hm31 : (AcbAt st10 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m31)
  have hs9 := q_acbAt_to_slot_sep
    (by framecalc using hs4 : (AcbAt st10 (scrPtr + 720#64) vw9f ⋆ _) m31)
  have hpt10 := sep_mono (P' := AcbAt st10 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt10 h) (by framecalc using hs9 : (AcbAt st9 ptPtr _ ⋆ _) m31)
  have hp10 := q_poly_mono hExt10
    (by framecalc using hpt10 : (WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆ _) m31)
  exact krawczyk_s3_fail_collapse hwf10 (PoolState.Extends.trans hExt19 hExt10) h848Le
    (by framecalc using hp10)

theorem krawczyk_s3_finish_ok {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st9 st10 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {v4r v4i : ArbVal} {vw9f : AcbVal} {R : Mem 64 → Prop} {m32 : Mem 64}
    (hwf10 : st10.Wf) (hExt19 : st.Extends st9) (hExt10 : st9.Extends st10) (h848Le : 848 ≤ scrCap)
    (hUniq : ∃ z0 : CComplex, vw9f.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
      ∀ u : CComplex, vw9f.contains u → evalZPolyC P u = (0, 0) → u = z0)
    (hm32 : (ArbCtxPtrs ctx pool st10 (scrPtr + 848#64) (scrCap - 848) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbAt st10 (scrPtr + 320#64) (v4r, v4i) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ AcbSlot (scrPtr + 480#64) ⋆ AcbSlot (scrPtr + 560#64) ⋆
      AcbSlot (scrPtr + 640#64) ⋆ AcbSlot (scrPtr + 720#64) ⋆
      region (scrPtr + 800#64) 48 ⋆ AcbAt st10 boxPtr vw9f ⋆
      WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆
      AcbAt st9 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m32) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 1#64 m32 :=
      by
  have hs4 := q_acbAt_to_slot_sep
    (by framecalc using hm32 : (AcbAt st10 (scrPtr + 320#64) (v4r, v4i) ⋆ _) m32)
  have hpt10 := sep_mono (P' := AcbAt st10 ptPtr (.ball bPtR, .ball bPtI))
    (fun _ h => q_acbAt_mono hExt10 h) (by framecalc using hs4 : (AcbAt st9 ptPtr _ ⋆ _) m32)
  have hp10 := q_poly_mono hExt10
    (by framecalc using hpt10 : (WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆ _) m32)
  have hreg := krawczyk_collapse_s3 (p := scrPtr) (m := m32) (by framecalc using hp10)
  exact ⟨st10, 848, vw9f, Or.inr rfl, hwf10, PoolState.Extends.trans hExt19 hExt10, h848Le,
    fun _ => ⟨hUniq, by framecalc using hreg⟩, fun h => absurd h (by decide)⟩

theorem krawczyk_s2_imag_pack_finish {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 : AcbVal} {v4r v5r : ArbVal} {rOpt v3 vEps : Option Rat}
    {mIm : Rat} {R : Mem 64 → Prop} {m22 : Mem 64}
    (hs2 : scrCap - 848 < 2 ^ 58 ∧ 0 < (scrPtr + 848#64).toNat ∧
      (scrPtr + 848#64).toNat + (scrCap - 848) < 2 ^ 64)
    (hExt3 : st2.Extends st3) (hExt13 : st.Extends st3)
    (hrPos : ∀ r : Rat, rOpt = some r → 0 < r)
    (hm22 : (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      ArfAt st3 scrPtr (.finite bPtR.mid) ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆
      ArfAt st3 (scrPtr + 40#64) (.finite mIm) ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆ AcbAt st3 (scrPtr + 240#64) vw3 ⋆
      ArbAt st3 (scrPtr + 320#64) v4r ⋆ ArfAt st3 (scrPtr + 320#64 + 40#64) (.finite mIm) ⋆
      MagAt (scrPtr + 320#64 + 40#64 + 24#64) rOpt ⋆
      ArbAt st3 (scrPtr + 400#64) v5r ⋆ ArfAt st3 (scrPtr + 400#64 + 40#64) (.finite 0) ⋆
      MagAt (scrPtr + 400#64 + 40#64 + 24#64) rOpt ⋆
      region (scrPtr + 480#64) 320 ⋆
      MagAt (scrPtr + 800#64) rOpt ⋆ MagAt (scrPtr + 816#64) v3 ⋆ MagAt (scrPtr + 832#64) vEps ⋆
      AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m22) :
    ∃ v4i v5i : ArbVal,
      (rOpt = none → v4i = .indet ∧ v5i = .indet) ∧
      (∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r, v4i = .ball ⟨mIm, r, h0⟩ ∧ v5i = .ball ⟨0, r, h0⟩) ∧
      (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
       AcbAt st3 scrPtr (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
         AcbAt st3 (scrPtr + 240#64) vw3 ⋆
       AcbAt st3 (scrPtr + 320#64) (v4r, v4i) ⋆ AcbAt st3 (scrPtr + 400#64) (v5r, v5i) ⋆
       region (scrPtr + 480#64) 320 ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
       WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆
       AcbAt st3 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m22 := by
  obtain ⟨v4i, hv4i, hm22p4⟩ :=
    krawczyk_pack_ball (m := m22) (fun r hr => Rat.le_of_lt (hrPos r hr))
    (by framecalc using hm22 :
      (ArfAt st3 (scrPtr + 320#64 + 40#64) (.finite mIm) ⋆
       MagAt (scrPtr + 320#64 + 40#64 + 24#64) rOpt ⋆ _) m22)
  obtain ⟨v5i, hv5i, hm22p5⟩ :=
    krawczyk_pack_ball (m := m22) (fun r hr => Rat.le_of_lt (hrPos r hr))
    (by framecalc using hm22p4 :
      (ArfAt st3 (scrPtr + 400#64 + 40#64) (.finite 0) ⋆
       MagAt (scrPtr + 400#64 + 40#64 + 24#64) rOpt ⋆ _) m22)
  have hm22f := krawczyk_stage2_finish (m22 := m22) hs2 hExt3 hExt13 (by framecalc using hm22p5)
  exact ⟨v4i, v5i, fun hn => ⟨hv4i.1 hn, hv5i.1 hn⟩,
    fun r hr => by
      obtain ⟨h0, h4⟩ := hv4i.2 r hr; obtain ⟨_, h5⟩ := hv5i.2 r hr; exact ⟨h0, h4, h5⟩,
    hm22f⟩

theorem krawczyk_s2_real_fin_pack {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st st2 st3 : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {vw2 vw3 : AcbVal} {rOpt v3 vEps : Option Rat} {mIm : Rat}
    {R : Mem 64 → Prop} {m18 : Mem 64}
    (hrPos : ∀ r : Rat, rOpt = some r → 0 < r)
    (hm18 : (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
      ArfAt st3 scrPtr (.finite bPtR.mid) ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆
      ArfAt st3 (scrPtr + 40#64) (.finite mIm) ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆
      AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆ AcbAt st3 (scrPtr + 240#64) vw3 ⋆
      ArfAt st3 (scrPtr + 320#64) (.finite bPtR.mid) ⋆ MagAt (scrPtr + 320#64 + 24#64) rOpt ⋆
      ArbSlot (scrPtr + 320#64 + 40#64) ⋆
      ArfAt st3 (scrPtr + 400#64) (.finite 0) ⋆ MagAt (scrPtr + 400#64 + 24#64) rOpt ⋆
      ArbSlot (scrPtr + 400#64 + 40#64) ⋆ region (scrPtr + 480#64) 320 ⋆
      MagAt (scrPtr + 800#64) rOpt ⋆ MagAt (scrPtr + 816#64) v3 ⋆ MagAt (scrPtr + 832#64) vEps ⋆
      AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m18) :
    ∃ v4r v5r : ArbVal,
      ((rOpt = none → v4r = .indet) ∧
       ∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r, v4r = .ball ⟨bPtR.mid, r, h0⟩) ∧
      ((rOpt = none → v5r = .indet) ∧
       ∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r, v5r = .ball ⟨0, r, h0⟩) ∧
      (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆
       ArfAt st3 scrPtr (.finite bPtR.mid) ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆
       ArfAt st3 (scrPtr + 40#64) (.finite mIm) ⋆ MagAt (scrPtr + 40#64 + 24#64) (some 0) ⋆
       AcbSlot (scrPtr + 80#64) ⋆ AcbAt st3 (scrPtr + 160#64) vw2 ⋆
         AcbAt st3 (scrPtr + 240#64) vw3 ⋆
       ArbAt st3 (scrPtr + 320#64) v4r ⋆ ArbSlot (scrPtr + 320#64 + 40#64) ⋆
       ArbAt st3 (scrPtr + 400#64) v5r ⋆ ArbSlot (scrPtr + 400#64 + 40#64) ⋆
       region (scrPtr + 480#64) 320 ⋆
       MagAt (scrPtr + 800#64) rOpt ⋆ MagAt (scrPtr + 816#64) v3 ⋆ MagAt (scrPtr + 832#64) vEps ⋆
       AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
       AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m18 := by
  obtain ⟨v4r, hv4r, hm18p4⟩ :=
    krawczyk_pack_ball (m := m18) (fun r hr => Rat.le_of_lt (hrPos r hr))
    (by framecalc using hm18 :
      (ArfAt st3 (scrPtr + 320#64) (.finite bPtR.mid) ⋆ MagAt (scrPtr + 320#64 + 24#64) rOpt ⋆
        _) m18)
  obtain ⟨v5r, hv5r, hm18p5⟩ :=
    krawczyk_pack_ball (m := m18) (fun r hr => Rat.le_of_lt (hrPos r hr))
    (by framecalc using hm18p4 :
      (ArfAt st3 (scrPtr + 400#64) (.finite 0) ⋆ MagAt (scrPtr + 400#64 + 24#64) rOpt ⋆ _) m18)
  exact ⟨v4r, v5r, hv4r, hv5r, by framecalc using hm18p5⟩

theorem krawczyk_cert_finish_wrap {P : FmpzPoly} {mRe mIm : Rat} {rOpt : Option Rat}
    {isR : Bool} {vw1 vw2 vw3 vw6 vw7a vw7b vw7c vw8 vw9f : AcbVal} {v4r v4i v5r v5i : ArbVal}
    (hPnorm : zPolyIsNormal P) (hPlen : 2 ≤ P.length) (hrPos : ∀ r : Rat, rOpt = some r → 0 < r)
    (hmIm : isR = true → mIm = 0)
    (hEval1 : ∀ u : CComplex,
      AcbVal.contains u (ArbVal.ball (RatBall.point mRe), ArbVal.ball (RatBall.point mIm)) →
      vw1.contains (evalZPolyC P u))
    (hDeriv2 : ∀ u : CComplex,
      AcbVal.contains u (ArbVal.ball (RatBall.point mRe), ArbVal.ball (RatBall.point mIm)) →
      vw2.contains (evalZPolyC (zPolyDeriv P) u))
    (hw2_nz : ¬ vw2.contains (0, 0))
    (hDiv3 : ∀ u v : CComplex, vw1.contains u → vw2.contains v → v ≠ (0, 0) → True →
      vw3.contains (cComplexDiv u v))
    (hv4r : (rOpt = none → v4r = .indet) ∧
      (∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r, v4r = .ball ⟨mRe, r, h0⟩))
    (hv5r : (rOpt = none → v5r = .indet) ∧
      (∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r, v5r = .ball ⟨0, r, h0⟩))
    (hv45i : (rOpt = none → v4i = (if isR then .ball (RatBall.point 0) else .indet) ∧
        v5i = (if isR then .ball (RatBall.point 0) else .indet)) ∧
      (∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r,
        v4i = (if isR then .ball (RatBall.point 0) else .ball ⟨mIm, r, h0⟩) ∧
        v5i = (if isR then .ball (RatBall.point 0) else .ball ⟨0, r, h0⟩)))
    (hD6 : ∀ u : CComplex, AcbVal.contains u (v4r, v4i) →
      vw6.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hw6_nz : ¬ vw6.contains (0, 0))
    (hDiv7 : ∀ u v : CComplex, vw6.contains u → vw2.contains v → v ≠ (0, 0) →
      vw7a.contains (cComplexDiv u v))
    (hSub7 : ∀ x y : CComplex, (1, 0) = x → vw7a.contains y → vw7b.contains (CComplex.cSub x y))
    (hMul7 : ∀ x y : CComplex, vw7b.contains x → AcbVal.contains y (v5r, v5i) →
      vw7c.contains (CComplex.cMul x y))
    (hSub8 : ∀ s : CComplex, vw3.contains s →
      vw8.contains (CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) s))
    (hw9f : ∀ a b : CComplex, vw8.contains a → vw7c.contains b →
      vw9f.contains (CComplex.cAdd a b) ∨
        (isR = true ∧ vw9f.1.contains (CComplex.cAdd a b).1 ∧ vw9f.2 = .ball (RatBall.point 0)))
    (hConC : ∀ u : CComplex, vw9f.contains u → AcbVal.contains u (v4r, v4i)) :
    ∃ z0 : CComplex, vw9f.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
      ∀ z : CComplex, vw9f.contains z → evalZPolyC P z = (0, 0) → z = z0 :=
  krawczyk_cert_finish_sound hPnorm hPlen hrPos hmIm
    (by have h := hEval1 (CReal.ofRat mRe, CReal.ofRat mIm)
          ⟨ArbVal.contains_point mRe, ArbVal.contains_point mIm⟩
        rwa [evalZPolyC_eq_evalZPolyComplex] at h)
    (by have h := hDeriv2 (CReal.ofRat mRe, CReal.ofRat mIm)
          ⟨ArbVal.contains_point mRe, ArbVal.contains_point mIm⟩
        rwa [evalZPolyC_eq_evalZPolyComplex] at h)
    hw2_nz (fun u v hu hv hvn => hDiv3 u v hu hv hvn trivial)
    ⟨fun hn => Prod.ext (hv4r.1 hn) (hv45i.1 hn).1,
     fun r hr => by
       obtain ⟨h0, h4r⟩ := hv4r.2 r hr; obtain ⟨_, h4i, _⟩ := hv45i.2 r hr
       exact ⟨h0, Prod.ext h4r h4i⟩⟩
    ⟨fun hn => Prod.ext (hv5r.1 hn) (hv45i.1 hn).2,
     fun r hr => by
       obtain ⟨h0, h5r⟩ := hv5r.2 r hr; obtain ⟨_, _, h5i⟩ := hv45i.2 r hr
       exact ⟨h0, Prod.ext h5r h5i⟩⟩
    hD6 hw6_nz
    (fun d v δ hd hv hvn hδ => hMul7 _ _ (hSub7 _ _ rfl (hDiv7 d v hd hv hvn)) hδ)
    hSub8 hw9f hConC

theorem krawczyk_s2_offs {w p : BitVec 64} (hw : w = p) :
    w + (0 : BitVec 64) * 80 = p ∧ w + (3 : BitVec 64) * 80 = p + 240#64 ∧
    w + (4 : BitVec 64) * 80 = p + 320#64 ∧ w + (5 : BitVec 64) * 80 = p + 400#64 ∧
    w + (9 : BitVec 64) * 80 = p + 720#64 := by
  subst hw
  refine ⟨by rw [show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero],
    by rw [show (3 : BitVec 64) * 80 = 240#64 by decide],
    by rw [show (4 : BitVec 64) * 80 = 320#64 by decide],
    by rw [show (5 : BitVec 64) * 80 = 400#64 by decide],
    by rw [show (9 : BitVec 64) * 80 = 720#64 by decide]⟩

theorem krawczyk_s1_alloc2_fail {ctx pool boxPtr pPtr ptPtr scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop}
    {bPtR bPtI : RatBall} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hs1 : scrCap - 800 < 2 ^ 58 ∧ 0 < (scrPtr + 800#64).toNat ∧
      (scrPtr + 800#64).toNat + (scrCap - 800) < 2 ^ 64)
    (hwf : st.Wf) (h800Le : 800 ≤ scrCap)
    (hm2 : (AcbCtxPtrs ctx pool st (scrPtr + 800#64) (scrCap - 800) ⋆ region scrPtr 800 ⋆
      AcbSlot boxPtr ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
      AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m2) :
    KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R 0#64 m2 :=
  ⟨st, 800, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st, h800Le,
    fun h => absurd h (by decide), fun _ => by
      have ha := acbCtxPtrs_to_arbCtx (m := m2) hs1.1 hs1.2.1 hs1.2.2 (by framecalc using hm2)
      framecalc using ha⟩

end

end LeanQbe.T.Examples.Flint.Proofs
