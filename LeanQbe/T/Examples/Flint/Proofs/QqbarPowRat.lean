/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarScale
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRoot
public import LeanQbe.T.Examples.Flint.Proofs.QqbarUnary
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 6 Power & Rational Ops (`60`–`62`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `60`–`62` of `Flint/Src/Qqbar.lean`:
* `qqbar_pow_ui`, `qqbar_add_rat`, `qqbar_mul_rat`.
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
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 0. Shared Pure Math, `BigRat`, Arena-Frame, & Commit-Tail Helpers -/

theorem q_rat_eq_zero_of_num_zero {q : Rat} (h : q.num = 0) : q = 0 :=
  Rat.ext h (by have hr := q.reduced; rw [h] at hr; simpa using hr)

theorem q_rat_num_div_den (q : Rat) : (q.num : Rat) / ((q.den : Int) : Rat) = q := by
  rw [← Rat.divInt_eq_div, Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat q.den_nz,
    Rat.normalize_eq_mk' q.num q.den q.den_nz q.reduced]

theorem q_polyIntPow_ne_zero {a : Int} (ha : a ≠ 0) (n : Nat) : polyIntPow a n ≠ 0 := by
  induction n with
  | zero => unfold polyIntPow; decide
  | succ k ih => simp only [polyIntPow]; exact Int.mul_ne_zero ha ih

theorem q_cComplexPow_eq_cPow (z : CComplex) (n : Nat) : cComplexPow z n = CComplex.cPow z n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cComplexPow CComplex.cPow; rw [ih]; unfold CComplex.cMul
    exact Prod.ext (by grind) (by grind)

theorem q_cComplexPow_zero (z : CComplex) : cComplexPow z 0 = (1, 0) := rfl

theorem q_cComplexPow_one (z : CComplex) : cComplexPow z 1 = z := by
  unfold cComplexPow CComplex.cMul; dsimp only
  change ((1 : CReal) * z.1 - 0 * z.2, 1 * z.2 + 0 * z.1) = z; exact Prod.ext (by grind) (by grind)

theorem q_cComplexPow_one_base (n : Nat) : cComplexPow (1, 0) n = (1, 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cComplexPow; rw [ih]; unfold CComplex.cMul; dsimp only
    exact Prod.ext (by grind) (by grind)

theorem q_cComplexPow_zero_base {n : Nat} (hn : 1 ≤ n) : cComplexPow (0, 0) n = (0, 0) := by
  cases n with
  | zero => omega
  | succ k => unfold cComplexPow CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)

theorem q_cComplex_mul_scale (s : Rat) (z : CComplex) :
    (z.1 * CReal.ofRat s, z.2 * CReal.ofRat s) = CComplex.cMul (CReal.ofRat s, 0) z := by
  unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)

theorem q_cComplex_mul_rat_comm (z : CComplex) (q : Rat) :
    CComplex.cMul z (CReal.ofRat q, 0) = CComplex.cMul (CReal.ofRat q, 0) z := by
  unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)

theorem q_cReal_ofRat_inj {a b : Rat} (h : CReal.ofRat a = CReal.ofRat b) : a = b := by
  have h1 : a ≤ b := (CReal.ofRat_le_iff a b).mp (by rw [h]; exact CReal.le_refl _)
  have h2 : b ≤ a := (CReal.ofRat_le_iff b a).mp (by rw [h]; exact CReal.le_refl _)
  grind

theorem q_cComplex_mul_scale_cancel {s : Int} (hs : s ≠ 0) {u v : CComplex}
    (h : CComplex.cMul (CReal.ofRat (s : Rat), 0) u =
         CComplex.cMul (CReal.ofRat (s : Rat), 0) v) : u = v := by
  have hsR : (s : Rat) ≠ 0 := fun h0 =>
    hs (Rat.intCast_inj.mp (show (s : Rat) = ((0 : Int) : Rat) from h0))
  have hsC : (CReal.ofRat (s : Rat), (0 : CReal)) ≠ (0, 0) := fun h0 => by
    have h1 : CReal.ofRat (s : Rat) = CReal.ofRat 0 := congrArg Prod.fst h0
    exact hsR (q_cReal_ofRat_inj h1)
  have hdiff : CComplex.cMul (CReal.ofRat (s : Rat), 0) (CComplex.cSub u v) = (0, 0) := by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    unfold CComplex.cMul at h1 h2; dsimp only at h1 h2
    unfold CComplex.cMul CComplex.cSub; dsimp only
    exact Prod.ext (by grind) (by grind)
  rcases CComplex.cMul_eq_zero_iff.mp hdiff with h1 | h2
  · exact absurd h1 hsC
  · have h1 := congrArg Prod.fst h2; have h2' := congrArg Prod.snd h2
    unfold CComplex.cSub at h1 h2'; dsimp only at h1 h2'
    exact Prod.ext (by grind) (by grind)

theorem q_cComplexPow_scale_mul (s : Int) (z : CComplex) (n : Nat) :
    CComplex.cPow (CComplex.cMul (CReal.ofRat (s : Rat), 0) z) n =
      CComplex.cMul (CReal.ofRat ((polyIntPow s n : Int) : Rat), 0) (cComplexPow z n) := by
  rw [q_cComplexPow_eq_cPow]
  induction n with
  | zero =>
    change ((1 : CReal), (0 : CReal)) = ((1 : CReal) * 1 - 0 * 0, (1 : CReal) * 0 + 0 * 1)
    exact Prod.ext (by grind) (by grind)
  | succ k ih =>
    change CComplex.cMul (CComplex.cMul (CReal.ofRat (s : Rat), 0) z)
        (CComplex.cPow (CComplex.cMul (CReal.ofRat (s : Rat), 0) z) k) =
      CComplex.cMul (CReal.ofRat (((s * polyIntPow s k : Int) : Rat)), 0)
        (CComplex.cMul z (CComplex.cPow z k))
    rw [ih, Rat.intCast_mul, CReal.ofRat_mul]
    unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)

theorem q_cComplexPow_ofRat_mkNorm (q : Rat) (n : Nat)
    (hd : polyIntPow (q.den : Int) n ≠ 0) :
    (CReal.ofRat (BigRat.mkNorm (polyIntPow q.num n) (polyIntPow (q.den : Int) n) hd).toRat, 0) =
      cComplexPow (CReal.ofRat q, 0) n := by
  rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div]
  have hEq : ((polyIntPow q.num n : Int) : Rat) / ((polyIntPow (q.den : Int) n : Int) : Rat) =
      q ^ n := by
    induction n with
    | zero => simp only [polyIntPow, Rat.pow_zero]; grind
    | succ k ih =>
      have hdk : polyIntPow (q.den : Int) k ≠ 0 :=
        q_polyIntPow_ne_zero (by have := q.den_nz; omega) k
      have h1 := ih hdk; simp only [polyIntPow, Rat.intCast_mul, Rat.pow_succ]; rw [← h1]
      have hqn : (q.num : Rat) / ((q.den : Int) : Rat) = q := q_rat_num_div_den q
      have hd1 : ((q.den : Int) : Rat) ≠ 0 := fun h0 => by
        have : (q.den : Int) = 0 := Rat.intCast_inj.mp (by simpa using h0)
        have := q.den_nz; omega
      have hd2 : ((polyIntPow (q.den : Int) k : Int) : Rat) ≠ 0 := fun h0 =>
        hdk (Rat.intCast_inj.mp (by simpa using h0))
      rw [← hqn]; grind
  rw [hEq]; clear hd hEq
  induction n with
  | zero => rw [Rat.pow_zero]; rfl
  | succ k ih =>
    unfold cComplexPow; rw [← ih]; unfold CComplex.cMul; dsimp only
    rw [Rat.pow_succ, CReal.ofRat_mul]; exact Prod.ext (by grind) (by grind)

theorem q_bigRat_at_to_atRat {st : PoolState} {p : BitVec 64} {br : BigRat} {m : Mem 64}
    (h : BigRat.At st p br m) : BigRat.AtRat st p br.toRat m := by
  unfold BigRat.AtRat
  have heq : BigRat.ofRat br.toRat = br := by cases br; rfl
  rw [heq]; exact h

theorem q_bigRat_atRat_mono {st st' : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hExt : st.Extends st') (h : BigRat.AtRat st p q m) : BigRat.AtRat st' p q m := by
  obtain ⟨hn, hd, hsep, hdn, hdd⟩ := h
  exact ⟨hn, hd, hsep, BigInt.Denotes.mono hExt hdn, BigInt.Denotes.mono hExt hdd⟩

theorem q_bigRat_atRat_unpack {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdh, hsep, hdn, hdd⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 p hn ⋆ cell64 (p + 8#64) hdh) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hm2⟩
  exact ⟨hn, hdh, hdn, hdd, by framecalc using h12⟩

theorem q_bigRat_atRat_pack {st : PoolState} {p hn hd : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st hn q.num) (hdd : BigInt.Denotes st hd (q.den : Int))
    (hm : (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m) :
    (BigRat.AtRat st p q ⋆ R) m := by
  have h0 : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hdj, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩

theorem q_arena_frame_conserve {ar0 ar1 ar2 : ArenaState}
    {dRest dCur dCur' : BitVec 64 → Prop}
    (hwf0 : ar0.Wf) (hExt01 : ar0.clearRetired.Extends ar1) (hExt12 : ar1.Extends ar2)
    (hwf2 : ar2.Wf) (hCons : ar1.Conserves ar2 dCur dCur')
    (hcov : ∀ j, (dRest j ∨ dCur j ∨ ar1.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j) :
    ∀ j, (dRest j ∨ dCur' j ∨ ar2.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) j := by
  have hbuf1 : ar1.bufPtr = ar0.bufPtr := hExt01.1
  have ht01 : ar0.top ≤ ar1.top := hExt01.2.2.1; have ht12 : ar1.top ≤ ar2.top := hExt12.2.2.1
  have hlt64 : ar2.top - ar0.top < 2 ^ 64 := by have := hwf2.1; have := hwf2.2.1; omega
  have hstepEq : ar0.bufPtr + BitVec.ofNat 64 ar1.top =
      (ar0.bufPtr + BitVec.ofNat 64 ar0.top) + BitVec.ofNat 64 (ar1.top - ar0.top) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le ht01]
  have _ := hwf0; intro j; have hc := hCons j; unfold ArenaState.Delta at hc; rw [hbuf1] at hc
  have hsplit : inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j ∨
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar1.top) (ar2.top - ar1.top) j ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) j := by
    unfold inRange; rw [hstepEq]
    generalize hb : ar0.bufPtr + BitVec.ofNat 64 ar0.top = b
    generalize hn1 : ar1.top - ar0.top = n1; generalize hn2 : ar2.top - ar1.top = n2
    rw [show ar2.top - ar0.top = n1 + n2 by omega]
    have hsub : j - (b + BitVec.ofNat 64 n1) = (j - b) - BitVec.ofNat 64 n1 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hsubToNat : (j - (b + BitVec.ofNat 64 n1)).toNat =
        (2 ^ 64 - n1 + (j - b).toNat) % 2 ^ 64 := by
      have hn1Lt : n1 < 2 ^ 64 := by omega
      rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1Lt]
    rw [hsubToNat]; have hdLt : (j - b).toNat < 2 ^ 64 := (j - b).isLt
    by_cases hlt : (j - b).toNat < n1
    · exact ⟨fun _ => by omega, fun _ => Or.inl hlt⟩
    · rw [show (2 ^ 64 - n1 + (j - b).toNat) % 2 ^ 64 = (j - b).toNat - n1 by
        rw [show 2 ^ 64 - n1 + (j - b).toNat = 2 ^ 64 + ((j - b).toNat - n1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
      exact ⟨fun h => by rcases h with h | h <;> omega, fun h => Or.inr (by omega)⟩
  rw [← hsplit, ← hcov j]; constructor
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · rcases hc.mp h with h1 | h2 | h3
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inl (Or.inr (Or.inr h2))
      · exact Or.inr h3
  · rintro ((h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (hc.mpr (Or.inl h))
    · exact Or.inr (hc.mpr (Or.inr (Or.inl h)))
    · exact Or.inr (hc.mpr (Or.inr (Or.inr h)))

theorem q_arena_frame_conserve_new {ar0 ar1 ar2 : ArenaState}
    {dRest dNew : BitVec 64 → Prop}
    (hwf0 : ar0.Wf) (hExt01 : ar0.clearRetired.Extends ar1) (hExt12 : ar1.Extends ar2)
    (hwf2 : ar2.Wf) (hCons : ar1.Conserves ar2 (fun _ => False) dNew)
    (hcov : ∀ j, (dRest j ∨ ar1.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j) :
    ∀ j, ((dRest j ∨ dNew j) ∨ ar2.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar2.top - ar0.top) j := by
  have h := q_arena_frame_conserve (dRest := dRest) (dCur := fun _ => False) (dCur' := dNew)
    hwf0 hExt01 hExt12 hwf2 hCons (fun j => by simp only [false_or]; exact hcov j)
  intro j; rw [← h j, or_assoc]

theorem q_memDom_or_sep {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MemDom d1 ⋆ MemDom d2 ⋆ R) m) : (MemDom (fun j => d1 j ∨ d2 j) ⋆ R) m := by
  have h0 : ((MemDom d1 ⋆ MemDom d2) ⋆ R) m := by framecalc using hm
  obtain ⟨m12, m3, hu, hd, h12, h3⟩ := sep_iff.mp h0
  obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp h12
  refine sep_iff.mpr ⟨m1 ∪ m2, m3, hu, hd, fun j => ?_, h3⟩
  rw [mem_union_iff, h1 j, h2 j]

theorem q_carve_acb4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 320 ⋆ R) m) :
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆
      AcbSlot (p + 240#64) ⋆ R) m := by
  have h1 : ((region p 240 ⋆ region (p + 240#64) 80) ⋆ R) m := by
    rw [← region_split (by decide)]; exact hm
  have h3 := q_carve_acb3 (p := p) (m := m) (by framecalc using h1)
  have h4 := sep_mono (P' := AcbSlot (p + 240#64)) (fun _ h => q_region80_to_acbSlot h)
    (by framecalc using h3 : (region (p + 240#64) 80 ⋆ _) m)
  framecalc using h4

theorem q_rejoin_acb4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆
      AcbSlot (p + 240#64) ⋆ R) m) : (region p 320 ⋆ R) m := by
  have h3 := q_rejoin_acb3 (p := p) (m := m) (by framecalc using hm)
  have h4 := sep_mono (P' := region (p + 240#64) 80) (fun _ h => q_acbSlot_to_region80 h)
    (by framecalc using h3 : (AcbSlot (p + 240#64) ⋆ _) m)
  have h5 : ((region p 240 ⋆ region (p + 240#64) 80) ⋆ R) m := by framecalc using h4
  rw [← region_split (by decide)] at h5; exact h5

/-- Generic post-scratch-restore state before `if (ok == 0) { arena->top = saved_top; return 0; }
return (qqbar_poly_commit(...) != 0) ? ... : 0;` shared by `pow_ui`, `add_rat`, `mul_rat`. -/
@[expose] def RatFrameOkPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr outPtr :
    BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px : FmpzPoly)
    (zr : CComplex) (encX : AcbVal) (dPR dER dPX dEX : BitVec 64 → Prop)
    (RExtra : PoolState → Mem 64 → Prop) (ok : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (stF : PoolState) (arF : ArenaState),
    (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st0.Extends stF ∧ arF.Wf ∧ ar0.clearRetired.Extends arF ∧
    (ok = 1#64 → ∃ (Pr : FmpzPoly) (vRes : AcbVal) (dSrc dFrame : BitVec 64 → Prop),
      Pr ≠ [] ∧ evalZPolyC Pr zr = (0, 0) ∧ vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC Pr w = (0, 0) → w = zr) ∧
      (∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAt stF outPtr Pr) dSrc ⋆ MemDom dFrame ⋆
       FmpzPolyUnaryCapPre stF resPtr xPtr Px allocR allocX dPR dPX ⋆
       WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
       (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆
       RExtra stF) m) ∧
    (ok = 0#64 → ∃ dDead : BitVec 64 → Prop,
      (∀ j, (dDead j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ MemDom ar0.retired ⋆
       MemDom dDead ⋆ FmpzPolyUnaryCapFail stF resPtr xPtr Px allocR allocX dPR dPX ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
       (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆
       RExtra stF) m)

theorem q_rat_frame_fail_release
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 allocR allocX : Nat} {st0 stF : PoolState} {ar0 arF : ArenaState} {Px : FmpzPoly}
    {zx zr : CComplex} {encX : AcbVal} {dRes dPR dER dPX dEX dX dDead : BitVec 64 → Prop}
    {RExtra : PoolState → Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfAr : ar0.Wf) (hwfArF : arF.Wf)
    (hExtArF : ar0.clearRetired.Extends arF)
    (hcov : ∀ j, (dDead j ∨ arF.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hm0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ MemDom ar0.retired ⋆
      MemDom dDead ⋆ FmpzPolyUnaryCapFail stF resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆
      RExtra stF) mF)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr zx zr dRes' dX ⋆ RExtra st') m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ RExtra st') m' →
          Q (0#64, ()) m')) :
    storeOk mF i64 (arenaPtr + 8#64) ∧
    Q (0#64, ()) (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar0) (m := mF)
    hwfArF hExtArF.1 hExtArF.2.1 hExtArF.2.2.1 hcov (by framecalc using hm0)
  refine ⟨hokRel, ?_⟩
  generalize hmR : storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top) = mR at hmRel ⊢
  have hFail := q_qqbarUnaryDom_pack_fail (m := mR) (allocR := allocR) (allocX := allocX)
    (dPR := dPR) (dER := dER) (dPX := dPX) (dEX := dEX) hPxNe hPxEv hConX hUniqX hdX
    (by framecalc using hmRel)
  have hCons0 : ar0.Conserves ar0 dRes (fun j => dPR j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (ArenaState.Conserves.refl ar0 (fun j => dPR j ∨ dER j))
  exact (hQ 0#64 stF ar0 (fun j => dPR j ∨ dER j) mR (Or.inl rfl) hwfF hExt0F hwfAr
    (ArenaState.Extends.refl ar0) hCons0).2 rfl (by framecalc using hFail)

theorem q_rat_frame_commit0_fail
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 allocR allocX : Nat} {st0 stF : PoolState} {ar0 : ArenaState} {Px : FmpzPoly}
    {zx zr : CComplex} {encX vRes : AcbVal} {dRes dPR dER dPX dEX dX : BitVec 64 → Prop}
    {RExtra : PoolState → Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfAr : ar0.Wf)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hmC : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar0.clearRetired s0 c0 ⋆
      FmpzPolyUnaryCapFail stF resPtr xPtr Px allocR allocX dPR dPX ⋆ MemDom ar0.retired ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆
      RExtra stF) m1)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr zx zr dRes' dX ⋆ RExtra st') m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ RExtra st') m' →
          Q (0#64, ()) m')) : Q (0#64, ()) m1 := by
  obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := q_qqbarCtxPtrs_reattach_retired
    (ArenaState.Wf.clearRetired hwfAr) (ArenaState.Extends.refl ar0.clearRetired)
    (ArenaState.Conserves.refl ar0.clearRetired dPR)
    (by framecalc using hmC :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar0.clearRetired s0 c0 ⋆
        MemDom ar0.retired ⋆ _) m1)
  have hSlotE := withDom_mono_pred (P' := AcbSlot (resPtr + 24#64))
    (fun _ ha => q_acbAt_to_slot ha)
    (by framecalc using hmO : (WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ _) m1)
  have hFail := q_qqbarUnaryDom_pack_fail (m := m1) (allocR := allocR) (allocX := allocX)
    (dPR := dPR) (dER := dER) (dPX := dPX) (dEX := dEX) hPxNe hPxEv hConX hUniqX hdX
    (by framecalc using hSlotE)
  have hConsRes : ar0.Conserves arOut dRes (fun j => dPR j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsO)
  exact (hQ 0#64 stF arOut (fun j => dPR j ∨ dER j) m1 (Or.inl rfl)
    hwfF hExt0F hwfO hExtO hConsRes).2 rfl (by framecalc using hFail)

theorem q_rat_tail_refine {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64} {c0 allocR' allocX : Nat}
    {st0 stF : PoolState} {ar0 arOut : ArenaState} {Px Pr : FmpzPoly} {zx zr : CComplex}
    {encX vRes : AcbVal} {dRes dPR dPR' dER dPX dEX dX : BitVec 64 → Prop}
    {RExtra : PoolState → Mem 64 → Prop} {m1 : Mem 64} {precArg : Arg Val i64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfO : arOut.Wf) (hExtO : ar0.Extends arOut)
    (hConsO : ar0.Conserves arOut dPR dPR')
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConR : vRes.contains zr)
    (hUniqR : ∀ w, vRes.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hExtraMono : ∀ {s1 s2 : PoolState} {m : Mem 64}, s1.Extends s2 → RExtra s1 m → RExtra s2 m)
    (hmC : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arOut s0 c0 ⋆
      FmpzPolyUnaryCapPost stF resPtr xPtr Px Pr allocR' allocX dPR' dPX ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆
      RExtra stF) m1)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr zx zr dRes' dX ⋆ RExtra st') m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ RExtra st') m' →
          Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var (resPtr + 24#64), Arg.var resPtr, precArg, ()) k) m1 := by
  have hRest : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arOut s0 c0 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
       WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ RExtra stF)) m1 := by
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmC; unfold QqbarUnaryDomRest
    by_cases heq : resPtr = xPtr
    · subst heq; simp only [↓reduceIte] at hmC ⊢; framecalc using hmC
    · simp only [heq, ↓reduceIte] at hmC ⊢
      have hx := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX (by framecalc using hmC :
        (WithDom (FmpzPolyAtCap stF xPtr Px allocX) dPX ⋆
          WithDom (AcbAt stF (xPtr + 24#64) encX) dEX ⋆ _) m1)
      have hx' := q_withDom_congr (fun j => (hdX heq j).symm) hx
      framecalc using hx'
  have hConsRes : ar0.Conserves arOut dRes (fun j => dPR' j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsO)
  have hmArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hRest :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arOut s0 c0 ⋆ _) m1)
  obtain ⟨hdER, hmFlat⟩ := q_withDom_acbAt_dom (by framecalc using hmArb :
    (WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ _) m1)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, stF, Pr, allocR', dPR', vRes, zr, _,
    hwfF, hPrNe, hPrEv, hConR, hUniqR, by framecalc using hmFlat,
    fun rcR stR encR mR _ hwfR hExtFR => ⟨fun h1R hConR' hUniqR' hmR => ?_, fun h0R hmR => ?_⟩⟩
  · subst h1R
    have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
      (ArbCtxPtrs arbPtr poolPtr stR s0 c0 ⋆ _) mR)
    have hRestR := sep_mono (P' := QqbarUnaryDomRest stR resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFR h)
      (by framecalc using hctxR : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mR)
    have hExR := sep_mono (P' := RExtra stR) (fun _ h => hExtraMono hExtFR h)
      (by framecalc using hRestR : (RExtra stF ⋆ _) mR)
    have hE' := q_acbAt_to_withDom hdER (by framecalc using hExR :
      (AcbAt stR (resPtr + 24#64) encR ⋆ _) mR)
    have hiso := qqbarIsoAt_withDom_pack hPrNe hPrEv hConR' hUniqR' (by framecalc using hE' :
      (WithDom (FmpzPolyAtCap stR resPtr Pr allocR') dPR' ⋆
        WithDom (AcbAt stR (resPtr + 24#64) encR) dER ⋆ _) mR)
    exact hK 1#64 mR ((hQ 1#64 stR arOut (fun j => dPR' j ∨ dER j) mR (Or.inr rfl)
      hwfR (PoolState.Extends.trans hExt0F hExtFR) hwfO hExtO hConsRes).1 rfl Pr
      (by unfold QqbarUnaryDomPost; framecalc using hiso))
  · subst h0R
    have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
      (ArbCtxPtrs arbPtr poolPtr stR s0 c0 ⋆ _) mR)
    have hRestR := sep_mono (P' := QqbarUnaryDomRest stR resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFR h)
      (by framecalc using hctxR : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mR)
    have hExR := sep_mono (P' := RExtra stR) (fun _ h => hExtraMono hExtFR h)
      (by framecalc using hRestR : (RExtra stF ⋆ _) mR)
    have hE' := q_acbSlot_to_withDom hdER (by framecalc using hExR :
      (AcbSlot (resPtr + 24#64) ⋆ _) mR)
    have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr allocR')
      (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
      (by framecalc using hE' : (WithDom (FmpzPolyAtCap stR resPtr Pr allocR') dPR' ⋆ _) mR)
    have hQslot := qqbarSlot_withDom_pack (by framecalc using hPslot :
      (WithDom (FmpzPolySlotCap resPtr allocR') dPR' ⋆
        WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) mR)
    exact hK 0#64 mR ((hQ 0#64 stR arOut (fun j => dPR' j ∨ dER j) mR (Or.inl rfl)
      hwfR (PoolState.Extends.trans hExt0F hExtFR) hwfO hExtO hConsRes).2 rfl
      (by unfold QqbarUnaryDomFail; framecalc using hQslot))

theorem q_rat_tail_simplify {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64} {c0 allocR' allocX : Nat}
    {st0 stF : PoolState} {ar0 arOut : ArenaState} {Px Pr : FmpzPoly} {zx zr : CComplex}
    {encX vRes : AcbVal} {dRes dPR dPR' dER dPX dEX dX : BitVec 64 → Prop}
    {RExtra : PoolState → Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSimp : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfO : arOut.Wf) (hExtO : ar0.Extends arOut)
    (hConsO : ar0.Conserves arOut dPR dPR')
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConR : vRes.contains zr)
    (hUniqR : ∀ w, vRes.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hExtraMono : ∀ {s1 s2 : PoolState} {m : Mem 64}, s1.Extends s2 → RExtra s1 m → RExtra s2 m)
    (hmC : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arOut s0 c0 ⋆
      FmpzPolyUnaryCapPost stF resPtr xPtr Px Pr allocR' allocX dPR' dPX ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆
      RExtra stF) m1)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr zx zr dRes' dX ⋆ RExtra st') m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ RExtra st') m' →
          Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_simplify_poly"
      (Arg.var ctxPtr, Arg.var resPtr, ()) k) m1 := by
  have hRest : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arOut s0 c0 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
       WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ RExtra stF)) m1 := by
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmC; unfold QqbarUnaryDomRest
    by_cases heq : resPtr = xPtr
    · subst heq; simp only [↓reduceIte] at hmC ⊢; framecalc using hmC
    · simp only [heq, ↓reduceIte] at hmC ⊢
      have hx := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX (by framecalc using hmC :
        (WithDom (FmpzPolyAtCap stF xPtr Px allocX) dPX ⋆
          WithDom (AcbAt stF (xPtr + 24#64) encX) dEX ⋆ _) m1)
      have hx' := q_withDom_congr (fun j => (hdX heq j).symm) hx
      framecalc using hx'
  have hConsRes : ar0.Conserves arOut dRes (fun j => dPR' j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsO)
  have hiso := qqbarIsoAt_withDom_pack hPrNe hPrEv hConR hUniqR (by framecalc using hRest :
    (WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
      WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆ _) m1)
  refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stF, arOut, Pr, zr,
    fun j => dPR' j ∨ dER j, QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ RExtra stF,
    hwfF, hwfO, by framecalc using hiso,
    fun rcS stS arS dResS mS _ hwfS hExtFS hwfArS hExtArS hConsS =>
      ⟨fun h1S PrS hmS => ?_, fun h0S hmS => ?_⟩⟩
  · subst h1S
    have hRestS := sep_mono (P' := QqbarUnaryDomRest stS resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFS h)
      (by framecalc using hmS : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mS)
    have hExS := sep_mono (P' := RExtra stS) (fun _ h => hExtraMono hExtFS h)
      (by framecalc using hRestS : (RExtra stF ⋆ _) mS)
    exact hK 1#64 mS ((hQ 1#64 stS arS dResS mS (Or.inr rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS (ArenaState.Extends.trans hExtO hExtArS)
      (ArenaState.Conserves.trans hExtO hExtArS hwfArS hConsRes hConsS)).1 rfl PrS
      (by unfold QqbarUnaryDomPost; framecalc using hExS))
  · subst h0S
    have hRestS := sep_mono (P' := QqbarUnaryDomRest stS resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFS h)
      (by framecalc using hmS : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mS)
    have hExS := sep_mono (P' := RExtra stS) (fun _ h => hExtraMono hExtFS h)
      (by framecalc using hRestS : (RExtra stF ⋆ _) mS)
    exact hK 0#64 mS ((hQ 0#64 stS arS dResS mS (Or.inl rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS (ArenaState.Extends.trans hExtO hExtArS)
      (ArenaState.Conserves.trans hExtO hExtArS hwfArS hConsRes hConsS)).2 rfl
      (by unfold QqbarUnaryDomFail; framecalc using hExS))

/-! ## 62. `qqbar_mul_rat_wp` -/

private theorem q_mul_rat_poly_exists {Px : FmpzPoly} {zx : CComplex} {q : Rat}
    (hPxNorm : zPolyIsNormal Px) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) :
    ∃ (Out0 OutP : FmpzPoly),
      Out0.length = Px.length ∧
      (∀ j : Nat, j < Px.length → Out0.getD j 0 =
        Px.getD j 0 * (polyIntPow (q.den : Int) j * polyIntPow q.num (Px.length - 1 - j))) ∧
      zPolyIsNormal Out0 ∧ OutP = zPolyPrimitivePart Out0 ∧ OutP ≠ [] ∧
      evalZPolyC OutP (CComplex.cMul zx (CReal.ofRat q, 0)) = (0, 0) := by
  let Out0 : FmpzPoly := List.ofFn fun i : Fin Px.length =>
    Px.getD i.val 0 * (polyIntPow (q.den : Int) i.val * polyIntPow q.num (Px.length - 1 - i.val))
  have hOlen : Out0.length = Px.length := by simp [Out0]
  have hOget : ∀ i : Nat, i < Px.length →
      Out0.getD i 0 =
        Px.getD i 0 * (polyIntPow (q.den : Int) i * polyIntPow q.num (Px.length - 1 - i)) :=
    fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hOlen]; exact hi),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp [Out0]
  have hqDenNe : (q.den : Int) ≠ 0 := by have := q.den_nz; omega
  have hONorm : zPolyIsNormal Out0 := by
    apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
    have hPos : 0 < Px.length := List.length_pos_iff.mpr hPxNe
    rw [hOlen, hOget (Px.length - 1) (by omega), show Px.length - 1 - (Px.length - 1) = 0 by omega]
    simp only [polyIntPow, Int.mul_one]
    exact Int.mul_ne_zero (zPolyIsNormal_last_ne_zero hPxNorm hPxNe)
      (q_polyIntPow_ne_zero hqDenNe _)
  have hONe : Out0 ≠ [] := fun h0 =>
    hPxNe (List.eq_nil_of_length_eq_zero (by rw [← hOlen, h0]; rfl))
  refine ⟨Out0, zPolyPrimitivePart Out0, hOlen, hOget, hONorm, rfl,
    zPolyPrimitivePart_ne_nil hONorm hONe, ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff]
  have hEv := qqbar_mul_rat_eval hqDenNe hOlen hOget zx
  rw [q_rat_num_div_den] at hEv
  rw [evalZPolyC_eq_evalZPolyComplex] at hPxEv
  have hmul : CComplex.cMul zx (CReal.ofRat q, 0) = CComplex.ofRat q * zx := by
    rw [q_cComplex_mul_rat_comm]; rfl
  rw [hmul, hEv, hPxEv]
  change CComplex.cMul _ (0, 0) = (0, 0)
  unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)

theorem q_pow_bi_step {rs : List Ty} {Γ : Env}
    {poolPtr baseH expBv : BitVec 64} {st : PoolState} {zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hwf : st.Wf) (hden : BigInt.Denotes st baseH zb) (hm : (BiPool.At poolPtr st ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res (polyIntPow zb expBv.toNat)) →
      (BiPool.At poolPtr st' ⋆ R) m' → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
      (Arg.var poolPtr, Arg.var baseH, Arg.var expBv, ()) k) m := by
  refine wp_call_spec hPowBi ?_; dsimp only [vals, Arg.val]
  exact ⟨st, zb, R, hwf, hden, hm, fun res st' m' hwf' hExt hres hm' =>
    hK res st' m' hwf' hExt hres hm'⟩

theorem q_bi_mul_step {rs : List Ty} {Γ : Env}
    {poolPtr aH bH : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hwf : st.Wf) (hA : BigInt.Denotes st aH za) (hB : BigInt.Denotes st bH zb)
    (hm : (BiPool.At poolPtr st ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res (za * zb)) →
      (BiPool.At poolPtr st' ⋆ R) m' → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var poolPtr, Arg.var aH, Arg.var bH, ()) k) m := by
  refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
  exact ⟨st, za, zb, R, hwf, hA, hB, hm, fun res st' m' hwf' hExt hres hm' =>
    hK res st' m' hwf' hExt hres hm'⟩

private theorem q_arb_set_fmpq_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr rrPtr rPtr : BitVec 64} {scrCap : Nat} {st : PoolState} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {precArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSetQ : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ ArbSlot rrPtr ⋆
      BigRat.AtRat st rPtr q ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vr.contains (CReal.ofRat q) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' rrPtr vr ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot rrPtr ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_fmpq"
      (Arg.var arbPtr, Arg.var rrPtr, Arg.var rPtr, precArg, ()) k) m := by
  refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
  exact ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, hm, fun rc st' vr m' h01 hwf' hExt =>
    ⟨fun h1 hc hm' => by subst h1; exact (hK 1#64 st' vr m' h01 hwf' hExt).1 rfl hc hm',
     fun h0 hm' => by subst h0; exact (hK 0#64 st' vr m' h01 hwf' hExt).2 rfl hm'⟩⟩

private theorem q_acb_mul_arb_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr dstPtr srcPtr cPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx : AcbVal} {vc : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {precArg : Arg Val i64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMulArb : Γ.Has "acb_mul_arb" acbMulArbFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
      AcbAt st srcPtr vx ⋆ ArbAt st cPtr vc ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ u r, vx.contains u → vc.contains r → vres.contains (u.1 * r, u.2 * r)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' dstPtr vres ⋆
          AcbAt st' srcPtr vx ⋆ ArbAt st' cPtr vc ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
          AcbAt st' srcPtr vx ⋆ ArbAt st' cPtr vc ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_mul_arb"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var srcPtr, Arg.var cPtr, precArg, ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec (hMulArb.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vx, vc, R, hwf, hc, hs, hfit, by framecalc using hAcb,
    fun rc st' vres m' h01 hwf' hExt => ⟨fun h1 hc' hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vres m' h01 hwf' hExt).1 rfl hc' (by framecalc using hArb)
  · subst h0
    have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vres m' h01 hwf' hExt).2 rfl (by framecalc using hArb)

theorem q_buf_cells_to_memDom {outPtr cOut : BitVec 64} {ws : List (BitVec 64)} {len : Nat}
    {dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ws.length = len) (hlt : len < 2 ^ 58)
    (hdOut : ∀ j, dOut j ↔ inRange outPtr 24 j ∨ inRange cOut (8 * len) j)
    (hm : (cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 len) ⋆ array64 cOut ws ⋆ R) m) :
    (MemDom dOut ⋆ R) m := by
  have h0 : ((cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 len) ⋆ array64 cOut ws) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ?_, hm2⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp (by framecalc using hm1 :
    ((cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 len)) ⋆ array64 cOut ws) m1)
  have hHreg : region outPtr 24 mH := by
    have h3 : array64 outPtr [cOut, 0#64, BitVec.ofNat 64 len] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cOut (8 * len) mArr := by
    simpa [hlen] using array64_to_region (by omega) hArr
  intro j; rw [hdOut j, union_eq, mem_union_iff,
    region_to_memDom (by decide) hHreg j, region_to_memDom (by omega) hAreg j]

theorem q_carve_arb1_acb3 {s0 rrPtr zwPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hrr : rrPtr = s0) (hzw : zwPtr = s0 + 40#64) (hm : (region s0 280 ⋆ R) m) :
    (ArbSlot rrPtr ⋆ AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆
      AcbSlot (zwPtr + 160#64) ⋆ R) m := by
  have h1 := sep_mono (P' := region s0 40 ⋆ region (s0 + 40#64) 240)
    (fun _ h => by rw [← region_split (n1 := 40) (n2 := 240) (by decide)]; exact h) hm
  have h2 := sep_mono (P' := ArbSlot rrPtr)
    (fun _ h => by rw [hrr]; exact q_region40_to_arbSlot h)
    (by framecalc using h1 : (region s0 40 ⋆ _) m)
  have h3 := q_carve_acb3 (p := zwPtr) (m := m) (by rw [hzw]; framecalc using h2)
  framecalc using h3

theorem q_rejoin_arb1_acb3 {s0 rrPtr zwPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hrr : rrPtr = s0) (hzw : zwPtr = s0 + 40#64)
    (hm : (ArbSlot rrPtr ⋆ AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆
      AcbSlot (zwPtr + 160#64) ⋆ R) m) : (region s0 280 ⋆ R) m := by
  have h3 := q_rejoin_acb3 (p := zwPtr) (m := m) (by framecalc using hm)
  have h1 := sep_mono (P' := region s0 40)
    (fun _ h => by rw [← hrr]; exact q_arbSlot_to_region40 h)
    (by framecalc using h3 : (ArbSlot rrPtr ⋆ _) m)
  rw [hzw] at h1
  have h2 : ((region s0 40 ⋆ region (s0 + 40#64) 240) ⋆ R) m := by framecalc using h1
  rw [← region_split (n1 := 40) (n2 := 240) (by decide)] at h2; exact h2

theorem q_mul_rat_prim_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr : BitVec 64}
    {c0 allocR allocX : Nat} {st : PoolState} {ar ar1 : ArenaState}
    {Palg Out0 : FmpzPoly} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hwf : st.Wf) (hwfAr1 : ar1.Wf) (hOlen : Out0.length = Palg.length)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 s0 c0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st outPtr Out0 Palg.length) dOut ⋆
      FmpzPolyUnaryCapPre st resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st rPtr q ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar1 s0 c0 ⋆ MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st' outPtr (zPolyPrimitivePart Out0) Palg.length) dOut ⋆
         FmpzPolyUnaryCapPre st' resPtr algPtr Palg allocR allocX dPR dPX ⋆
         (if resPtr = algPtr then WithDom (AcbAt st' (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt st' (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st' rPtr q ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar1 s0 c0 ⋆ MemDom ar.retired ⋆
         MemDom dOut ⋆ FmpzPolyUnaryCapPre st' resPtr algPtr Palg allocR allocX dPR dPX ⋆
         (if resPtr = algPtr then WithDom (AcbAt st' (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt st' (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st' rPtr q ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
      (Arg.var polyPtr, Arg.var outPtr, Arg.var outPtr, ()) k) m := by
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 s0 c0 ⋆ _) m)
  refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar1, Out0, Palg.length, Palg.length, dOut, dOut, _,
    hwf, hwfAr1, by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hPoly,
    fun rcP stP arP allocP dOutP mP h01 hwfP hExtAP _ _ _ hNoRe =>
      ⟨fun h1P hmP => ?_, fun h0P hmP => ?_⟩⟩
  · subst h1P; obtain ⟨hArE, hDE, hAlE⟩ := hNoRe (by omega); rw [hArE, hDE, hAlE] at hmP
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmP; simp only [↓reduceIte] at hmP
    have hctxP := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hmP :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr stP ar1 ⋆ _) mP)
    have hP1 := q_fmpzPolyUnaryCapPre_mono (m := mP) hExtAP (by framecalc using hctxP)
    have hA1 := q_unary_acb_ite_mono hExtAP (by framecalc using hP1 :
      ((if resPtr = algPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ _) mP)
    have hR1 := sep_mono (P' := BigRat.AtRat stP rPtr q) (fun _ h => q_bigRat_atRat_mono hExtAP h)
      (by framecalc using hA1 : (BigRat.AtRat st rPtr q ⋆ _) mP)
    exact (hK 1#64 stP mP h01 hwfP hExtAP).1 rfl (by framecalc using hR1)
  · subst h0P; obtain ⟨hArE, hDE, hAlE⟩ := hNoRe (by omega); rw [hArE, hDE, hAlE] at hmP
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmP; simp only [↓reduceIte] at hmP
    have hctxP := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hmP :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr stP ar1 ⋆ _) mP)
    have hD := sep_mono (P' := MemDom dOut) (fun _ h => h.2)
      (by framecalc using hctxP : (WithDom (FmpzPolySlotCap outPtr Palg.length) dOut ⋆ _) mP)
    have hP1 := q_fmpzPolyUnaryCapPre_mono (m := mP) hExtAP (by framecalc using hD)
    have hA1 := q_unary_acb_ite_mono hExtAP (by framecalc using hP1 :
      ((if resPtr = algPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ _) mP)
    have hR1 := sep_mono (P' := BigRat.AtRat stP rPtr q) (fun _ h => q_bigRat_atRat_mono hExtAP h)
      (by framecalc using hA1 : (BigRat.AtRat st rPtr q ⋆ _) mP)
    exact (hK 0#64 stP mP h01 hwfP hExtAP).2 rfl (by framecalc using hR1)

private def MulRatLoopBase (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr : BitVec 64) (c0 allocR allocX : Nat) (ar ar1 : ArenaState) (Palg OutP : FmpzPoly)
    (q : Rat) (encX : AcbVal) (dPR dER dPX dEX dOut : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (stL : PoolState) : Mem 64 → Prop :=
  cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
  cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
  ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆
  WithDom (FmpzPolyAtCap stL outPtr OutP Palg.length) dOut ⋆
  FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
  (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
   else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
        WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R

private theorem q_mul_rat_loop_step_pack {stL stQ stM stD : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr rrPtr zwPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar1 : ArenaState} {Palg OutP : FmpzPoly} {q : Rat}
    {encX encL vMul : AcbVal} {vrr : ArbVal} {dPR dER dPX dEX dOut : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExtLQ : stL.Extends stQ) (hExtQM : stQ.Extends stM) (hExtMD : stM.Extends stD)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stD (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆
      ArbAt stM rrPtr vrr ⋆ AcbAt stM zwPtr encL ⋆ AcbAt stD (zwPtr + 80#64) vMul ⋆
      AcbSlot (zwPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap stD outPtr OutP Palg.length) dOut ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (ArbSlot rrPtr ⋆ AcbAt stD zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      MulRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
        c0 allocR allocX ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R stD) m := by
  have hExtLM := PoolState.Extends.trans hExtLQ hExtQM
  have hD0 := q_unary_loop_d0_pack (m := m) hExtLM hExtMD (by framecalc using hm)
  have hRrS := q_arbAt_to_slot_sep (by framecalc using hD0 : (ArbAt stM rrPtr vrr ⋆ _) m)
  have hR := sep_mono (P' := BigRat.AtRat stD rPtr q)
    (fun _ h => q_bigRat_atRat_mono (PoolState.Extends.trans hExtQM hExtMD) h)
    (by framecalc using hRrS : (BigRat.AtRat stQ rPtr q ⋆ _) m)
  unfold MulRatLoopBase; framecalc using hR

private theorem q_mul_rat_r0_step {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr rPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Palg : FmpzPoly} {zalg : CComplex} {q : Rat}
    {dRes dAlg : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hqNum0 : q.num = 0)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarUnaryDomPre st resPtr algPtr Palg zalg dRes dAlg ⋆ BigRat.AtRat st rPtr q ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr algPtr Palg Pr zalg (CComplex.cMul zalg (CReal.ofRat q, 0))
            dRes' dAlg ⋆ BigRat.AtRat st' rPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr algPtr Palg zalg dRes' dAlg ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_zero"
      (Arg.var ctxPtr, Arg.var resPtr, ()) fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have hzr0 : CComplex.cMul zalg (CReal.ofRat q, 0) = (0, 0) := by
    rw [q_rat_eq_zero_of_num_zero hqNum0]; unfold CComplex.cMul; dsimp only
    exact Prod.ext (by grind) (by grind)
  rw [hzr0] at hQ
  refine q_unary_const_call hZero hwfSt hwfAr (by framecalc using hm)
    (fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩)
  · subst h1
    have hr' := sep_mono (P' := BigRat.AtRat st' rPtr q) (fun _ h => q_bigRat_atRat_mono hExt' h)
      (by framecalc using hm' : (BigRat.AtRat st rPtr q ⋆ _) m')
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Pr
      (by framecalc using hr')
  · subst h0
    have hr' := sep_mono (P' := BigRat.AtRat st' rPtr q) (fun _ h => q_bigRat_atRat_mono hExt' h)
      (by framecalc using hm' : (BigRat.AtRat st rPtr q ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl
      (by framecalc using hr')

private def MulRatIterState (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr cOut : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar ar1 : ArenaState)
    (Palg Out0 : FmpzPoly) (q : Rat) (encX : AcbVal) (dPR dER dPX dEX dOut : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (k : Nat) (okI : BitVec 64) (mI : Mem 64) : Prop :=
  ∃ stI : PoolState, (okI = 0#64 ∨ okI = 1#64) ∧ stI.Wf ∧ st0.Extends stI ∧
    (okI = 1#64 → ∃ (wsI : List (BitVec 64)) (hwsIL : wsI.length = Palg.length),
      (∀ j, j < k → ∀ hj : j < Palg.length,
        BigInt.Denotes stI (wsI[j]'(by omega)) (Out0.getD j 0)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stI ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆ array64 cOut wsI ⋆
       FmpzPolyUnaryCapPre stI resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stI (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stI (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stI rPtr q ⋆ R) mI) ∧
    (okI = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stI ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dOut ⋆ FmpzPolyUnaryCapPre stI resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stI (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stI (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stI rPtr q ⋆ R) mI)

private theorem q_mul_rat_c2_monotone {stL st1 st4 : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr cOut : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar1 : ArenaState} {Palg : FmpzPoly} {q : Rat} {encX : AcbVal}
    {wsL : List (BitVec 64)} {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hExtL4 : stL.Extends st4) (hExt14 : st1.Extends st4)
    (hm : (BiPool.At poolPtr st4 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
      FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ MemDom ar.retired ⋆
      cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆ array64 cOut wsL ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st1 rPtr q ⋆ R) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar1 s0 c0 ⋆ MemDom ar.retired ⋆
      cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆ array64 cOut wsL ⋆
      FmpzPolyUnaryCapPre st4 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st4 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st4 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st4 rPtr q ⋆ R) m := by
  have hctx4 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hm :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st4 ⋆
     FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m)
  have hP4 := q_fmpzPolyUnaryCapPre_mono (m := m) hExtL4 (by framecalc using hctx4)
  have hA4 := q_unary_acb_ite_mono hExtL4 (by framecalc using hP4 :
    ((if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ _) m)
  have hR4 := sep_mono (P' := BigRat.AtRat st4 rPtr q) (fun _ h => q_bigRat_atRat_mono hExt14 h)
    (by framecalc using hA4 : (BigRat.AtRat st1 rPtr q ⋆ _) m)
  framecalc using hR4

theorem q_rat_pre_to_fail_parts {st : PoolState} {resPtr algPtr : BitVec 64}
    {allocR allocX : Nat} {Palg : FmpzPoly} {encX : AcbVal}
    {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ R) m) :
    (FmpzPolyUnaryCapFail st resPtr algPtr Palg allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = algPtr then emp else WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ R) m := by
  have hSP := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hm :
    (FmpzPolyUnaryCapPre st resPtr algPtr Palg allocR allocX dPR dPX ⋆ _) m)
  have hSE := q_unary_acb_to_slot (by framecalc using hSP :
    ((if resPtr = algPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ _) m)
  unfold FmpzPolyUnaryCapFail; framecalc using hSE

private theorem q_mul_rat_loop_ref_mono {stR stR2 : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar1 : ArenaState} {Palg OutP : FmpzPoly} {q : Rat}
    {encX : AcbVal} {dPR dER dPX dEX dOut : BitVec 64 → Prop} {P R : Mem 64 → Prop} {m : Mem 64}
    (hExt : stR.Extends stR2)
    (hm : (P ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stR2 (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆
      WithDom (FmpzPolyAtCap stR outPtr OutP Palg.length) dOut ⋆
      FmpzPolyUnaryCapPre stR2 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stR (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stR (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stR rPtr q ⋆ R) m) :
    (P ⋆ MulRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
      c0 allocR allocX ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R stR2) m := by
  have hM := q_unary_refine_post_mono (m := m) hExt (by framecalc using hm)
  have hR := sep_mono (P' := BigRat.AtRat stR2 rPtr q) (fun _ h => q_bigRat_atRat_mono hExt h)
    (by framecalc using hM : (BigRat.AtRat stR rPtr q ⋆ _) m)
  unfold MulRatLoopBase; framecalc using hR

private theorem q_mul_rat_loop_q0_pack {stL stQ : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr rrPtr zwPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar1 : ArenaState} {Palg OutP : FmpzPoly} {q : Rat}
    {encX encL : AcbVal} {dPR dER dPX dEX dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : stL.Extends stQ)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stQ (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆
      ArbSlot rrPtr ⋆ AcbAt stL zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      WithDom (FmpzPolyAtCap stL outPtr OutP Palg.length) dOut ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (ArbSlot rrPtr ⋆ AcbAt stQ zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      MulRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
        c0 allocR allocX ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R stQ) m := by
  have hM := q_unary_loop_post_mono (m := m) hExt (by framecalc using hm)
  have hZ := sep_mono (P' := AcbAt stQ zwPtr encL) (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using hM : (AcbAt stL zwPtr encL ⋆ _) m)
  unfold MulRatLoopBase; framecalc using hZ

private theorem q_mul_rat_loop_m0_pack {stL stQ stM : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr rrPtr zwPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar1 : ArenaState} {Palg OutP : FmpzPoly} {q : Rat}
    {encX encL : AcbVal} {vrr : ArbVal} {dPR dER dPX dEX dOut : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExtLQ : stL.Extends stQ) (hExtQM : stQ.Extends stM)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stM (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆
      ArbAt stM rrPtr vrr ⋆ AcbAt stM zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆
      AcbSlot (zwPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap stL outPtr OutP Palg.length) dOut ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (ArbSlot rrPtr ⋆ AcbAt stM zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      MulRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
        c0 allocR allocX ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R stM) m := by
  have hExtLM := PoolState.Extends.trans hExtLQ hExtQM
  have hRrS := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt stM rrPtr vrr ⋆ _) m)
  have hM := q_unary_loop_post_mono (m := m) hExtLM (by framecalc using hRrS)
  have hR := sep_mono (P' := BigRat.AtRat stM rPtr q) (fun _ h => q_bigRat_atRat_mono hExtQM h)
    (by framecalc using hM : (BigRat.AtRat stQ rPtr q ⋆ _) m)
  unfold MulRatLoopBase; framecalc using hR

private theorem q_mul_rat_dz0_prep {stL stQ stM stD : PoolState}
    {resPtr algPtr rPtr rrPtr : BitVec 64} {allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat}
    {encX : AcbVal} {vrr : ArbVal} {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hExtLQ : stL.Extends stQ) (hExtQM : stQ.Extends stM) (hExtMD : stM.Extends stD)
    (hm : (ArbAt stM rrPtr vrr ⋆ FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (ArbSlot rrPtr ⋆ FmpzPolyUnaryCapPre stD resPtr algPtr Palg allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = algPtr then emp else WithDom (AcbAt stD (algPtr + 24#64) encX) dEX) ⋆
      BigRat.AtRat stD rPtr q ⋆ R) m := by
  have hExtLD := PoolState.Extends.trans (PoolState.Extends.trans hExtLQ hExtQM) hExtMD
  have hRrS := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt stM rrPtr vrr ⋆ _) m)
  have hR := sep_mono (P' := BigRat.AtRat stD rPtr q)
    (fun _ h => q_bigRat_atRat_mono (PoolState.Extends.trans hExtQM hExtMD) h)
    (by framecalc using hRrS : (BigRat.AtRat stQ rPtr q ⋆ _) m)
  have hPD := q_fmpzPolyUnaryCapPre_mono (m := m) hExtLD (by framecalc using hR)
  have hAcbD := q_unary_acb_ite_mono hExtLD (by framecalc using hPD :
    ((if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ _) m)
  have hSlotE := q_unary_acb_to_slot (by framecalc using hAcbD :
    ((if resPtr = algPtr then WithDom (AcbAt stD (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stD (algPtr + 24#64) encX) dEX) ⋆ _) m)
  framecalc using hSlotE

private def MulRatPrimPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar ar1 : ArenaState)
    (Palg OutP : FmpzPoly) (q : Rat) (encX : AcbVal) (dPR dER dPX dEX dOut : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (okP : BitVec 64) (mP : Mem 64) : Prop :=
  ∃ stP : PoolState, (okP = 0#64 ∨ okP = 1#64) ∧ stP.Wf ∧ st0.Extends stP ∧
    (okP = 1#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stP outPtr OutP Palg.length) dOut ⋆
       FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R) mP) ∧
    (okP = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dOut ⋆ FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R) mP)

private def MulRatScrPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr : BitVec 64) (c0 u2 allocR allocX : Nat) (stP : PoolState) (ar ar1 : ArenaState)
    (Palg OutP : FmpzPoly) (zr : CComplex) (q : Rat) (encX : AcbVal)
    (dPR dER dPX dEX dOut : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okS : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ stS : PoolState, (okS = 0#64 ∨ okS = 1#64) ∧ stS.Wf ∧ stP.Extends stS ∧
    (okS = 1#64 → ∃ vRes : AcbVal, vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC OutP w = (0, 0) → w = zr) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stS (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆
       WithDom (FmpzPolyAtCap stS outPtr OutP Palg.length) dOut ⋆
       FmpzPolyUnaryCapPre stS resPtr algPtr Palg allocR allocX dPR dPX ⋆
       WithDom (AcbAt stS (resPtr + 24#64) vRes) dER ⋆
       (if resPtr = algPtr then emp else WithDom (AcbAt stS (algPtr + 24#64) encX) dEX) ⋆
       BigRat.AtRat stS rPtr q ⋆ R) mS) ∧
    (okS = 0#64 →
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stS (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆
       MemDom dOut ⋆ FmpzPolyUnaryCapFail stS resPtr algPtr Palg allocR allocX dPR dPX ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
       (if resPtr = algPtr then emp else WithDom (AcbAt stS (algPtr + 24#64) encX) dEX) ⋆
       BigRat.AtRat stS rPtr q ⋆ R) mS)

private def MulRatLoopExitPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr rrPtr zwPtr : BitVec 64) (c0 allocR allocX : Nat) (stP : PoolState) (ar ar1 : ArenaState)
    (Palg OutP : FmpzPoly) (zr : CComplex) (q : Rat) (encX : AcbVal)
    (dPR dER dPX dEX dOut : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okE : BitVec 64) (mE : Mem 64) : Prop :=
  ∃ stE : PoolState, (okE = 0#64 ∨ okE = 1#64) ∧ stE.Wf ∧ stP.Extends stE ∧
    (okE = 1#64 → ∃ vRes : AcbVal, vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC OutP w = (0, 0) → w = zr) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆
       ArbSlot rrPtr ⋆ AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       WithDom (FmpzPolyAtCap stE outPtr OutP Palg.length) dOut ⋆
       FmpzPolyUnaryCapPre stE resPtr algPtr Palg allocR allocX dPR dPX ⋆
       WithDom (AcbAt stE (resPtr + 24#64) vRes) dER ⋆
       (if resPtr = algPtr then emp else WithDom (AcbAt stE (algPtr + 24#64) encX) dEX) ⋆
       BigRat.AtRat stE rPtr q ⋆ R) mE) ∧
    (okE = 0#64 →
      (ArbSlot rrPtr ⋆ AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       MulRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
         c0 allocR allocX ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R stE) mE)

private theorem q_mul_rat_loop_exit_to_scr
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr rrPtr zwPtr
      okE : BitVec 64}
    {c0 allocR allocX : Nat} {stP : PoolState} {ar ar1 : ArenaState}
    {Palg OutP : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {mE : Mem 64}
    (hrrEq : rrPtr = s0) (hzwEq : zwPtr = s0 + 40#64)
    (hE : MulRatLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
      rrPtr zwPtr c0 allocR allocX stP ar ar1 Palg OutP zr q encX dPR dER dPX dEX dOut R okE mE) :
    MulRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
      c0 280 allocR allocX stP ar ar1 Palg OutP zr q encX dPR dER dPX dEX dOut R okE mE := by
  obtain ⟨stE, hokE01, hwfE, hExtPE, hE1, hE0⟩ := hE
  rcases hokE01 with rfl | rfl
  · have hmE0' := hE0 rfl; unfold MulRatLoopBase at hmE0'
    have hmE0 := q_rejoin_arb1_acb3 (m := mE) hrrEq hzwEq (by framecalc using hmE0')
    have hD := sep_mono (P' := MemDom dOut) (fun _ h => h.2)
      (by framecalc using hmE0 : (WithDom (FmpzPolyAtCap stE outPtr OutP Palg.length) dOut ⋆ _) mE)
    have hSE := q_rat_pre_to_fail_parts (m := mE) (by framecalc using hD)
    exact ⟨stE, Or.inl rfl, hwfE, hExtPE, fun h => absurd h (by decide),
      fun _ => by framecalc using hSE⟩
  · obtain ⟨vRes, hConR, hUniqR, hmE1⟩ := hE1 rfl
    have hmE1' := q_rejoin_arb1_acb3 (m := mE) hrrEq hzwEq (by framecalc using hmE1)
    exact ⟨stE, Or.inr rfl, hwfE, hExtPE,
      fun _ => ⟨vRes, hConR, hUniqR, by framecalc using hmE1'⟩, fun h => absurd h (by decide)⟩

private theorem q_mul_rat_scr_to_frame
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr okS : BitVec 64}
    {c0 u2 allocR allocX : Nat} {st stP : PoolState} {ar ar1 : ArenaState}
    {Palg OutP : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    (hu2 : u2 ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hExt0P : st.Extends stP) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hcov1 : ∀ j, (dOut j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j)
    (hOPNe : OutP ≠ []) (hOPRoot : evalZPolyC OutP zr = (0, 0))
    (hS : MulRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
      c0 u2 allocR allocX stP ar ar1 Palg OutP zr q encX dPR dER dPX dEX dOut R okS mS) :
    storeOk mS i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mS i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
      c0 allocR allocX st ar Palg zr encX dPR dER dPX dEX
      (fun s => BigRat.AtRat s rPtr q ⋆ R) okS
      (storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨stS, hokS01, hwfS, hExtPS, hS1, hS0⟩ := hS
  rcases hokS01 with rfl | rfl
  · have hmS0 := hS0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mS) hu2 hc0 hs0 hfit
      (by framecalc using hmS0)
    exact ⟨hok1, hok2, stS, ar1, Or.inl rfl, hwfS, PoolState.Extends.trans hExt0P hExtPS,
      hwfAr1, hExtAr1, fun h => absurd h (by decide),
      fun _ => ⟨dOut, hcov1, by dsimp only; framecalc using hmR⟩⟩
  · obtain ⟨vRes, hConR, hUniqR, hmS1⟩ := hS1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mS) hu2 hc0 hs0 hfit
      (by framecalc using hmS1)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hAtT := withDom_mono_pred (P' := FmpzPolyAt stS outPtr OutP)
      (fun _ h => fmpzPolyAtCap_to_at h)
      (by framecalc using hmR : (WithDom (FmpzPolyAtCap stS outPtr OutP Palg.length) dOut ⋆ _) mR0)
    have hEmp := q_memDom_false_intro hAtT
    exact ⟨stS, ar1, Or.inr rfl, hwfS, PoolState.Extends.trans hExt0P hExtPS,
      hwfAr1, hExtAr1, fun _ => ⟨OutP, vRes, dOut, fun _ => False, hOPNe, hOPRoot, hConR, hUniqR,
        fun j => by simp only [false_or]; exact hcov1 j, by dsimp only; framecalc using hEmp⟩,
      fun h => absurd h (by decide)⟩

private theorem q_mul_rat_dz0_cert {zalg : CComplex} {q : Rat} {OutP : FmpzPoly}
    {encL vMul vD : AcbVal} {vrr : ArbVal}
    (hConL : encL.contains zalg) (hConRr : vrr.contains (CReal.ofRat q))
    (hvMul : ∀ u r, encL.contains u → vrr.contains r → vMul.contains (u.1 * r, u.2 * r))
    (hvD : ∀ u, vMul.contains u → vD.contains (evalZPolyC (zPolyDeriv OutP) u))
    (hD0 : ¬ vD.contains (0, 0))
    (hOPRoot : evalZPolyC OutP (CComplex.cMul zalg (CReal.ofRat q, 0)) = (0, 0)) :
    vMul.contains (CComplex.cMul zalg (CReal.ofRat q, 0)) ∧
    (∀ w, vMul.contains w → evalZPolyC OutP w = (0, 0) →
      w = CComplex.cMul zalg (CReal.ofRat q, 0)) := by
  have hConR : vMul.contains (CComplex.cMul zalg (CReal.ofRat q, 0)) := by
    have h1 := hvMul zalg (CReal.ofRat q) hConL hConRr
    rwa [q_cComplex_mul_scale, ← q_cComplex_mul_rat_comm] at h1
  refine ⟨hConR, fun w hw hwr => ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex] at hwr
  exact qqbar_unique_root_of_any_deriv_encl
    (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
    hD0 w _ hw hConR hwr (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hOPRoot)

theorem q_mul_rat_qex_wrap {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr
    rPtr : BitVec 64} {c0 : Nat} {st : PoolState} {ar : ArenaState} {Palg : FmpzPoly}
    {zalg zr : CComplex} {q : Rat} {dRes dAlg : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {Q : Post [i64]}
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr algPtr Palg Pr zalg zr dRes' dAlg ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr algPtr Palg zalg dRes' dAlg ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → Q (0#64, ()) m')) :
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr algPtr Palg Pr zalg zr dRes' dAlg ⋆
          (BigRat.AtRat st' rPtr q ⋆ R)) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr algPtr Palg zalg dRes' dAlg ⋆
          (BigRat.AtRat st' rPtr q ⋆ R)) m' → Q (0#64, ()) m') :=
  fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
    ⟨fun h1 Pr hm' => by
      subst h1
      exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Pr
        (by framecalc using hm'),
     fun h0 hm' => by
      subst h0
      exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl
        (by framecalc using hm')⟩

private def MulRatCoeffInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar ar1 : ArenaState)
    (Palg Out0 : FmpzPoly) (q : Rat) (encX : AcbVal) (dPR dER dPX dEX dOut : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (okL iL : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ stL : PoolState, (okL = 0#64 ∨ okL = 1#64) ∧ stL.Wf ∧ st0.Extends stL ∧
    iL.toNat ≤ Palg.length ∧
    (okL = 1#64 → ∃ (cOut : BitVec 64) (wsL : List (BitVec 64)) (hwsLen : wsL.length = Palg.length),
      (∀ j, dOut j ↔ inRange outPtr 24 j ∨ inRange cOut (8 * Palg.length) j) ∧
      (∀ j, j < iL.toNat → ∀ hj : j < Palg.length,
        BigInt.Denotes stL (wsL[j]'(by omega)) (Out0.getD j 0)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆ array64 cOut wsL ⋆
       FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R) mL) ∧
    (okL = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dOut ⋆ FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R) mL)

private def MulRatCoeffAfter (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar ar1 : ArenaState)
    (Palg Out0 : FmpzPoly) (q : Rat) (encX : AcbVal) (dPR dER dPX dEX dOut : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (okL : BitVec 64) (mA : Mem 64) : Prop :=
  ∃ stA : PoolState, stA.Wf ∧ st0.Extends stA ∧
    (okL = 1#64 → ∃ (cOut : BitVec 64) (wsA : List (BitVec 64)), wsA.length = Palg.length ∧
      (∀ j, dOut j ↔ inRange outPtr 24 j ∨ inRange cOut (8 * Palg.length) j) ∧
      BigIntListDenotes stA wsA Out0 ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stA ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆ array64 cOut wsA ⋆
       FmpzPolyUnaryCapPre stA resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stA (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stA (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stA rPtr q ⋆ R) mA) ∧
    (okL = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stA ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dOut ⋆ FmpzPolyUnaryCapPre stA resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stA (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stA (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stA rPtr q ⋆ R) mA)

private theorem q_mul_rat_coeff_init_pack
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr ok0 : BitVec 64}
    {c0 allocR allocX : Nat} {st : PoolState} {ar ar1 : ArenaState}
    {Palg Out0 : FmpzPoly} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dOut : BitVec 64 → Prop} {POut R : Mem 64 → Prop} {m1 : Mem 64}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hwfSt : st.Wf) (hPxGe2 : 2 ≤ Palg.length)
    (hPxLenNat : (BitVec.ofNat 64 Palg.length).toNat = Palg.length)
    (hok001 : ok0 = 0#64 ∨ ok0 = 1#64) (hok0Nz : ok0 = 1#64 → outPtr ≠ 0#64)
    (hOutNz : outPtr ≠ 0#64 → ∃ ws : List (BitVec 64),
      ws.length = (if (BitVec.ofNat 64 Palg.length).toNat = 0 then 1
        else (BitVec.ofNat 64 Palg.length).toNat) ∧
      POut = WithDom (FmpzPolyBufAt outPtr 0 ws) dOut)
    (hOutDom : ∀ m', POut m' → MemDom dOut m')
    (hm1 : (FlintArenaAt arenaPtr ar1 ⋆ POut ⋆ cell64 ctxPtr polyPtr ⋆
      cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆ region s0 c0 ⋆
      MemDom ar.retired ⋆ FmpzPolyUnaryCapPre st resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st rPtr q ⋆ R) m1) :
    MulRatCoeffInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
      c0 allocR allocX st ar ar1 Palg Out0 q encX dPR dER dPX dEX dOut R ok0 0#64 m1 := by
  have hctx1 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hm1 :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m1)
  refine ⟨st, hok001, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, fun h1 => ?_, fun _ => ?_⟩
  · obtain ⟨ws0, hws0Len0, rfl⟩ := hOutNz (hok0Nz h1)
    have hws0Len : ws0.length = Palg.length := by
      rw [hPxLenNat] at hws0Len0; rw [hws0Len0]; split <;> omega
    obtain ⟨cOut, _, _, hdOut0, hflat⟩ := q_fmpzPolyBufAt_withDom_unpack
      (by framecalc using hctx1 : (WithDom (FmpzPolyBufAt outPtr 0 ws0) dOut ⋆ _) m1)
    refine ⟨cOut, ws0, hws0Len, fun j => by rw [hdOut0 j, hws0Len],
      fun _ h _ => by change _ < 0 at h; omega, ?_⟩
    rw [hws0Len] at hflat; framecalc using hflat
  · have hD := sep_mono (P' := MemDom dOut) hOutDom (by framecalc using hctx1 : (POut ⋆ _) m1)
    framecalc using hD

private theorem q_mul_rat_coeff_done_pack
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr okL iL : BitVec 64}
    {c0 allocR allocX : Nat} {st stL : PoolState} {ar ar1 : ArenaState}
    {Palg Out0 : FmpzPoly} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    (hOlen : Out0.length = Palg.length) (hiEq : iL.toNat = Palg.length)
    (hokL01 : okL = 0#64 ∨ okL = 1#64) (hwfL : stL.Wf) (hExt0L : st.Extends stL)
    (hL1 : okL = 1#64 → ∃ (cOut : BitVec 64) (wsL : List (BitVec 64))
      (hwsLen : wsL.length = Palg.length),
      (∀ j, dOut j ↔ inRange outPtr 24 j ∨ inRange cOut (8 * Palg.length) j) ∧
      (∀ j, j < iL.toNat → ∀ hj : j < Palg.length,
        BigInt.Denotes stL (wsL[j]'(by omega)) (Out0.getD j 0)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆ array64 cOut wsL ⋆
       FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R) mL)
    (hL0 : okL = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar1 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dOut ⋆ FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R) mL) :
    MulRatCoeffAfter ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr rPtr
      c0 allocR allocX st ar ar1 Palg Out0 q encX dPR dER dPX dEX dOut R okL mL := by
  rcases hokL01 with rfl | rfl
  · exact ⟨stL, hwfL, hExt0L, fun h => absurd h (by decide), fun _ => hL0 rfl⟩
  · obtain ⟨cOut, wsL, hwsLen, hdOut, hPref, hmL⟩ := hL1 rfl
    exact ⟨stL, hwfL, hExt0L, fun _ => ⟨cOut, wsL, hwsLen, hdOut,
      BigIntListDenotes.of_getElem (by omega) (fun j _ hj => by
        have hp := hPref j (by omega) (by omega)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hp), hmL⟩,
      fun h => absurd h (by decide)⟩

theorem qqbar_mul_rat_wp (Γ : Env)
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hArbSetQ : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec)
    (hAcbMulArb : Γ.Has "acb_mul_arb" acbMulArbFullSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarMulRatSpec xs m Q X → Func.wp Γ qqbar_mul_rat.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, algPtr, rPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Palg, zalg, q, dRes, dAlg, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_mul_rat, qqbar_mul_rat_body]
  obtain ⟨hn0, hd0, hdn0, hdd0, hmR0⟩ := q_bigRat_atRat_unpack (by framecalc using hm :
    (BigRat.AtRat st rPtr q ⋆ _) m)
  wp_unfold; refine ⟨hn0, loadVal_cell64 (by framecalc using hmR0), ?_⟩
  fbranch hnum0 hnumNz
  · exact q_mul_rat_r0_step hZero hwfSt hwfAr ((BigInt.Denotes.eq_one_iff hdn0).mp hnum0)
      (by framecalc using hm) hQ
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split (by framecalc using hm :
      (QqbarUnaryDomPre st resPtr algPtr Palg zalg dRes dAlg ⋆ _) m)
  have hrd0 := q_fmpzPolyUnaryCapPre_x_reads (m := m) (by framecalc using hmSp)
  have ⟨_, _, _, hPxNorm, _, _, hltX, _, _, hldLenX, _, _⟩ := hrd0
  have hPxGe2 : 2 ≤ Palg.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPxLenNat : (BitVec.ofNat 64 Palg.length).toNat = Palg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hDegBv : (BitVec.ofNat 64 Palg.length - 1#64).toNat = Palg.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; change 1 ≤ Palg.length; omega),
      hPxLenNat]; rfl
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hc0, hs0, hfit, huEnt⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at huEnt; dsimp only [ArenaState.clearRetired] at huEnt
    exact loadVal_cell64 (by framecalc using huEnt)
  refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hm),
    polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    poolPtr, q_qqbarCtxPtrs_load_pool (by framecalc using hm),
    arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm),
    BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 Palg.length, hldLenX, ?_⟩
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr)
    (by dsimp only [Arg.val]; omega) (by framecalc using huEnt)
    (fun outPtr ar1 dOut POut m1 hwfAr1 hExtAr1 hConsOut hOutNz hOutDom hm1 => ?_)
  have hcov1 : ∀ j, (dOut j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j := fun j => by
    simpa [ArenaState.Delta, ArenaState.clearRetired] using hConsOut j
  obtain ⟨Out0, OutP, hOlen, hOget, hONorm, hOPDef, hOPNe, hOPRoot⟩ :=
    q_mul_rat_poly_exists (q := q) hPxNorm hPxNe hPxEv
  let zr := CComplex.cMul zalg (CReal.ofRat q, 0)
  let REx : PoolState → Mem 64 → Prop := fun s => BigRat.AtRat s rPtr q ⋆ R
  let FPost := RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    c0 allocR allocX st ar Palg zr encX dPR dER dPX dEX REx
  let LBase := MulRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
    rPtr c0 allocR allocX ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R
  fjoin_vars (inv := fun ok0 mA => m1 = mA ∧ (ok0 = 0#64 ∨ ok0 = 1#64) ∧
    (ok0 = 1#64 → outPtr ≠ 0#64))
  rotate_left
  · fbranch houtNz hout0
    · exact hJ 1#64 m1 ⟨rfl, Or.inr rfl, fun _ => houtNz⟩
    · exact hJ 0#64 m1 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
  rintro ⟨rfl, hok001, hok0Nz⟩
  fwhile_vars (μ := fun _ iL => Palg.length - iL.toNat)
    (inv := fun okL iL mL => MulRatCoeffInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr
      outPtr rPtr c0 allocR allocX st ar ar1 Palg Out0 q encX dPR dER dPX dEX dOut R okL iL mL)
  rotate_left
  · exact hJ ok0 0#64 m1 (q_mul_rat_coeff_init_pack hc0 hs0 hfit hwfSt hPxGe2 hPxLenNat
      hok001 hok0Nz (by simpa [Arg.val] using hOutNz) hOutDom (by framecalc using hm1))
  rintro ⟨stL, hokL01, hwfL, hExt0L, hiLe, hL1, hL0⟩
  refine wp_join0 (fun mAfter => MulRatCoeffAfter ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
      algPtr outPtr rPtr c0 allocR allocX st ar ar1 Palg Out0 q encX dPR dER dPX dEX dOut R
      okL mAfter)
    (fun _ mAfter ⟨stA, hwfA, hExt0A, hA1, hA0⟩ => ?_)
    (fun _ hLoopExit => ?_)
  rotate_left
  · fbranch hiLt hiGe; rotate_left
    · exact hLoopExit mL (q_mul_rat_coeff_done_pack hOlen
        (by rw [hPxLenNat] at hiGe; omega) hokL01 hwfL hExt0L hL1 hL0)
    fbranch hokNz hokZ; rotate_left
    · exact hLoopExit mL ⟨stL, hwfL, hExt0L,
        fun h => absurd (hokZ.symm.trans h) (by decide), fun _ => hL0 hokZ⟩
    have hiLtN : iL.toNat < Palg.length := by rw [hPxLenNat] at hiLt; exact hiLt
    have hok1 : okL = 1#64 := hokL01.resolve_left hokNz
    obtain ⟨cOut, wsL, hwsLen, hdOut, hPref, hmL⟩ := hL1 hok1
    obtain ⟨cXL, wAi, hldCXL, hldAi, hdenAi⟩ := q_poly_coeff_load
      (q_fmpzPolyUnaryCapPre_x_reads (m := mL) (by framecalc using hmL)) hiLtN
    wp_unfold; refine ⟨cXL, hldCXL, wAi, hldAi, ?_⟩
    have hi1 : (iL + 1#64).toNat = iL.toNat + 1 := q_bv64_add1_toNat (by omega)
    let IPost := MulRatIterState ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
      rPtr cOut c0 allocR allocX stL ar ar1 Palg Out0 q encX dPR dER dPX dEX dOut R (iL.toNat + 1)
    fjoin_vars (inv := fun okI mI => IPost okI mI)
    · rintro ⟨stI, hokI01, hwfI, hExtLI, hI1, hI0⟩
      wp_unfold
      exact hBack okI (iL + 1#64) mI (by omega) ⟨stI, hokI01, hwfI,
        PoolState.Extends.trans hExt0L hExtLI, by omega,
        fun h1 => by
          obtain ⟨wsI, hwsIL, hPrefI, hmI⟩ := hI1 h1
          exact ⟨cOut, wsI, hwsIL, hdOut, fun j hj => hPrefI j (by omega), hmI⟩, hI0⟩
    have hIterExit := hJ
    fbranch hai0 haiNz
    · have haiZero : Palg.getD iL.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hdenAi).mp hai0
      obtain ⟨hokS, msL⟩ := store_array64 (i := iL.toNat) 1#64 (by omega)
        (by framecalc using hmL : (array64 cOut wsL ⋆ _) mL)
      wp_unfold; refine ⟨cOut, loadVal_cell64 (by framecalc using hmL),
        by rw [q_bv64_mul8]; exact hokS, ?_⟩
      rw [hok1]
      exact hIterExit 1#64 (storeMem mL i64 (cOut + iL * 8#64) 1#64)
        ⟨stL, Or.inr rfl, hwfL, PoolState.Extends.refl stL,
        fun _ => ⟨wsL.set iL.toNat 1#64, by simp [hwsLen], fun j hj hjL => by
          by_cases hje : j = iL.toNat
          · subst hje; simp only [List.getElem_set_self]
            rw [hOget iL.toNat hjL, haiZero, Int.zero_mul]; exact BigInt.Denotes.zero stL
          · rw [List.getElem_set_ne (Ne.symm hje)]; exact hPref j (by omega) hjL,
          by rw [show iL * 8#64 = BitVec.ofNat 64 (8 * iL.toNat) from q_bv64_mul8 iL]
             framecalc using msL⟩, fun h => absurd h (by decide)⟩
    obtain ⟨hnL, hdL, hdnL, hddL, hmRL⟩ := q_bigRat_atRat_unpack (by framecalc using hmL :
      (BigRat.AtRat stL rPtr q ⋆ _) mL)
    obtain ⟨_, _, _, huL⟩ := qqbarCtxPtrs_unpack (by framecalc using hmL :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar1 s0 c0 ⋆ _) mL)
    wp_unfold; refine ⟨hdL, loadVal_cell64 (by framecalc using hmRL), ?_⟩
    refine q_pow_bi_step hPowBi hwfL hddL (by framecalc using huL)
      (fun qi st1 mQ1 hwf1 hExtL1 hqi hmQ1 => ?_)
    have hRL1 := sep_mono (P' := BigRat.AtRat st1 rPtr q) (fun _ h => q_bigRat_atRat_mono hExtL1 h)
      (by framecalc using hmQ1 : (BigRat.AtRat stL rPtr q ⋆ _) mQ1)
    obtain ⟨hn1, _, hdn1, _, hmRQ1⟩ := q_bigRat_atRat_unpack (by framecalc using hRL1 :
      (BigRat.AtRat st1 rPtr q ⋆ _) mQ1)
    wp_unfold; refine ⟨hn1, loadVal_cell64 (by framecalc using hmRQ1), ?_⟩
    have hDegSub : (BitVec.ofNat 64 Palg.length - 1 - iL).toNat = Palg.length - 1 - iL.toNat := by
      rw [show (1 : BitVec 64) = 1#64 from rfl,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hDegBv]; omega), hDegBv]
    refine q_pow_bi_step hPowBi hwf1 hdn1 (by framecalc using hRL1)
      (fun pi st2 mQ2 hwf2 hExt12 hpi hmQ2 => ?_)
    rw [hDegSub] at hpi
    let CBase : PoolState → Mem 64 → Prop := fun s =>
      BiPool.At poolPtr s ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
      FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ MemDom ar.retired ⋆ cell64 outPtr cOut ⋆
      cell64 (outPtr + 8#64) 0#64 ⋆ cell64 (outPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆
      array64 cOut wsL ⋆ FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st1 rPtr q ⋆ R
    fjoin_vars (inv := fun c1 mC1 => ∃ st3 : PoolState, st3.Wf ∧ st2.Extends st3 ∧
      (c1 = 0#64 ∨ BigInt.Denotes st3 c1
        (polyIntPow (q.den : Int) iL.toNat * polyIntPow q.num (Palg.length - 1 - iL.toNat))) ∧
      CBase st3 mC1)
    rotate_left
    · fbranch hqi0 hqiNz
      · exact hJ 0#64 mQ2 ⟨st2, hwf2, PoolState.Extends.refl st2, Or.inl rfl,
          by dsimp only [CBase]; framecalc using hmQ2⟩
      fbranch hpi0 hpiNz
      · exact hJ 0#64 mQ2 ⟨st2, hwf2, PoolState.Extends.refl st2, Or.inl rfl,
          by dsimp only [CBase]; framecalc using hmQ2⟩
      wp_unfold; exact q_bi_mul_step hBiMul hwf2
        (BigInt.Denotes.mono hExt12 (hqi.resolve_left hqiNz)) (hpi.resolve_left hpiNz)
        (by framecalc using hmQ2) (fun c1 st3 mC1 hwf3 hExt23 hc1 hmC1 =>
          hJ c1 mC1 ⟨st3, hwf3, hExt23, hc1, by dsimp only [CBase]; framecalc using hmC1⟩)
    rintro ⟨st3, hwf3, hExt23, hc1, hmC1⟩
    have hExtL3 := PoolState.Extends.trans (PoolState.Extends.trans hExtL1 hExt12) hExt23
    fjoin_vars (inv := fun c2 mC2 => ∃ st4 : PoolState, st4.Wf ∧ st3.Extends st4 ∧
      (c2 = 0#64 ∨ BigInt.Denotes st4 c2 (Out0.getD iL.toNat 0)) ∧ CBase st4 mC2)
    rotate_left
    · fbranch hc10 hc1Nz
      · exact hJ 0#64 mC1 ⟨st3, hwf3, PoolState.Extends.refl st3, Or.inl rfl, hmC1⟩
      wp_unfold; exact q_bi_mul_step hBiMul hwf3 (BigInt.Denotes.mono hExtL3 hdenAi)
        (hc1.resolve_left hc1Nz) (by dsimp only [CBase] at hmC1; framecalc using hmC1)
        (fun c2 st4 mC2 hwf4 hExt34 hc2 hmC2 => hJ c2 mC2 ⟨st4, hwf4, hExt34,
          hc2.imp id (fun h => by rw [hOget iL.toNat hiLtN]; exact h),
          by dsimp only [CBase]; framecalc using hmC2⟩)
    rintro ⟨st4, hwf4, hExt34, hc2, hmC2⟩
    have hExtL4 := PoolState.Extends.trans hExtL3 hExt34
    have hExt14 := PoolState.Extends.trans (PoolState.Extends.trans hExt12 hExt23) hExt34
    have hR4 := q_mul_rat_c2_monotone (m := mC2) hc0 hs0 hfit hExtL4 hExt14
      (by dsimp only [CBase] at hmC2; framecalc using hmC2)
    fjoin_vars (inv := fun okC mC => IPost okC mC)
    · intro hC; wp_unfold; exact hIterExit okC mC hC
    have hC2Exit := hJ
    fbranch hc20 hc2Nz
    · have hD4 := q_buf_cells_to_memDom (m := mC2) hwsLen (by omega) hdOut (by framecalc using hR4)
      wp_unfold; exact hC2Exit 0#64 mC2 ⟨st4, Or.inl rfl, hwf4, hExtL4,
        fun h => absurd h (by decide), fun _ => by framecalc using hD4⟩
    have hc2D := hc2.resolve_left hc2Nz
    obtain ⟨hokS, ms4⟩ := store_array64 (i := iL.toNat) c2 (by omega)
      (by framecalc using hR4 : (array64 cOut wsL ⋆ _) mC2)
    wp_unfold; refine ⟨cOut, loadVal_cell64 (by framecalc using hR4),
      by rw [q_bv64_mul8]; exact hokS, ?_⟩
    rw [hok1]
    exact hC2Exit 1#64 (storeMem mC2 i64 (cOut + iL * 8#64) c2) ⟨st4, Or.inr rfl, hwf4, hExtL4,
      fun _ => ⟨wsL.set iL.toNat c2, by simp [hwsLen], fun j hj hjL => by
        by_cases hje : j = iL.toNat
        · subst hje; simp only [List.getElem_set_self]; exact hc2D
        · rw [List.getElem_set_ne (Ne.symm hje)]
          exact BigInt.Denotes.mono hExtL4 (hPref j (by omega) hjL),
        by rw [show iL * 8#64 = BitVec.ofNat 64 (8 * iL.toNat) from q_bv64_mul8 iL]
           framecalc using ms4⟩,
      fun h => absurd h (by decide)⟩
  fjoin_vars (inv := fun okP mP => MulRatPrimPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
    resPtr algPtr outPtr rPtr c0 allocR allocX st ar ar1 Palg OutP q encX dPR dER dPX dEX dOut R
    okP mP)
  rotate_left
  · fbranch hokANz hokA0; rotate_left
    · wp_unfold; rw [hokA0]
      exact hJ 0#64 mAfter ⟨stA, Or.inl rfl, hwfA, hExt0A, fun h => absurd h (by decide),
        fun _ => hA0 hokA0⟩
    have hokA1 : okL = 1#64 := hokL01.resolve_left hokANz
    obtain ⟨cOut, wsA, hwsLen, hdOut, hdenA, hmA⟩ := hA1 hokA1
    obtain ⟨hokLen, msLen⟩ := store_cell64 (BitVec.ofNat 64 Palg.length)
      (by framecalc using hmA : (cell64 (outPtr + 8#64) 0#64 ⋆ _) mAfter)
    wp_unfold; refine ⟨hokLen, ?_⟩
    generalize hmP0 : storeMem mAfter i64 (outPtr + 8#64) (BitVec.ofNat 64 Palg.length) =
      mP0 at msLen ⊢
    have hAtOut0 := q_fmpzPolyAtCap_withDom_pack (m := mP0) (hs := wsA) (tail := []) hONorm
      (by rw [hOlen]; exact hwsLen) (by simp [hwsLen]) (by omega) hdenA hdOut
      (by rw [List.append_nil, hOlen]; framecalc using msLen)
    refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hAtOut0), ?_⟩
    refine q_mul_rat_prim_step hPrim hwfA hwfAr1 hOlen (by framecalc using hAtOut0)
      (fun rcP stP mP _ hwfP hExtAP => ⟨fun h1P hmP => ?_, fun h0P hmP => ?_⟩)
    · subst h1P; rw [← hOPDef] at hmP
      exact hJ 1#64 mP ⟨stP, Or.inr rfl, hwfP, PoolState.Extends.trans hExt0A hExtAP,
        fun _ => hmP, fun h => absurd h (by decide)⟩
    · subst h0P; exact hJ 0#64 mP ⟨stP, Or.inl rfl, hwfP, PoolState.Extends.trans hExt0A hExtAP,
        fun h => absurd h (by decide), fun _ => hmP⟩
  rintro ⟨stP, hokP01, hwfP, hExt0P, hP1, hP0⟩
  fjoin_vars (inv := fun okF mF => FPost okF mF)
  · rintro ⟨stF, arF, hok01, hwfF, hExt0F, hwfArF, hExtArF, hOk1, hOk0⟩
    have hQEx := q_mul_rat_qex_wrap hQ
    fbranch hok0 hokNz
    · obtain ⟨dDead, hcov, hm0⟩ := hOk0 hok0
      obtain ⟨hokRel, hRet0⟩ := q_rat_frame_fail_release (zx := zalg) (zr := zr)
        hwfF hExt0F hwfAr hwfArF hExtArF hcov hPxNe hPxEv hConX hUniqX hdRes hdX hm0 hQEx
      wp_unfold; exact ⟨hokRel, hRet0⟩
    have hrc1 : okF = 1#64 := hok01.resolve_left hokNz
    obtain ⟨Pr, vRes, dSrc, dFrame, hPrNe, hPrEv, hConR, hUniqR, hcov, hm1⟩ := hOk1 hrc1
    fjoin_vars (inv := fun rc m' => Q (rc, ()) m')
    · intro hqf; wp_unfold; exact hqf
    wp_unfold
    refine q_unary_commit_step hCommit hwfF hwfArF hwfAr hExtArF hcov (by framecalc using hm1)
      (fun rcC arOut allocR' dPR' m1 _ => ⟨fun h1C hwfO hExtO hConsO hmC => ?_, fun h0C hmC => ?_⟩)
    · subst h1C; dsimp only; fbranch hcNz hc0; rotate_left
      · exact absurd hc0 (by decide)
      wp_unfold
      exact q_rat_tail_refine (RExtra := REx) hRefine hwfF hExt0F hwfO hExtO hConsO
        hPxNe hPxEv hConX hUniqX hPrNe hPrEv hConR hUniqR hdRes hdX
        (fun hE h => sep_mono (P' := BigRat.AtRat _ rPtr q)
          (fun _ hr => q_bigRat_atRat_mono hE hr) h)
        (by dsimp only [REx]; framecalc using hmC)
        (fun rc m' h => by wp_unfold; exact hJ rc m' h) hQEx
    · subst h0C; dsimp only; fbranch hcNz hc0
      · exact absurd hcNz (by decide)
      wp_unfold
      exact hJ 0#64 m1 (q_rat_frame_commit0_fail (RExtra := REx) (zx := zalg) (zr := zr)
        hwfF hExt0F hwfAr hPxNe hPxEv hConX hUniqX hdRes hdX
        (by dsimp only [REx]; framecalc using hmC) hQEx)
  have hFinalExit := hJ
  fbranch hokPNz hokP0; rotate_left
  · have hmP0 := hP0 hokP0
    have hSE := q_rat_pre_to_fail_parts (m := mP) (by framecalc using hmP0)
    wp_unfold; rw [hokP0]
    exact hFinalExit 0#64 mP ⟨stP, ar1, Or.inl rfl, hwfP, hExt0P, hwfAr1, hExtAr1,
      fun h => absurd h (by decide),
      fun _ => ⟨dOut, hcov1, by dsimp only [REx]; framecalc using hSE⟩⟩
  have hokP1 : okP = 1#64 := hokP01.resolve_left hokPNz
  have hmP1 := hP1 hokP1
  wp_unfold
  refine ⟨s0, q_qqbarCtxPtrs_load_scr (by framecalc using hmP1),
    BitVec.ofNat 64 c0, q_qqbarCtxPtrs_load_cap (by framecalc using hmP1), ?_⟩
  let RfS : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
    MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap stP outPtr OutP Palg.length) dOut ⋆
    FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
    (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
     else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
          WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R
  have hmArb0 : (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ RfS) mP := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    have h0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hmP1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar1 s0 c0 ⋆ _) mP)
    dsimp only [RfS]; framecalc using h0
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 40) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb0 (fun rrPtr u1 mS1 hu1 hmS1 hRrOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 240) hu1 hc0 hs0 hfit
    (by decide) hmS1 (fun zwPtr u2 mS2 hu2 hmS2 hZwOk => ?_)
  dsimp only [RfS] at hmS2
  fjoin_vars (inv := fun okS mS => MulRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    algPtr outPtr rPtr c0 u2 allocR allocX stP ar ar1 Palg OutP zr q encX dPR dER dPX dEX dOut R
    okS mS)
  · intro hS
    obtain ⟨hok1, hok2, hF⟩ := q_mul_rat_scr_to_frame hu2 hc0 hs0 hfit hExt0P hwfAr1 hExtAr1 hcov1
      hOPNe hOPRoot hS
    wp_unfold; exact ⟨hok1, hok2, hFinalExit okS _ hF⟩
  have hScrExit := hJ
  have hFailS2 : MulRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr outPtr
      rPtr c0 u2 allocR allocX stP ar ar1 Palg OutP zr q encX dPR dER dPX dEX dOut R 0#64 mS2 := by
    have hD := sep_mono (P' := MemDom dOut) (fun _ h => h.2)
      (by framecalc using hmS2 : (WithDom (FmpzPolyAtCap stP outPtr OutP Palg.length) dOut ⋆ _) mS2)
    have hSE := q_rat_pre_to_fail_parts (m := mS2) (by framecalc using hD)
    exact ⟨stP, Or.inl rfl, hwfP, PoolState.Extends.refl stP,
      fun h => absurd h (by decide), fun _ => by framecalc using hSE⟩
  fbranch hrrNz hrr0; rotate_left
  · exact hScrExit 0#64 mS2 hFailS2
  fbranch hzwNz hzw0; rotate_left
  · exact hScrExit 0#64 mS2 hFailS2
  obtain ⟨hrrEq0, hu1Eq⟩ := hRrOk hrrNz; obtain ⟨hzwEq0, hu2Eq⟩ := hZwOk hzwNz
  have hrrEq : rrPtr = s0 := by
    rw [hrrEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hzwEq : zwPtr = s0 + 40#64 := by rw [hzwEq0, hu1Eq]
  have hu2Val : u2 = 280 := by omega
  subst hu2Val
  have hCarve := q_carve_arb1_acb3 (m := mS2) hrrEq hzwEq (by framecalc using hmS2)
  wp_unfold; refine q_unary_acb_set_zx hAcbSet hwfP (by framecalc using hCarve) (fun mB hmB => ?_)
  obtain ⟨hc280, hs280, hfit280, hAcbB⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmB :
    (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆ _) mB)
  unfold AcbCtxPtrs at hAcbB
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, OutP, Palg.length, dOut, _, hwfP, by framecalc using hAcbB, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenOut, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hAcbB :
      (WithDom (FmpzPolyAtCap stP outPtr OutP Palg.length) dOut ⋆ _) mB))
  wp_unfold; refine ⟨BitVec.ofNat 64 OutP.length, hldLenOut, ?_⟩
  have hArbB := acbCtxPtrs_to_arbCtx hc280 hs280 hfit280
    (by unfold AcbCtxPtrs; framecalc using hAcbB :
      (AcbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 280) (c0 - 280) ⋆ _) mB)
  fjoin_vars (inv := fun okE precE mE => MulRatLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr
    s0 resPtr algPtr outPtr rPtr rrPtr zwPtr c0 allocR allocX stP ar ar1 Palg OutP zr q encX
    dPR dER dPX dEX dOut R okE mE)
  · intro hE; wp_unfold; exact hScrExit okE mE (q_mul_rat_loop_exit_to_scr hrrEq hzwEq hE)
  have hLoopExit := hJ
  fwhile_vars (μ := fun pr => 8192 - pr.toNat)
    (inv := fun pr mL => ∃ (stL : PoolState) (encL : AcbVal),
      stL.Wf ∧ stP.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
      encL.contains zalg ∧ (∀ w, encL.contains w → evalZPolyC Palg w = (0, 0) → w = zalg) ∧
      (ArbSlot rrPtr ⋆ AcbAt stL zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆
       AcbSlot (zwPtr + 160#64) ⋆ LBase stL) mL)
  rotate_left
  · exact hJ 128#64 mB ⟨stP, encX, hwfP, PoolState.Extends.refl stP, by decide, by decide,
      hConX, hUniqX, by dsimp only [LBase]; unfold MulRatLoopBase; framecalc using hArbB⟩
  rintro ⟨stL, encL, hwfL, hExtPL, hpr128, hprLe, hConL, hUniqL, hmL⟩
  fbranch hprOk hprDone; rotate_left
  · have hZ0S := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zwPtr encL ⋆ _) mL)
    wp_unfold; exact hLoopExit 0#64 pr mL ⟨stL, Or.inl rfl, hwfL, hExtPL,
      fun h => absurd h (by decide), fun _ => by framecalc using hZ0S⟩
  have hpr4096 : pr.toNat ≤ 4096 := hprOk
  refine wp_join0 (fun mRef => ∃ (stR : PoolState), stR.Wf ∧ stL.Extends stR ∧
      (ArbSlot rrPtr ⋆ AcbAt stR zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆
       AcbSlot (zwPtr + 160#64) ⋆ LBase stR) mRef)
    (fun _ mRef ⟨stR, hwfR, hExtLR, hmRef⟩ => by
      dsimp only [LBase] at hmRef; unfold MulRatLoopBase at hmRef
      wp_unfold
      refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL
        (by framecalc using hmRef)
        (fun rcR stR2 encR2 mR2 _ hwfR2 hExtR2 =>
          ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_, fun h0R hmR2 => ?_⟩)
      · subst h1R; dsimp only; fbranch hrf0 hrfNz
        · exact absurd hrf0 (by decide)
        have hM2 := q_mul_rat_loop_ref_mono (m := mR2)
          (P := ArbSlot rrPtr ⋆ AcbAt stR2 zwPtr encR2 ⋆ AcbSlot (zwPtr + 80#64) ⋆
            AcbSlot (zwPtr + 160#64)) hExtR2 (by framecalc using hmR2)
        have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
          rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        wp_unfold; exact hBack (pr * 2#64) mR2 (by omega) ⟨stR2, encR2, hwfR2,
          PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
          by omega, by omega, hConR2, hUniqR2, by dsimp only [LBase]; framecalc using hM2⟩
      · subst h0R; dsimp only; fbranch hrf0 hrfNz; rotate_left
        · exact absurd rfl hrfNz
        have hM2 := q_mul_rat_loop_ref_mono (m := mR2)
          (P := ArbSlot rrPtr ⋆ AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆
            AcbSlot (zwPtr + 160#64)) hExtR2 (by framecalc using hmR2)
        wp_unfold; exact hLoopExit 0#64 pr mR2 ⟨stR2, Or.inl rfl, hwfR2,
          PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
          fun h => absurd h (by decide), fun _ => by framecalc using hM2⟩)
    (fun _ hGoRef => ?_)
  dsimp only [LBase] at hmL; unfold MulRatLoopBase at hmL
  wp_unfold
  refine q_arb_set_fmpq_step hArbSetQ hwfL (by framecalc using hmL)
    (fun rcQ stQ vrr mQ _ hwfQ hExtLQ => ⟨fun h1Q hConRr hmQ => ?_, fun h0Q hmQ => ?_⟩)
  rotate_left
  · subst h0Q; dsimp only; fbranch hqNz hq0
    · exact absurd hqNz (by decide)
    have hZ := q_mul_rat_loop_q0_pack (m := mQ) hExtLQ (by framecalc using hmQ)
    wp_unfold; exact hGoRef mQ ⟨stQ, hwfQ, hExtLQ, hZ⟩
  subst h1Q; dsimp only; fbranch hqNz hq0; rotate_left
  · exact absurd hq0 (by decide)
  have hZ1 := sep_mono (P' := AcbAt stQ zwPtr encL) (fun _ h => q_acbAt_mono hExtLQ h)
    (by framecalc using hmQ : (AcbAt stL zwPtr encL ⋆ _) mQ)
  wp_unfold
  rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
  refine q_acb_mul_arb_step hAcbMulArb hwfQ (by framecalc using hZ1)
    (fun rcM stM vMul mM _ hwfM hExtQM => ⟨fun h1M hvMul hmM => ?_, fun h0M hmM => ?_⟩)
  rotate_left
  · subst h0M; dsimp only; fbranch hmNz hm0
    · exact absurd hmNz (by decide)
    have hR := q_mul_rat_loop_m0_pack (m := mM) hExtLQ hExtQM (by framecalc using hmM)
    wp_unfold; exact hGoRef mM ⟨stM, hwfM, PoolState.Extends.trans hExtLQ hExtQM, hR⟩
  subst h1M; dsimp only; fbranch hmNz hm0; rotate_left
  · exact absurd hm0 (by decide)
  have hExtLM := PoolState.Extends.trans hExtLQ hExtQM
  have hOutM := sep_mono (P' := WithDom (FmpzPolyAtCap stM outPtr OutP Palg.length) dOut)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLM h)
    (by framecalc using hmM : (WithDom (FmpzPolyAtCap stL outPtr OutP Palg.length) dOut ⋆ _) mM)
  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
  refine q_unary_eval_deriv_step hEvalD hwfM (by framecalc using hOutM)
    (fun rcD stD vD mD _ hwfD hExtMD => ⟨fun h1D hvD hmD => ?_, fun h0D hmD => ?_⟩)
  rotate_left
  · subst h0D; dsimp only; fbranch hdNz hd0
    · exact absurd hdNz (by decide)
    have hD0 := q_mul_rat_loop_step_pack (m := mD) hExtLQ hExtQM hExtMD (by framecalc using hmD)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, PoolState.Extends.trans hExtLM hExtMD, hD0⟩
  subst h1D; dsimp only; fbranch hdNz hd0; rotate_left
  · exact absurd hd0 (by decide)
  have hExtLD := PoolState.Extends.trans hExtLM hExtMD
  wp_unfold
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
  refine q_unary_acb_zero_step hAcbZero hwfD (by framecalc using hmD) (fun rcDZ hDZ0 hmDZ => ?_)
  have hZ2S := q_acbAt_to_slot_sep
    (by framecalc using hmDZ : (AcbAt stD (zwPtr + 160#64) vD ⋆ _) mD)
  fbranch hdz0 hdzNz
  · have hSlotE := q_mul_rat_dz0_prep (m := mD) hExtLQ hExtQM hExtMD (by framecalc using hZ2S)
    wp_unfold
    rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
    refine q_unary_acb_set_res hAcbSet hwfD (by framecalc using hSlotE) (fun m2 hm2 => ?_)
    have hZ0S := q_acbAt_to_slot_sep (by framecalc using hm2 : (AcbAt stM zwPtr encL ⋆ _) m2)
    have hZ1S := q_acbAt_to_slot_sep
      (by framecalc using hZ0S : (AcbAt stD (zwPtr + 80#64) vMul ⋆ _) m2)
    obtain ⟨hConR, hUniqR⟩ := q_mul_rat_dz0_cert hConL hConRr hvMul hvD (hDZ0 hdz0) hOPRoot
    wp_unfold; exact hLoopExit 1#64 pr m2 ⟨stD, Or.inr rfl, hwfD,
      PoolState.Extends.trans hExtPL hExtLD, fun _ => ⟨vMul, hConR, hUniqR,
        by framecalc using hZ1S⟩, fun h => absurd h (by decide)⟩
  · have hD0 := q_mul_rat_loop_step_pack (m := mD) hExtLQ hExtQM hExtMD (by framecalc using hZ2S)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, hExtLD, hD0⟩

/-! ## 61. `qqbar_add_rat_wp` -/

theorem q_add_rat_const_add_len {M : FmpzPoly} {c : Int}
    (hMnorm : zPolyIsNormal M) (hMge2 : 2 ≤ M.length) :
    (zPolyAdd M [c]).length = M.length := by
  have hAnorm : zPolyIsNormal (zPolyAdd M [c]) := (zPolyNormalise_idemp _).symm
  have hMne : M ≠ [] := fun h => by rw [h] at hMge2; simp at hMge2
  have hLastNz : (zPolyAdd M [c]).getD (M.length - 1) 0 ≠ 0 := by
    rw [zPolyAdd_getD, list_getD_eq_zero_of_le (by simp; omega : [c].length ≤ M.length - 1),
      Int.add_zero]
    exact zPolyIsNormal_last_ne_zero hMnorm hMne
  have hGe : M.length ≤ (zPolyAdd M [c]).length := by
    by_cases hlt : M.length ≤ (zPolyAdd M [c]).length
    · exact hlt
    · exact absurd (list_getD_eq_zero_of_le (by omega)) hLastNz
  have hLe : (zPolyAdd M [c]).length ≤ M.length := by
    by_cases hgt : (zPolyAdd M [c]).length ≤ M.length
    · exact hgt
    · have hne : zPolyAdd M [c] ≠ [] := fun h => by rw [h] at hgt; simp at hgt
      have hz : (zPolyAdd M [c]).getD ((zPolyAdd M [c]).length - 1) 0 = 0 := by
        rw [zPolyAdd_getD, list_getD_eq_zero_of_le (by omega : M.length ≤ _),
          list_getD_eq_zero_of_le (by simp; omega : [c].length ≤ _)]; rfl
      exact absurd hz (zPolyIsNormal_last_ne_zero hAnorm hne)
  omega

theorem q_add_rat_horner_mul_step {Palg Acc : FmpzPoly} {q : Rat} {k : Nat}
    (hAccNorm : zPolyIsNormal Acc) (hAccLen : Acc.length = Palg.length - k)
    (hkPos : 1 ≤ k) (hkLt : k < Palg.length)
    (hEval : ∀ u : CComplex,
      evalZPolyComplex Acc (CComplex.cAdd u (CReal.ofRat q, 0)) =
        CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - k) *
          evalZPolyComplex (Palg.drop k) u) :
    let Lin : FmpzPoly := [-q.num, (q.den : Int)]
    let M := zPolyMul Acc Lin
    zPolyIsNormal M ∧ M.length = Palg.length - (k - 1) ∧ 2 ≤ M.length ∧
      ∀ u : CComplex,
        evalZPolyComplex M (CComplex.cAdd u (CReal.ofRat q, 0)) =
          CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - (k - 1)) *
            (u * evalZPolyComplex (Palg.drop k) u) := by
  dsimp only
  have hqDenNe : (q.den : Int) ≠ 0 := by have := q.den_nz; omega
  have hLinNorm : zPolyIsNormal [-q.num, (q.den : Int)] :=
    zPolyIsNormal_of_last_ne_zero (Or.inr (by simpa using hqDenNe))
  have hAccNe : Acc ≠ [] := fun h => by rw [h] at hAccLen; simp at hAccLen; omega
  have hLen := (zPolyMul_lead_length hAccNorm hLinNorm hAccNe (fun h => by cases h)).1
  have hMnorm : zPolyIsNormal (zPolyMul Acc [-q.num, (q.den : Int)]) :=
    (zPolyNormalise_idemp _).symm
  refine ⟨hMnorm, by simp at hLen; omega, by simp at hLen; omega, fun u => ?_⟩
  rw [evalZPolyComplex_mul, hEval u]
  have hLinEv := qqbar_add_rat_horner_step (p := q.num) (q := (q.den : Int)) hqDenNe u
  dsimp only at hLinEv; rw [q_rat_num_div_den] at hLinEv
  change (CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - k) *
      evalZPolyComplex (Palg.drop k) u) *
      evalZPolyComplex [-q.num, (q.den : Int)] (u + (CReal.ofRat q, 0)) = _
  rw [hLinEv]
  have hexp : Palg.length - 1 - (k - 1) = (Palg.length - 1 - k) + 1 := by omega
  rw [hexp]
  have hpow : CComplex.ofRat ((q.den : Int) : Rat) ^ ((Palg.length - 1 - k) + 1) =
      CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - k) *
      CComplex.ofRat ((q.den : Int) : Rat) := by
    change CComplex.cPow _ _ = _
    rw [CComplex.cPow_add]
    change _ * (CComplex.ofRat ((q.den : Int) : Rat) * (1 : CComplex)) = _
    grind
  rw [hpow]; grind

theorem q_add_rat_horner_drop_step {Palg M : FmpzPoly} {q : Rat} {k : Nat}
    (hk : k < Palg.length)
    (hEvM : ∀ u : CComplex,
      evalZPolyComplex M (CComplex.cAdd u (CReal.ofRat q, 0)) =
        CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - k) *
          (u * evalZPolyComplex (Palg.drop (k + 1)) u)) :
    let c := Palg.getD k 0 * polyIntPow (q.den : Int) (Palg.length - 1 - k)
    (∀ u : CComplex,
      evalZPolyComplex (zPolyAdd M [c]) (CComplex.cAdd u (CReal.ofRat q, 0)) =
        CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - k) *
          evalZPolyComplex (Palg.drop k) u) ∧
    (Palg.getD k 0 = 0 → ∀ u : CComplex,
      evalZPolyComplex M (CComplex.cAdd u (CReal.ofRat q, 0)) =
        CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - k) *
          evalZPolyComplex (Palg.drop k) u) := by
  have hdrop : Palg.drop k = Palg.getD k 0 :: Palg.drop (k + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.drop_eq_getElem_cons hk]
  have hpowC : ∀ (n : Nat),
      CComplex.ofRat ((polyIntPow (q.den : Int) n : Int) : Rat) =
        CComplex.ofRat ((q.den : Int) : Rat) ^ n := fun n => by
    induction n with
    | zero => rfl
    | succ t iht => simp only [polyIntPow, Rat.intCast_mul, CComplex.ofRat_mul_grind, iht]; rfl
  refine ⟨fun u => ?_, fun h0 u => ?_⟩
  · rw [evalZPolyComplex_add, hEvM u, hdrop]
    change _ + (CComplex.ofRat (((Palg.getD k 0 * polyIntPow (q.den : Int)
        (Palg.length - 1 - k) : Int) : Rat)) + _ * (0 : CComplex)) =
      _ * (CComplex.ofRat ((Palg.getD k 0 : Int) : Rat) +
        u * evalZPolyComplex (Palg.drop (k + 1)) u)
    rw [Rat.intCast_mul, CComplex.ofRat_mul_grind, hpowC]; grind
  · rw [hEvM u, hdrop, h0]
    change _ = _ * (CComplex.ofRat ((0 : Int) : Rat) + u * evalZPolyComplex (Palg.drop (k + 1)) u)
    have hz : CComplex.ofRat ((0 : Int) : Rat) = (0 : CComplex) := rfl
    rw [hz]; grind

theorem q_bi_neg_step {rs : List Ty} {Γ : Env}
    {poolPtr aH : BitVec 64} {st : PoolState} {za : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec) (hwf : st.Wf) (hA : BigInt.Denotes st aH za)
    (hm : (BiPool.At poolPtr st ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res (-za)) →
      (BiPool.At poolPtr st' ⋆ R) m' → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
      (Arg.var poolPtr, Arg.var aH, ()) k) m := by
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  exact ⟨st, za, R, hwf, hA, hm, fun res st' m' hwf' hExt hres hm' =>
    hK res st' m' hwf' hExt hres hm'⟩

theorem q_acb_set_fmpq_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr dstPtr rPtr : BitVec 64} {scrCap : Nat} {st : PoolState} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {precArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSetQ : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
      BigRat.AtRat st rPtr q ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vq : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vq.contains (CReal.ofRat q, 0) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' dstPtr vq ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_set_fmpq"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var rPtr, precArg, ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, q, R, hwf, hc, hs, hfit, by framecalc using hAcb,
    fun rc st' vq m' h01 hwf' hExt => ⟨fun h1 hc' _ hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vq m' h01 hwf' hExt).1 rfl hc' (by framecalc using hArb)
  · subst h0
    have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vq m' h01 hwf' hExt).2 rfl (by framecalc using hArb)

theorem q_acb_bin_disj_step {rs : List Ty} {Γ : Env} {sym : Sym}
    {P : CComplex → CComplex → Prop} {f : CComplex → CComplex → CComplex}
    {arbPtr poolPtr scrPtr dstPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {precArg : Arg Val i64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has sym (acbBinaryFullSpec P f)) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
      AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ u v, vx.contains u → vy.contains v → P u v → vres.contains (f u v)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' dstPtr vres ⋆
          AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
          AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) sym
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var xPtr, Arg.var yPtr, precArg, ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec (hOp.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, hwf, hc, hs, hfit, by framecalc using hAcb,
    fun rc st' vres m' h01 hwf' hExt => ⟨fun h1 hc' hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vres m' h01 hwf' hExt).1 rfl hc' (by framecalc using hArb)
  · subst h0
    have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vres m' h01 hwf' hExt).2 rfl (by framecalc using hArb)

theorem q_fmpz_poly_bin_inplaceL_step {rs : List Ty} {Γ : Env} {sym : Sym}
    {op : FmpzPoly → FmpzPoly → FmpzPoly}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr bPtr : BitVec 64}
    {c0 allocR allocB : Nat} {st : PoolState} {ar : ArenaState} {A B : FmpzPoly}
    {dR dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has sym (show Spec [i64, i64, i64, i64] [i64] from
      fun (cPtr, rPtr, aPtr, bP, ()) m Q _ =>
      ∃ (pP aP : BitVec 64) (s : PoolState) (ar0 : ArenaState) (PA PB : FmpzPoly)
        (al alA alB : Nat) (d0 dA dB0 : BitVec 64 → Prop) (R0 : Mem 64 → Prop),
        s.Wf ∧ ar0.Wf ∧
        (FlintPolyCtxPtrs cPtr pP aP s ar0 ⋆
          FmpzPolyBinCapPre s rPtr aPtr bP PA PB al alA alB d0 dA dB0 ⋆ R0) m ∧
        ∀ (rc : BitVec 64) (s' : PoolState) (ar' : ArenaState) (al' : Nat)
          (d' : BitVec 64 → Prop) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → s'.Wf → s.Extends s' →
          ar'.Wf → ar0.Extends ar' → ar0.Conserves ar' d0 d' →
          ((if sym = "fmpz_poly_mul" then (zPolyMul PA PB).length
            else max PA.length PB.length) ≤ al → ar' = ar0 ∧ d' = d0 ∧ al' = al) →
          (rc = 1#64 → (FlintPolyCtxPtrs cPtr pP aP s' ar' ⋆
            FmpzPolyBinCapPost s' rPtr aPtr bP PA PB (op PA PB) al' alA alB d' dA dB0 ⋆ R0) m' →
              Q (1#64, ()) m') ∧
          (rc = 0#64 → (FlintPolyCtxPtrs cPtr pP aP s' ar' ⋆
            FmpzPolyBinCapFail s' rPtr aPtr bP PA PB al' alA alB d' dA dB0 ⋆ R0) m' →
              Q (0#64, ()) m')))
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hNoRe : (if sym = "fmpz_poly_mul" then (zPolyMul A B).length
      else max A.length B.length) ≤ allocR)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolyAtCap st resPtr A allocR) dR ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
        WithDom (FmpzPolyAtCap st' resPtr (op A B) allocR) dR ⋆
        WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
        WithDom (FmpzPolySlotCap resPtr allocR) dR ⋆
        WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) sym
      (Arg.var polyPtr, Arg.var resPtr, Arg.var resPtr, Arg.var bPtr, ()) k) m := by
  have hne : resPtr ≠ bPtr := fun heq => by
    subst heq
    obtain ⟨c1, _, _, _, _, _, _, _, hu1⟩ := fmpzPolyAtCap_unpack (withDom_elim
      (by framecalc using hm : (WithDom (FmpzPolyAtCap st resPtr A allocR) dR ⋆ _) m))
    obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack (withDom_elim
      (by framecalc using hu1 : (WithDom (FmpzPolyAtCap st resPtr B allocB) dB ⋆ _) m))
    exact cell64_sep_ne (by framecalc using hu2 : (cell64 resPtr c1 ⋆ cell64 resPtr c2 ⋆ _) m) rfl
  obtain ⟨hc0, hs0, hfit, hPoly⟩ := qqbarCtxPtrs_to_polyCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocR, allocR, allocB, dR, dR, dB, _,
    hwf, hwfAr, by unfold FmpzPolyBinCapPre; simp only [hne, ↓reduceIte]; framecalc using hPoly,
    fun rc st' ar' al' d' m' h01 hwf' hExt' _ _ _ hNR => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; obtain ⟨hArE, hDE, hAlE⟩ := hNR hNoRe; rw [hArE, hDE, hAlE] at hm'
    unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
    have hctx' := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hctx')
  · subst h0; obtain ⟨hArE, hDE, hAlE⟩ := hNR hNoRe; rw [hArE, hDE, hAlE] at hm'
    unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
    have hctx' := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (by framecalc using hm' :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hctx')

theorem q_add_rat_r0_step {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr rPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Palg : FmpzPoly} {zalg : CComplex} {q : Rat}
    {dRes dAlg : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hqNum0 : q.num = 0)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarUnaryDomPre st resPtr algPtr Palg zalg dRes dAlg ⋆ BigRat.AtRat st rPtr q ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr algPtr Palg Pr zalg (CComplex.cAdd zalg (CReal.ofRat q, 0))
            dRes' dAlg ⋆ BigRat.AtRat st' rPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr algPtr Palg zalg dRes' dAlg ⋆
          BigRat.AtRat st' rPtr q ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_set"
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var algPtr, ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have hzr0 : CComplex.cAdd zalg (CReal.ofRat q, 0) = zalg := by
    rw [q_rat_eq_zero_of_num_zero hqNum0]; unfold CComplex.cAdd; dsimp only
    exact Prod.ext (by grind) (by grind)
  rw [hzr0] at hQ
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Palg, zalg, dRes, dAlg,
    BigRat.AtRat st rPtr q ⋆ R, hwfSt, hwfAr, by framecalc using hm,
    fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hr' := sep_mono (P' := BigRat.AtRat st' rPtr q) (fun _ h => q_bigRat_atRat_mono hExt' h)
      (by framecalc using hm' : (BigRat.AtRat st rPtr q ⋆ _) m')
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Palg
      (by framecalc using hr')
  · subst h0
    have hr' := sep_mono (P' := BigRat.AtRat st' rPtr q) (fun _ h => q_bigRat_atRat_mono hExt' h)
      (by framecalc using hm' : (BigRat.AtRat st rPtr q ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl
      (by framecalc using hr')

theorem q_term_cells_to_memDom {termPtr cTerm ltW wT : BitVec 64}
    {dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hdTerm : ∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cTerm 8 j)
    (hm : (cell64 termPtr cTerm ⋆ cell64 (termPtr + 8#64) ltW ⋆
      cell64 (termPtr + 16#64) 1#64 ⋆ cell64 cTerm wT ⋆ R) m) :
    (MemDom dTerm ⋆ R) m := by
  have h0 : ((cell64 termPtr cTerm ⋆ cell64 (termPtr + 8#64) ltW ⋆
      cell64 (termPtr + 16#64) 1#64 ⋆ cell64 cTerm wT) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ?_, hm2⟩
  obtain ⟨mH, mC, rfl, _, hH, hC⟩ := sep_iff.mp (by framecalc using hm1 :
    ((cell64 termPtr cTerm ⋆ cell64 (termPtr + 8#64) ltW ⋆
      cell64 (termPtr + 16#64) 1#64) ⋆ cell64 cTerm wT) m1)
  have hHreg : region termPtr 24 mH := by
    have h3 : array64 termPtr [cTerm, ltW, 1#64] mH := by unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  intro j; rw [hdTerm j, union_eq, mem_union_iff,
    region_to_memDom (by decide) hHreg j, region_to_memDom (by decide) (cell64_to_region hC) j]

theorem q_eval_deriv_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr dstPtr tmpPtr zPtr : BitVec 64} {scrCap allocT : Nat}
    {st : PoolState} {P : FmpzPoly} {dT : BitVec 64 → Prop} {vRes : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {wpArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
      WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ AcbAt st zPtr vRes ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vD : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ u, vRes.contains u → vD.contains (evalZPolyC (zPolyDeriv P) u)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' dstPtr vD ⋆
          WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT ⋆ AcbAt st' zPtr vRes ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot dstPtr ⋆
          WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT ⋆ AcbAt st' zPtr vRes ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var tmpPtr, Arg.var zPtr, wpArg, ()) k) m := by
  refine wp_call_spec hEvalD ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, P, allocT, dT, vRes, R, hwf, by framecalc using hm,
    fun rc st' vD m' h01 hwf' hExt => ⟨fun h1 hc hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; exact (hK 1#64 st' vD m' h01 hwf' hExt).1 rfl hc (by framecalc using hm')
  · subst h0; exact (hK 0#64 st' vD m' h01 hwf' hExt).2 rfl (by framecalc using hm')

/-! ## 2. Fn 71 `qqbar_abs_wp` -/

private def AbsRealPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64)
    (c0 : Nat) (st0 : PoolState) (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex)
    (dRes dX : BitVec 64 → Prop) (R : Mem 64 → Prop) (okE negE : BitVec 64) (mE : Mem 64) : Prop :=
  ∃ (stE : PoolState) (used : Nat),
    used ≤ c0 ∧ (okE = 0#64 ∨ okE = 1#64) ∧ (negE = 0#64 ∨ negE = 1#64) ∧
    stE.Wf ∧ st0.Extends stE ∧ (okE = 1#64 → if negE = 0#64 then 0 ≤ zx.1 else zx.1 ≤ 0) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar
      (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆
     QqbarUnaryDomPre stE resPtr xPtr Px zx dRes dX ⋆ R) mE

private theorem q_abs_real_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 allocR allocX : Nat} {st0 stL : PoolState} {ar : ArenaState} {Px : FmpzPoly}
    {zx : CComplex} {encX : AcbVal} {dRes dX dPR dER dPX dEX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {okE negE : BitVec 64} {mL : Mem 64}
    (hle : 80 ≤ c0) (hok : okE = 0#64 ∨ okE = 1#64) (hneg : negE = 0#64 ∨ negE = 1#64)
    (hwfL : stL.Wf) (hExtL : st0.Extends stL)
    (hsgn : okE = 1#64 → if negE = 0#64 then 0 ≤ zx.1 else zx.1 ≤ 0)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ k, dRes k ↔ dPR k ∨ dER k) (hdX : resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hmL : (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆ region s0 80 ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st0 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st0 (xPtr + 24#64) encX) dEX) ⋆ R) mL) :
    AbsRealPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 st0 ar Px zx dRes dX R
      okE negE mL := by
  have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hmL :
    (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆ _)) mL)
  refine ⟨stL, 80, hle, hok, hneg, hwfL, hExtL, hsgn, ?_⟩
  unfold FmpzPolyUnaryCapPre at hctx; unfold QqbarUnaryDomPre
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hctx ⊢
    have hEm := sep_mono (P' := WithDom (AcbAt stL (resPtr + 24#64) encX) dER)
      (fun _ h => ⟨q_acbAt_mono hExtL h.1, h.2⟩)
      (by framecalc using hctx : (WithDom (AcbAt st0 (resPtr + 24#64) encX) dER ⋆ _) mL)
    have hIso := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX (by framecalc using hEm :
      (WithDom (FmpzPolyAtCap stL resPtr Px allocR) dPR ⋆
       WithDom (AcbAt stL (resPtr + 24#64) encX) dER ⋆ _) mL)
    rw [withDom_congr (fun k => (hdRes k).symm)] at hIso; framecalc using hIso
  · simp only [heq, ↓reduceIte] at hctx ⊢
    have hEm := sep_mono (P' := WithDom (AcbAt stL (xPtr + 24#64) encX) dEX)
      (fun _ h => ⟨q_acbAt_mono hExtL h.1, h.2⟩)
      (by framecalc using hctx : (WithDom (AcbAt st0 (xPtr + 24#64) encX) dEX ⋆ _) mL)
    have hS := qqbarSlot_withDom_pack (by framecalc using hEm :
      (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) mL)
    rw [withDom_congr (fun k => (hdRes k).symm)] at hS
    have hIso := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX (by framecalc using hS :
      (WithDom (FmpzPolyAtCap stL xPtr Px allocX) dPX ⋆
       WithDom (AcbAt stL (xPtr + 24#64) encX) dEX ⋆ _) mL)
    rw [withDom_congr (fun k => (hdX heq k).symm)] at hIso; framecalc using hIso

theorem qqbar_abs_wp (Γ : Env)
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hArbZero : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hArbNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hNeg : Γ.Has "qqbar_neg" qqbarNegFullSpec) (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hAbs2 : Γ.Has "qqbar_abs2" qqbarAbs2FullSpec) (hSqrt : Γ.Has "qqbar_sqrt" qqbarSqrtFullSpec) :
    ∀ xs m Q X, qqbarAbsFullSpec xs m Q X → Func.wp Γ qqbar_abs.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only at hQ; dsimp only [Func.wp, qqbar_abs, qqbar_abs_body]
  obtain ⟨Rx, hmIx⟩ := q_qqbarUnaryDom_x_iso (by framecalc using hm :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rcZ h01Z hZ1 => ?_⟩
  dsimp only; fbranch hzNz hz0
  · have hzx0 : zx = (0, 0) := hZ1 (h01Z.resolve_left hzNz)
    have habs0 : ((cSqrt (zx.1 * zx.1 + zx.2 * zx.2), 0) : CComplex) = (0, 0) := by
      rw [hzx0]; dsimp only; rw [show (0 : CReal) * 0 + 0 * 0 = 0 by grind]
      exact Prod.ext (CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
        (by rw [cSqrt_mul_self (CReal.le_refl 0)]; grind)) rfl
    exact q_unary_const_call hZero hwfSt hwfAr hm (by simpa only [habs0] using hQ)
  obtain ⟨d0, RF, hmIso0, hRepack⟩ : ∃ (d0 : BitVec 64 → Prop) (RF : Mem 64 → Prop),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
        WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ RF) m ∧
      (∀ (s : PoolState) (m' : Mem 64),
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s ar s0 c0 ⋆
          WithDom (QqbarIsoAt s xPtr Px zx) d0 ⋆ RF) m' →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s ar s0 c0 ⋆
          QqbarUnaryDomPre s resPtr xPtr Px zx dRes dX ⋆ R) m') := by
    unfold QqbarUnaryDomPre at hm ⊢
    by_cases heq : resPtr = xPtr
    · subst heq; simp only [↓reduceIte] at hm ⊢
      exact ⟨dRes, R, by framecalc using hm, fun s m' h => by framecalc using h⟩
    · simp only [heq, ↓reduceIte] at hm ⊢
      exact ⟨dX, WithDom (QqbarSlot resPtr) dRes ⋆ R, by framecalc using hm,
        fun s m' h => by framecalc using h⟩
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, d0, RF, hwfSt, hwfAr,
    hmIso0, fun rcR st1 m1 h01R hwf1 hExt01 hIm0 hm1 => ?_⟩
  have hm1U := hRepack st1 m1 hm1; dsimp only; fbranch hrNz hr0
  · have hzxIm0 : zx.2 = 0 := hIm0 (h01R.resolve_left hrNz)
    obtain ⟨hc0, hs0, hfit, _⟩ := qqbarCtxPtrs_unpack (by framecalc using hm1U :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆ _) m1)
    have hAc1 := qqbarCtxPtrs_to_arbCtx (by framecalc using hm1U :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆ _) m1)
    wp_unfold; refine ⟨arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm1U),
      s0, arbCtxPtrs_load_scr hAc1, BitVec.ofNat 64 c0, arbCtxPtrs_load_cap hAc1, ?_⟩
    obtain ⟨_, _, _, hAcb1⟩ := arbCtxPtrs_to_acbCtx hAc1; unfold AcbCtxPtrs at hAcb1
    refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, s0, c0, _, hc0, hs0, hfit, by framecalc using hAcb1, fun zxPtr m2 hres => ?_⟩
    dsimp only
    let AP := AbsRealPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
      c0 st1 ar Px zx dRes dX R
    fjoin_vars (inv := fun okE negE mE => AP okE negE mE)
    rotate_left
    · have hOut := hJ
      rcases hres with ⟨hzx0, hm2⟩ | ⟨hzxEq, hzxNz, hle80, hm2⟩
      · subst hzx0; fbranch h0 h0'; · exact absurd rfl h0
        have hm2A := acbCtxPtrs_to_arbCtx (m := m2) hc0 hs0 hfit
          (by unfold AcbCtxPtrs; framecalc using hm2)
        have hm2C := qqbarCtxPtrs_of_arbCtx (by framecalc using hm2A :
          (ArbCtxPtrs arbPtr poolPtr st1 s0 c0 ⋆ _) m2)
        exact hOut 0#64 0#64 m2 ⟨st1, 0, Nat.zero_le _, Or.inl rfl, Or.inl rfl, hwf1,
          PoolState.Extends.refl _, fun h => absurd h (by decide), by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
            framecalc using hm2C⟩
      subst zxPtr; fbranch hnz h0'; rotate_left; · exact absurd h0' hzxNz
      have hal80 : ((if BitVec.toNat (80 : BitVec 64) = 0 then 8
          else BitVec.toNat (80 : BitVec 64)) + 7) / 8 * 8 = 80 := by decide
      rw [hal80] at hle80 hm2
      obtain ⟨hc80, hs80, hfit80⟩ := arbCtxPtrs_sub_bounds hc0 hs0 hfit hle80
      have hm2A := acbCtxPtrs_to_arbCtx (m := m2) hc80 hs80 hfit80
        (by unfold AcbCtxPtrs; framecalc using hm2)
      have hAcb0 := sep_mono (P' := AcbSlot s0) (fun _ h => q_region80_to_acbSlot h)
        (by framecalc using hm2A : (region s0 80 ⋆ _) m2)
      obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
        hmSp⟩ := q_qqbarUnaryDom_split (by framecalc using hAcb0 :
          (QqbarUnaryDomPre st1 resPtr xPtr Px zx dRes dX ⋆ _) m2)
      wp_unfold
      refine q_unary_acb_set_zx (resPtr := resPtr) hAcbSet hwf1 (by framecalc using hmSp)
        (fun m3 hm3 => ?_)
      let RFr := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
        cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
        (if resPtr = xPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
         else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
              WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX) ⋆ R
      fjoin_vars (inv := fun okL prL mL =>
        let _ := prL
        ∃ stL : PoolState, (okL = 0#64 ∨ okL = 1#64) ∧ stL.Wf ∧ st1.Extends stL ∧
          (okL = 1#64 → ∃ vL : AcbVal, vL.contains zx ∧
            (∀ w, vL.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
            (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆ AcbAt stL s0 vL ⋆
             FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆ RFr) mL) ∧
          (okL = 0#64 →
            (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆ AcbSlot s0 ⋆
             FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆ RFr) mL))
      rotate_left
      · have hLoopExit := hJ
        fwhile_vars (μ := fun pr => 8192 - pr.toNat)
          (inv := fun pr mL => ∃ (stL : PoolState) (vL : AcbVal),
            stL.Wf ∧ st1.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
            vL.contains zx ∧ (∀ w, vL.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
            (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆ AcbAt stL s0 vL ⋆
             FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆ RFr) mL)
        rotate_left
        · exact hJ 128#64 m3 ⟨st1, encX, hwf1, PoolState.Extends.refl _, by decide, by decide,
            hConX, hUniqX, by dsimp only [RFr]; framecalc using hm3⟩
        rintro ⟨stL, vL, hwfL, hExt1L, hpr128, hprLe, hConL, hUniqL, hmL⟩
        have hUnpL := q_acbAt_unpack (by framecalc using hmL : (AcbAt stL s0 vL ⋆ _) mL)
        have hRdRe := q_arbReads_of_arbAt (by framecalc using hUnpL : (ArbAt stL s0 vL.1 ⋆ _) mL)
        obtain ⟨_, _, _, hAcbL⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmL :
          (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆ _) mL)
        unfold AcbCtxPtrs at hAcbL; wp_unfold
        refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmL), ?_⟩
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨stL, vL.1, _, hwfL, hRdRe, by framecalc using hAcbL, fun rcCz _ _ => ?_⟩
        dsimp only; fbranch hczNz hcz0; rotate_left
        · exact hLoopExit 1#64 pr mL ⟨stL, Or.inr rfl, hwfL, hExt1L,
            fun _ => ⟨vL, hConL, hUniqL, hmL⟩, fun h => absurd h (by decide)⟩
        fbranch hprOk hprGt; rotate_left
        · exact hLoopExit 1#64 pr mL ⟨stL, Or.inr rfl, hwfL, hExt1L,
            fun _ => ⟨vL, hConL, hUniqL, hmL⟩, fun h => absurd h (by decide)⟩
        have hpr4096 : pr.toNat ≤ 4096 := hprOk
        refine q_unary_refine_zx_step hRefine hwfL hPxNe hPxEv hConL hUniqL
          (by framecalc using hmL)
          (fun rcRf stR vR mR _ hwfR hExtLR => ⟨fun h1R hConR hUniqR hmR => ?_, fun h0R hmR => ?_⟩)
        · subst h1R; dsimp only; fbranch hrf0 hrfNz; · exact absurd hrf0 (by decide)
          have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
            rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          wp_unfold; exact hBack (pr * 2#64) mR (by omega) ⟨stR, vR, hwfR,
            PoolState.Extends.trans hExt1L hExtLR, by omega, by omega, hConR, hUniqR,
            by dsimp only [RFr]; framecalc using hmR⟩
        · subst h0R; dsimp only; fbranch hrf0 hrfNz; rotate_left; · exact absurd rfl hrfNz
          exact hLoopExit 0#64 pr mR ⟨stR, Or.inl rfl, hwfR, PoolState.Extends.trans hExt1L hExtLR,
            fun h => absurd h (by decide), fun _ => by dsimp only [RFr]; framecalc using hmR⟩
      rintro ⟨stL, hokL, hwfL, hExt1L, hL1, hL0⟩
      fjoin_vars (inv := fun okF negF mF => AP okF negF mF)
      · exact fun hF => hOut okF negF mF hF
      have hIfOkExit := hJ; fbranch hokNz hok0; rotate_left
      · have hmF := hL0 hok0
        have hRg := sep_mono (P' := region s0 80) (fun _ h => q_acbSlot_to_region80 h)
          (by framecalc using hmF : (AcbSlot s0 ⋆ _) mL)
        rw [hok0]; exact hIfOkExit 0#64 0#64 mL (q_abs_real_pack hle80 (Or.inl rfl) (Or.inl rfl)
          hwfL hExt1L (fun h => absurd h (by decide)) hPxNe hPxEv hConX hUniqX hdRes hdX
          (by framecalc using hRg))
      have hokL1 : okL = 1#64 := hokL.resolve_left hokNz
      obtain ⟨vL, hConL, _, hmL1⟩ := hL1 hokL1
      have hUnpL := q_acbAt_unpack (by framecalc using hmL1 : (AcbAt stL s0 vL ⋆ _) mL)
      have hRdRe := q_arbReads_of_arbAt (by framecalc using hUnpL : (ArbAt stL s0 vL.1 ⋆ _) mL)
      obtain ⟨_, _, _, hAcbL⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmL1 :
        (ArbCtxPtrs arbPtr poolPtr stL (s0 + 80#64) (c0 - 80) ⋆ _) mL)
      unfold AcbCtxPtrs at hAcbL
      have hRg1 := q_acbAt_to_region80_sep (by framecalc using hmL1 : (AcbAt stL s0 vL ⋆ _) mL)
      fjoin_vars (inv := fun okG negG mG => AP okG negG mG)
      · exact fun hG => hIfOkExit okG negG mG hG
      have hNegExit := hJ; wp_unfold
      refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmL1), ?_⟩
      refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, vL.1, _, hwfL, hRdRe, by framecalc using hAcbL, fun rcN h01N _ hNegS => ?_⟩
      dsimp only; fbranch hnegNz hneg0
      · have hlt0 : zx.1 < 0 := hNegS (h01N.resolve_left hnegNz) zx.1 hConL.1
        rw [hokL1]; exact hNegExit 1#64 1#64 mL (q_abs_real_pack hle80 (Or.inr rfl) (Or.inr rfl)
          hwfL hExt1L (fun _ => by simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
                                   exact hlt0.1)
          hPxNe hPxEv hConX hUniqX hdRes hdX (by framecalc using hRg1))
      fjoin_vars (inv := fun okP mP => AP okP 0#64 mP)
      · exact fun hP => hNegExit okP 0#64 mP hP
      have hPosExit := hJ; wp_unfold
      refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmL1), ?_⟩
      refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, vL.1, _, hwfL, hRdRe, by framecalc using hAcbL, fun rcP h01P _ hPosS => ?_⟩
      dsimp only; fbranch hpos0 hposNz
      · exact hPosExit 0#64 mL (q_abs_real_pack hle80 (Or.inl rfl) (Or.inl rfl) hwfL hExt1L
          (fun h => absurd h (by decide)) hPxNe hPxEv hConX hUniqX hdRes hdX
          (by framecalc using hRg1))
      · have hgt0 : (0 : CReal) < zx.1 := hPosS (h01P.resolve_left hposNz) zx.1 hConL.1
        rw [hokL1]; exact hPosExit 1#64 mL (q_abs_real_pack hle80 (Or.inr rfl) (Or.inl rfl)
          hwfL hExt1L (fun _ => by simp only [↓reduceIte]; exact hgt0.1)
          hPxNe hPxEv hConX hUniqX hdRes hdX (by framecalc using hRg1))
    rintro ⟨stE, used, hleU, hokE, hnegE, hwfE, hExt1E, hsgnE, hmE⟩
    have hAcE := qqbarCtxPtrs_to_arbCtx (by framecalc using hmE :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ _) mE)
    obtain ⟨hokS1, hokS2, hmRest⟩ := arbCtxPtrs_restore_region (m := mE) hc0 hs0 hfit hleU
      (by framecalc using hAcE)
    wp_unfold; refine ⟨hokS1, hokS2, ?_⟩
    generalize hmR0 : storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmRest ⊢
    have hmRC := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
      (ArbCtxPtrs arbPtr poolPtr stE s0 c0 ⋆ _) mR0)
    have hExt0E := PoolState.Extends.trans hExt01 hExt1E; fbranch hokE0 hokENz
    · exact (hQ 0#64 stE ar dRes mR0 (Or.inl rfl) hwfE hExt0E hwfAr
        (ArenaState.Extends.refl _) (ArenaState.Conserves.refl _ _)).2 rfl
        (by have := q_qqbarUnaryDom_pre_to_fail (by framecalc using hmRC :
              (QqbarUnaryDomPre stE resPtr xPtr Px zx dRes dX ⋆ _) mR0); framecalc using this)
    have hsgn := hsgnE (hokE.resolve_left hokENz)
    fjoin_vars (inv := fun rc mR => Q (rc, ()) mR)
    · exact fun h => h
    have hRetR := hJ; fbranch hnegENz hnegE0
    · simp only [show negE ≠ 0#64 from hnegENz, ↓reduceIte] at hsgn
      have habsNeg : (-zx.1, -zx.2) = (cSqrt (zx.1 * zx.1 + zx.2 * zx.2), 0) := by
        rw [hzxIm0, show -(0 : CReal) = 0 by grind]; exact qqbar_abs_real_neg hsgn
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stE, ar, Px, zx, dRes, dX, R,
        hwfE, hwfAr, trivial, by framecalc using hmRC,
        fun rc st' ar' dRes' m' h01 hwf' hExtE' hwfAr' hExtAr' hCons' =>
          ⟨fun h1 Pr hm' => hRetR 1#64 m' ((hQ rc st' ar' dRes' m' h01 hwf'
            (PoolState.Extends.trans hExt0E hExtE') hwfAr' hExtAr' hCons').1 h1 Pr
            (by rw [← habsNeg]; exact hm')),
           fun h0 hm' => hRetR 0#64 m' ((hQ rc st' ar' dRes' m' h01 hwf'
            (PoolState.Extends.trans hExt0E hExtE') hwfAr' hExtAr' hCons').2 h0 hm')⟩⟩
    · simp only [show negE = 0#64 from hnegE0, ↓reduceIte] at hsgn
      have habsPos : zx = (cSqrt (zx.1 * zx.1 + zx.2 * zx.2), 0) := by
        cases zx with | mk xr xi =>
          dsimp only at hzxIm0 hsgn ⊢; subst hzxIm0; exact qqbar_abs_real_pos hsgn
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stE, ar, Px, zx, dRes, dX, R,
        hwfE, hwfAr, by framecalc using hmRC,
        fun rc st' ar' dRes' m' h01 hwf' hExtE' hwfAr' hExtAr' hCons' =>
          ⟨fun h1 hm' => hRetR 1#64 m' ((hQ rc st' ar' dRes' m' h01 hwf'
            (PoolState.Extends.trans hExt0E hExtE') hwfAr' hExtAr' hCons').1 h1 Px
            (by rw [← habsPos]; exact hm')),
           fun h0 hm' => hRetR 0#64 m' ((hQ rc st' ar' dRes' m' h01 hwf'
            (PoolState.Extends.trans hExt0E hExtE') hwfAr' hExtAr' hCons').2 h0 hm')⟩⟩
  fjoin_vars (inv := fun rc mR => Q (rc, ()) mR)
  · exact fun h => by wp_unfold; exact h
  have hRet := hJ; refine wp_call_spec hAbs2 ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, Px, zx, dRes, dX, R,
    hwf1, hwfAr, trivial, hm1U, fun rc2 st2 ar2 dRes2 m2 h012 hwf2 hExt12 hwfAr2 hExtAr2 hCons2 =>
      ⟨fun h12 P2 hm2 => ?_, fun h02 hm2 => ?_⟩⟩
  · subst h12; dsimp only; fbranch h12Nz h120; rotate_left; · exact absurd h120 (by decide)
    unfold QqbarUnaryDomPost at hm2
    have hIn2 := qqbarUnaryDomPre_inplace (dX := dRes2) (by framecalc using hm2 :
      (WithDom (QqbarIsoAt st2 resPtr P2 (zx.1 * zx.1 + zx.2 * zx.2, 0)) dRes2 ⋆ _) m2)
    refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st2, ar2, P2,
      (zx.1 * zx.1 + zx.2 * zx.2, 0), dRes2, dRes2,
      QqbarUnaryDomRest st2 resPtr xPtr Px zx dX ⋆ R, hwf2, hwfAr2, trivial,
      by framecalc using hIn2, fun rc3 st3 ar3 dRes3 m3 h013 hwf3 hExt23 hwfAr3 hExtAr3 hCons3 =>
        ⟨fun h13 P3 hm3 => ?_, fun h03 hm3 => ?_⟩⟩
    · subst h13
      have hRest3 := sep_mono (P' := QqbarUnaryDomRest st3 resPtr xPtr Px zx dX)
        (fun _ h => QqbarUnaryDomRest.mono hExt23 h)
        (by framecalc using hm3 : (QqbarUnaryDomRest st2 resPtr xPtr Px zx dX ⋆ _) m3)
      unfold QqbarUnaryDomPost QqbarUnaryDomRest at hRest3; simp only [↓reduceIte] at hRest3
      rw [qqbar_abs_from_abs2 zx] at hRest3
      exact hRet 1#64 m3 ((hQ 1#64 st3 ar3 dRes3 m3 h013 hwf3
        (PoolState.Extends.trans hExt01 (PoolState.Extends.trans hExt12 hExt23)) hwfAr3
        (ArenaState.Extends.trans hExtAr2 hExtAr3)
        (ArenaState.Conserves.trans hExtAr2 hExtAr3 hwfAr3 hCons2 hCons3)).1 rfl P3
        (by unfold QqbarUnaryDomPost QqbarUnaryDomRest; framecalc using hRest3))
    · subst h03
      have hRest3 := sep_mono (P' := QqbarUnaryDomRest st3 resPtr xPtr Px zx dX)
        (fun _ h => QqbarUnaryDomRest.mono hExt23 h)
        (by framecalc using hm3 : (QqbarUnaryDomRest st2 resPtr xPtr Px zx dX ⋆ _) m3)
      unfold QqbarUnaryDomFail QqbarUnaryDomRest at hRest3; simp only [↓reduceIte] at hRest3
      exact hRet 0#64 m3 ((hQ 0#64 st3 ar3 dRes3 m3 h013 hwf3
        (PoolState.Extends.trans hExt01 (PoolState.Extends.trans hExt12 hExt23)) hwfAr3
        (ArenaState.Extends.trans hExtAr2 hExtAr3)
        (ArenaState.Conserves.trans hExtAr2 hExtAr3 hwfAr3 hCons2 hCons3)).2 rfl
        (by unfold QqbarUnaryDomFail QqbarUnaryDomRest; framecalc using hRest3))
  · subst h02; dsimp only; fbranch h02Nz h020; · exact absurd rfl h02Nz
    exact hRet 0#64 m2 ((hQ 0#64 st2 ar2 dRes2 m2 h012 hwf2 (PoolState.Extends.trans hExt01 hExt12)
      hwfAr2 hExtAr2 hCons2).2 rfl hm2)

end

#assert_std3 qqbar_mul_rat_wp
#assert_std3 qqbar_abs_wp

end LeanQbe.T.Examples.Flint.Proofs
