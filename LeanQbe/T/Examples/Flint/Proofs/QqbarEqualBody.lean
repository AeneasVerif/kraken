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
# FrameCalc WP Proofs for FLINT `qqbar` Simplification & Equality (`47`–`48`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `47`–`48` of `Flint/Src/Qqbar.lean`:
* Fn `47`: `qqbar_simplify_poly` (preserves `QqbarIsoAt` across primitive/sqfree/rat/quad/refine)
* Fn `48`: `qqbar_equal` (unconditionally sound algebraic equality via `qqbar_equal_general_sound`).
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

/-! ## 1. Helpers for `qqbar_simplify_poly` & `qqbar_equal` -/
theorem q_eq_withDom_acbSlot_to_at {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {dE : BitVec 64 → Prop} {R R' : Mem 64 → Prop} {m m' : Mem 64}
    (h1 : (WithDom (AcbSlot p) dE ⋆ R) m) (h2 : (AcbAt st p v ⋆ R') m') :
    (WithDom (AcbAt st p v) dE ⋆ R') m' := by
  obtain ⟨ma, _, _, _, ⟨ha, hda⟩, _⟩ := sep_iff.mp h1
  have hdomS : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hda k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 ha) k)
  obtain ⟨ma', mb', hu', hd', ha', hb'⟩ := sep_iff.mp h2
  have hdomA : MemDom dE ma' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot ha')) k).trans
      (hdomS k).symm
  exact sep_iff.mpr ⟨ma', mb', hu', hd', ⟨ha', hdomA⟩, hb'⟩

theorem q_eq_withDom_acbSlot_of_slot {p : BitVec 64} {dE : BitVec 64 → Prop}
    {R R' : Mem 64 → Prop} {m m' : Mem 64}
    (h1 : (WithDom (AcbSlot p) dE ⋆ R) m) (h2 : (AcbSlot p ⋆ R') m') :
    (WithDom (AcbSlot p) dE ⋆ R') m' := by
  obtain ⟨ma, _, _, _, ⟨ha, hda⟩, _⟩ := sep_iff.mp h1
  have hdomS : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hda k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 ha) k)
  obtain ⟨ma', mb', hu', hd', ha', hb'⟩ := sep_iff.mp h2
  have hdomA : MemDom dE ma' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 ha') k).trans (hdomS k).symm
  exact sep_iff.mpr ⟨ma', mb', hu', hd', ⟨ha', hdomA⟩, hb'⟩

theorem eq_split400 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 400 ⋆ R) m) :
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆
     AcbSlot (p + 240#64) ⋆ AcbSlot (p + 320#64) ⋆ R) m := by
  have h1 : (region p (80 + 320) ⋆ R) m := h; rw [region_split (by decide)] at h1
  have h2 : (region (p + 80#64) (80 + 240) ⋆ (region p 80 ⋆ R)) m := fperm% h1
  rw [region_split (by decide), show p + 80#64 + 80#64 = p + 160#64 by
    rw [BitVec.add_assoc]; rfl] at h2
  have h3 : (region (p + 160#64) (80 + 160) ⋆ (region p 80 ⋆ region (p + 80#64) 80 ⋆ R)) m :=
    fperm% h2
  rw [region_split (by decide), show p + 160#64 + 80#64 = p + 240#64 by
    rw [BitVec.add_assoc]; rfl] at h3
  have h4 : (region (p + 240#64) (80 + 80) ⋆
      (region p 80 ⋆ region (p + 80#64) 80 ⋆ region (p + 160#64) 80 ⋆ R)) m := fperm% h3
  rw [region_split (by decide), show p + 240#64 + 80#64 = p + 320#64 by
    rw [BitVec.add_assoc]; rfl] at h4
  fsep_apply! [q_region80_to_acbSlot] at h4
  exact fperm% h4

theorem eq_collapse400 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆
      AcbSlot (p + 240#64) ⋆ AcbSlot (p + 320#64) ⋆ R) m) : (region p 400 ⋆ R) m := by
  fsep_apply! [q_acbSlot_to_region80] at h
  have u1 := region_merge_step (m := m) (a := 80) (b := 80) (by decide)
    (fperm% h : (region p 80 ⋆ region (p + 80#64) 80 ⋆ _) m)
  have u2 := region_merge_step (m := m) (a := 160) (b := 80) (by decide)
    (fperm% u1 : (region p 160 ⋆ region (p + 160#64) 80 ⋆ _) m)
  have u3 := region_merge_step (m := m) (a := 240) (b := 80) (by decide)
    (fperm% u2 : (region p 240 ⋆ region (p + 240#64) 80 ⋆ _) m)
  have u4 := region_merge_step (m := m) (a := 320) (b := 80) (by decide)
    (fperm% u3 : (region p 320 ⋆ region (p + 320#64) 80 ⋆ _) m)
  exact fperm% u4

theorem q_eq_poly_info {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) :
    zPolyIsNormal P ∧ P.length ≤ alloc ∧
      loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 P.length) := by
  obtain ⟨m1, m2, hu, hd, hL, hR⟩ := sep_iff.mp (withDom_elim hm)
  obtain ⟨hNorm, cPtr, hs, tail, hlen, hal, _, _, hcells⟩ := hL
  have hcells' : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hcells, hR⟩
  exact ⟨hNorm, by omega, loadVal_cell64 (fperm% hcells')⟩

@[expose] def OptZpSlot (ptr : BitVec 64) (c : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if ptr = 0#64 then fun m => (∀ k, ¬ d k) ∧ emp m
  else fun m => d = inRange ptr (24 + 8 * c) ∧ ∃ ws : List (BitVec 64),
    ws.length = c ∧ WithDom (FmpzPolyBufAt ptr 0 ws) (inRange ptr (24 + 8 * c)) m

theorem optZpSlot_of_alloc {arena ptr : BitVec 64} {ar0 ar1 : ArenaState} {cap : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hRes :
      (ptr = 0#64 ∧ ar0.Conserves ar1 (fun _ => False) (fun _ =>
        False) ∧ (FlintArenaAt arena ar1 ⋆ R) m1) ∨
      (ptr = ar0.bufPtr + BitVec.ofNat 64 ar0.top ∧ ptr ≠ 0#64 ∧
       ar1 = ar0.bump (24 + 8 * (if cap.toNat = 0 then 1 else cap.toNat)) ∧
       ∃ ws : List (BitVec 64), ws.length = (if cap.toNat = 0 then 1 else cap.toNat) ∧
         (FlintArenaAt arena ar1 ⋆
          WithDom (FmpzPolyBufAt ptr 0 ws)
            (inRange ptr (24 + 8 * (if cap.toNat = 0 then 1 else cap.toNat))) ⋆ R) m1)) :
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∃ d : BitVec 64 → Prop,
      (∀ k, (d k ∨ ar1.retired k) ↔
        (ar0.retired k ∨ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k)) ∧
      (FlintArenaAt arena ar1 ⋆ OptZpSlot ptr c d ⋆ R) m1 := by
  let c := if cap.toNat = 0 then 1 else cap.toNat
  rcases hRes with ⟨rfl, hC, hm1⟩ | ⟨hpEq, hpNe, har1Eq, ws, hwsL, hm1⟩
  · refine ⟨fun _ => False, fun k => ?_, ?_⟩
    · have hc := hC k; simp only [false_or, ArenaState.Delta] at hc ⊢; exact hc
    · have h0 : (emp ⋆ (FlintArenaAt arena ar1 ⋆ R)) m1 := fperm% hm1
      have h1 := sep_mono (P' := OptZpSlot 0#64 c (fun _ => False))
        (fun _ h => by dsimp only [OptZpSlot]; simp only [↓reduceIte]; exact ⟨fun _ h' => h', h⟩) h0
      exact fperm% h1
  · refine ⟨inRange ptr (24 + 8 * c), fun k => ?_, ?_⟩
    · rw [har1Eq, hpEq]; simp only [ArenaState.bump, Nat.add_sub_cancel_left]
      constructor
      · rintro (h | h); exact Or.inr h; exact Or.inl h
      · rintro (h | h); exact Or.inr h; exact Or.inl h
    · have h1 := sep_mono (P' := OptZpSlot ptr c (inRange ptr (24 + 8 * c)))
        (fun _ h => by
          dsimp only [OptZpSlot]; simp only [hpNe, ↓reduceIte]; exact ⟨trivial, ws, hwsL, h⟩)
        (fperm% hm1 : (WithDom (FmpzPolyBufAt ptr 0 ws) (inRange ptr (24 + 8 * c)) ⋆ _) m1)
      exact fperm% h1

theorem optZpSlot_to_memDom {ptr : BitVec 64} {c : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OptZpSlot ptr c d ⋆ R) m) : (MemDom d ⋆ R) m := by
  refine sep_mono (P' := MemDom d) (fun m1 h => ?_) hm
  unfold OptZpSlot at h
  by_cases h0 : ptr = 0#64
  · simp only [h0, ↓reduceIte] at h
    have hE := q_factor_memDom_emp h.2
    intro k; rw [hE k]; exact ⟨False.elim, h.1 k⟩
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨rfl, _, _, _, hd⟩ := h; exact hd

theorem optZpSlot_unpack_ne {ptr : BitVec 64} {c : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : ptr ≠ 0#64) (hm : (OptZpSlot ptr c d ⋆ R) m) :
    d = inRange ptr (24 + 8 * c) ∧
    ∃ ws : List (BitVec 64), ws.length = c ∧ (WithDom (FmpzPolyBufAt ptr 0 ws) d ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  unfold OptZpSlot at h1; simp only [hne, ↓reduceIte] at h1
  obtain ⟨rfl, ws, hwsL, hbuf⟩ := h1
  exact ⟨rfl, ws, hwsL, sep_iff.mpr ⟨m1, m2, hu, hd, hbuf, h2⟩⟩

theorem optZp_combine {a0 a1 a2 : ArenaState} {d1 d2 : BitVec 64 → Prop}
    (hwf2 : a2.Wf) (hE1 : a0.Extends a1) (hE2 : a1.Extends a2)
    (h1 : ∀ k,
      (d1 k ∨ a1.retired k) ↔
        (a0.retired k ∨ inRange (a0.bufPtr + BitVec.ofNat 64 a0.top) (a1.top - a0.top) k))
    (h2 : ∀ k,
      (d2 k ∨ a2.retired k) ↔
        (a1.retired k ∨ inRange (a1.bufPtr + BitVec.ofNat 64 a1.top) (a2.top - a1.top) k)) :
    ∀ k, ((d1 k ∨ d2 k) ∨ a2.retired k) ↔
      (a0.retired k ∨ inRange (a0.bufPtr + BitVec.ofNat 64 a0.top) (a2.top - a0.top) k) := by
  intro k
  have ht1 := hE1.2.2.1; have ht2 := hE2.2.2.1; have hwfA := hwf2.1; have hwfB := hwf2.2.1
  have h12 := q_inRange_add_iff (base := a0.bufPtr + BitVec.ofNat 64 a0.top)
    (a := a1.top - a0.top) (b := a2.top - a1.top) (by omega) k
  rw [show a2.top - a0.top = (a1.top - a0.top) + (a2.top - a1.top) by omega, h12]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show a0.top + (a1.top - a0.top) = a1.top by
    omega, ← hE1.1]
  have ha1 := h1 k; have ha2 := h2 k
  rw [← hE1.1] at ha1
  constructor
  · rintro ((hd1 | hd2) | hr2)
    · exact ha1.mp (Or.inl hd1) |> fun h => by
        rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases ha2.mp (Or.inl hd2) with hr1 | hr12
      · rcases ha1.mp (Or.inr hr1) with h0 | h01; exact Or.inl h0; exact Or.inr (Or.inl h01)
      · exact Or.inr (Or.inr hr12)
    · rcases ha2.mp (Or.inr hr2) with hr1 | hr12
      · rcases ha1.mp (Or.inr hr1) with h0 | h01; exact Or.inl h0; exact Or.inr (Or.inl h01)
      · exact Or.inr (Or.inr hr12)
  · rintro (h0 | h01 | h12')
    · rcases ha1.mpr (Or.inl h0) with hd1 | hr1
      · exact Or.inl (Or.inl hd1)
      · rcases ha2.mpr (Or.inl hr1) with hd2 | hr2; exact Or.inl (Or.inr hd2); exact Or.inr hr2
    · rcases ha1.mpr (Or.inr h01) with hd1 | hr1
      · exact Or.inl (Or.inl hd1)
      · rcases ha2.mpr (Or.inl hr1) with hd2 | hr2; exact Or.inl (Or.inr hd2); exact Or.inr hr2
    · rcases ha2.mpr (Or.inr h12') with hd2 | hr2
      · exact Or.inl (Or.inr hd2)
      · exact Or.inr hr2

/-! ## 3. CPS Helpers & Fn 48: `qqbar_equal` -/

@[expose] def EqLoopMem (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
    BitVec 64) (scrCap allocG allocQX allocQY allocX allocY : Nat) (st : PoolState)
    (ar3 : ArenaState) (G Qx Qy Px Py : FmpzPoly) (vw0 vw1 encX encY : AcbVal)
    (dG dQX dQY dRet dPX dPY : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
  AcbAt st scrPtr vw0 ⋆ AcbAt st (scrPtr + 80#64) vw1 ⋆
  AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
  WithDom (FmpzPolyAtCap st gPtr G allocG) dG ⋆
  WithDom (FmpzPolyAtCap st qxPtr Qx allocQX) dQX ⋆
  WithDom (FmpzPolyAtCap st qyPtr Qy allocQY) dQY ⋆ MemDom dRet ⋆
  WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ AcbAt st (xPtr + 24#64) encX ⋆
  WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ AcbAt st (yPtr + 24#64) encY ⋆ R

theorem eqLoopMem_mono_rest {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr
    qxPtr qyPtr : BitVec 64} {scrCap allocG allocQX allocQY allocX allocY : Nat}
    {st st' : PoolState} {ar3 : ArenaState} {G Qx Qy Px Py : FmpzPoly}
    {vw0 vw1 encX encY : AcbVal} {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st scrPtr vw0 ⋆ AcbAt st (scrPtr + 80#64) vw1 ⋆
      AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      WithDom (FmpzPolyAtCap st gPtr G allocG) dG ⋆
      WithDom (FmpzPolyAtCap st qxPtr Qx allocQX) dQX ⋆
      WithDom (FmpzPolyAtCap st qyPtr Qy allocQY) dQY ⋆ MemDom dRet ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ AcbAt st (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ AcbAt st (yPtr + 24#64) encY ⋆ R) m) :
    EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m := by
  fsep_apply! [q_acbAt_mono hExt, q_fmpzPolyAtCap_withDom_mono hExt] at hm
  exact fperm% [EqLoopMem] hm

theorem eq_call_eval_w2_wp {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zArgPtr w2Ptr wprec : BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar3 : ArenaState} {P : FmpzPoly} {vz : AcbVal}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs} (hwf : st.Wf) (hw2 : w2Ptr = scrPtr + 160#64)
    (hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
      AcbAt st zArgPtr vz ⋆ R) m)
    (hOk : ∀ (st' : PoolState) (vEv : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      (∀ w : CComplex, vz.contains w → vEv.contains (evalZPolyC P w)) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbAt st' (scrPtr + 160#64) vEv ⋆ WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆
       AcbAt st' zArgPtr vz ⋆ R) m' → wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆
       AcbAt st' zArgPtr vz ⋆ R) m' → wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_acb"
      (Arg.var arbPtr, Arg.var w2Ptr, Arg.var pPtr, Arg.var zArgPtr, Arg.var wprec, ()) k) m := by
  have ha := qqbarCtxPtrs_to_arbCtx (m := m) (fperm% hm)
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, scrCap - 400, st, P, allocP, dP, vz, _, hwf,
    by rw [hw2]; exact fperm% ha,
    fun rc st' vEv m' _ hwf' hExt' => ⟨fun h1 hev hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; rw [hw2] at hm'
    have hctx := q_factor_qqbarCtx_of_arbCtx (m := m') (fperm% hm')
    exact hOk st' vEv m' hwf' hExt' hev (fperm% hctx)
  · subst h0; rw [hw2] at hm'
    have hctx := q_factor_qqbarCtx_of_arbCtx (m := m') (fperm% hm')
    exact hFail st' m' hwf' hExt' (fperm% hctx)

theorem eq_call_ovl_w01_wp {rs : List Ty} {Γ : Env}
    (hAcbOvl : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr w0Ptr w1Ptr :
      BitVec 64} {scrCap allocG allocQX allocQY allocX allocY : Nat} {st : PoolState}
    {ar3 : ArenaState} {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
      (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hw0 : w0Ptr = scrPtr) (hw1 : w1Ptr = scrPtr + 80#64)
    (hm : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0 vw1 encX encY
        dG dQX dQY dRet dPX dPY R m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_overlaps"
      (Arg.var arbPtr, Arg.var w0Ptr, Arg.var w1Ptr, ()) k) m := by
  unfold EqLoopMem at hm
  have ha := qqbarCtxPtrs_to_arbCtx (m := m) (fperm% hm)
  obtain ⟨_, _, _, haC⟩ := arbCtxPtrs_to_acbCtx (fperm% ha)
  refine wp_call_spec (hAcbOvl.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, scrCap - 400, st, vw0, vw1, _, hwf, hs1.1, hs1.2.1, hs1.2.2,
    by rw [hw0, hw1]; exact fperm% haC, fun rc st' m' _ hwf' hExt' _ hm' => ?_⟩
  rw [hw0, hw1] at hm'
  have hctx := q_factor_qqbarCtx_of_arbCtx (m := m')
    (fperm% (acbCtxPtrs_to_arbCtx (m := m') hs1.1 hs1.2.1 hs1.2.2 (fperm% hm')))
  fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExt', q_acbAt_mono hExt'] at hctx
  exact hK rc st' m' hwf' hExt' (fperm% [EqLoopMem] hctx)

theorem eq_call_hull_deriv_wp {rs : List Ty} {Γ : Env}
    (hAcbHull : Γ.Has "qqbar_acb_hull" qqbarAcbHullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr wPtr wprec : BitVec 64}
    {scrCap allocG allocQX allocQY allocX allocY : Nat} {st : PoolState} {ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {eCert eCont : Expr Val Cont rs}
    (hwf : st.Wf) (hwEq : wPtr = scrPtr)
    (hm : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m)
    (hCert : ∀ (st' : PoolState) (vHull vD : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      (∀ u : CComplex, vw0.contains u → vHull.contains u) →
      (∀ u : CComplex, vw1.contains u → vHull.contains u) →
      (∀ u : CComplex, vHull.contains u → vD.contains (evalZPolyComplex (zPolyDeriv G) u)) →
      ¬ vD.contains (0, 0) →
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0 vw1 encX encY
        dG dQX dQY dRet dPX dPY R m' → wp Γ Q X eCert m')
    (hCont : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0 vw1 encX encY
        dG dQX dQY dRet dPX dPY R m' → wp Γ Q X eCont m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var wPtr, Arg.var p.fst, ()) } fun p3 =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var wPtr, Arg.var p.fst, ()) } fun p1 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_acb_hull"
          (Arg.var arbPtr, Arg.var p3.fst, Arg.var wPtr, Arg.var p1.fst, Arg.var wprec,
            ()) fun rH =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var rH.fst, Arg.imm 0, ()) } fun cH =>
        Expr.jnz (Arg.var cH.fst)
          (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
             (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
             (Arg.var wPtr, Arg.var p.fst, ()) } fun p4 =>
           Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
             (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
             (Arg.var wPtr, Arg.var p.fst, ()) } fun p3b =>
           Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_deriv_acb"
             (Arg.var arbPtr, Arg.var p4.fst, Arg.var gPtr, Arg.var p3b.fst, Arg.var wprec,
               ()) fun rD =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                       args := (Arg.var rD.fst, Arg.imm 0, ()) } fun cD =>
           Expr.jnz (Arg.var cD.fst)
             (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args :=
               (Arg.imm 4, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var wPtr, Arg.var p.fst, ()) } fun p4b =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                (Arg.var poolPtr, Arg.var p4b.fst, ()) fun rZ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var rZ.fst, Arg.imm 0, ()) } fun cZ =>
              Expr.jnz (Arg.var cZ.fst) eCert eCont)
             eCont)
          eCont) m := by
  unfold EqLoopMem at hm
  have hw1p : wPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80 = scrPtr + 80#64 := by
    rw [hwEq, show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by decide]
  have hw3p : wPtr + BitVec.signExtend 64 (3 : BitVec 32) * 80 = scrPtr + 240#64 := by
    rw [hwEq, show BitVec.signExtend 64 (3 : BitVec 32) * 80 = 240#64 by decide]
  have hw4p : wPtr + BitVec.signExtend 64 (4 : BitVec 32) * 80 = scrPtr + 320#64 := by
    rw [hwEq, show BitVec.signExtend 64 (4 : BitVec 32) * 80 = 320#64 by decide]
  have ha := qqbarCtxPtrs_to_arbCtx (m := m) (fperm% hm)
  fsteps_straight; refine wp_call_spec hAcbHull ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, scrCap - 400, st, vw0, vw1, _, hwf,
    by rw [hwEq]; exact fperm!% ha,
    fun rcH stH vHull mH _ hwfH hExtH => ⟨fun h1H hsub0 hsub1 hmH => ?_, fun h0H hmH => ?_⟩⟩
  · subst h1H; rw [hwEq] at hmH; fguard
    fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := gPtr) hExtH] at hmH
    fsteps_straight; refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, scrCap - 400, stH, G, allocG, dG, vHull, _, hwfH,
      fperm!% hmH,
      fun rcD stD vD mD _ hwfD hExtD => ⟨fun h1D hD hmD => ?_, fun h0D hmD => ?_⟩⟩
    · subst h1D; fguard
      have hExtHD := PoolState.Extends.trans hExtH hExtD
      have hctxD := q_factor_qqbarCtx_of_arbCtx (m := mD) (fperm!% hmD)
      obtain ⟨_, _, _, huD⟩ := qqbarCtxPtrs_unpack (fperm% hctxD)
      fsteps_straight; refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
      refine ⟨stD, vD, _, hwfD, fperm!% huD, fun rcZ _ hNoZ => ?_⟩
      have s3 := q_acbAt_to_slot_sep (fperm!% hctxD : (AcbAt stD (scrPtr + 240#64) vHull ⋆ _) mD)
      have s4 := q_acbAt_to_slot_sep (fperm!% s3 : (AcbAt stD (scrPtr + 320#64) vD ⋆ _) mD)
      fsep_apply! [q_acbAt_mono hExtD, q_fmpzPolyAtCap_withDom_mono hExtHD,
        q_acbAt_mono hExtHD] at s4
      have hmDf' : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
          scrCap allocG allocQX allocQY allocX allocY stD ar3 G Qx Qy Px Py vw0 vw1 encX encY
          dG dQX dQY dRet dPX dPY R mD := fperm!% [EqLoopMem] s4
      fguard_split hnzD hzD
      · exact hCert stD vHull vD mD hwfD hExtHD hsub0 hsub1
          (fun u hu => by have h := hD u hu; rwa [evalZPolyC_eq_evalZPolyComplex] at h)
          (hNoZ hnzD) hmDf'
      · exact hCont stD mD hwfD hExtHD hmDf'
    · subst h0D; fguard
      have hExtHD := PoolState.Extends.trans hExtH hExtD
      have hctxD := q_factor_qqbarCtx_of_arbCtx (m := mD) (fperm!% hmD)
      have s3 := q_acbAt_to_slot_sep (fperm!% hctxD : (AcbAt stD (scrPtr + 240#64) vHull ⋆ _) mD)
      fsep_apply! [q_acbAt_mono hExtD, q_fmpzPolyAtCap_withDom_mono hExtHD,
        q_acbAt_mono hExtHD] at s3
      exact hCont stD mD hwfD hExtHD (fperm!% [EqLoopMem] s3)
  · subst h0H; rw [hwEq] at hmH; fguard
    have hctxH := q_factor_qqbarCtx_of_arbCtx (m := mH) (fperm!% hmH)
    fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExtH, q_acbAt_mono hExtH] at hctxH
    exact hCont stH mH hwfH hExtH (fperm!% [EqLoopMem] hctxH)

theorem eq_call_eval_con0_wp {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zArgPtr wPtr wprec : BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar3 : ArenaState} {P : FmpzPoly} {vz : AcbVal}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {eNz eElse : Expr Val Cont rs} (hwf : st.Wf) (hwEq : wPtr = scrPtr)
    (hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
      AcbAt st zArgPtr vz ⋆ R) m)
    (hNz : ∀ (st' : PoolState) (vEv : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      (∀ w : CComplex, vz.contains w → vEv.contains (evalZPolyComplex P w)) →
      ¬ vEv.contains (0, 0) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆
       AcbAt st' zArgPtr vz ⋆ R) m' → wp Γ Q X eNz m')
    (hElse : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆
       AcbAt st' zArgPtr vz ⋆ R) m' → wp Γ Q X eElse m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_acb"
        (Arg.var arbPtr, Arg.var (wPtr + BitVec.signExtend 64 (2 : BitVec 32) * 80),
          Arg.var pPtr, Arg.var zArgPtr, Arg.var wprec, ()) fun rE =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var rE.fst, Arg.imm 0, ()) } fun cE =>
        Expr.jnz (Arg.var cE.fst)
          (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
             (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
             (Arg.var wPtr, Arg.var p.fst, ()) } fun p2 =>
           Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
             (Arg.var poolPtr, Arg.var p2.fst, ()) fun rZ =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var rZ.fst, Arg.imm 0, ()) } fun cZ =>
           Expr.jnz (Arg.var cZ.fst) eNz eElse)
          eElse) m := by
  have hw2p : wPtr + BitVec.signExtend 64 (2 : BitVec 32) * 80 = scrPtr + 160#64 := by
    rw [hwEq, show BitVec.signExtend 64 (2 : BitVec 32) * 80 = 160#64 by decide]
  refine eq_call_eval_w2_wp hEval hwf hw2p hm (fun st' vEv m' hwf' hExt' hev hm' => ?_)
    (fun st' m' hwf' hExt' hm' => ?_)
  · fguard
    obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm')
    fsteps_straight; refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
    refine ⟨st', vEv, _, hwf', fperm!% hu, fun rcZ _ hNoZ => ?_⟩
    have hDrop := q_acbAt_to_slot_sep (fperm% hm' : (AcbAt st' (scrPtr + 160#64) vEv ⋆ _) m')
    fguard_split hnz hz
    · exact hNz st' vEv m' hwf' hExt'
        (fun w hw => by have h := hev w hw; rwa [evalZPolyC_eq_evalZPolyComplex] at h)
        (hNoZ hnz) (fperm% hDrop)
    · exact hElse st' m' hwf' hExt' (fperm% hDrop)
  · fguard; exact hElse st' m' hwf' hExt' hm'

theorem eq_call_refine_pair_wp {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr wPtr pr : BitVec 64}
    {scrCap allocG allocQX allocQY allocX allocY : Nat} {st : PoolState} {ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {eBrk eNext : Expr Val Cont rs}
    (hwf : st.Wf) (hwEq : wPtr = scrPtr) (hPxNe : Px ≠ []) (hPyNe : Py ≠ [])
    (hPxRt : evalZPolyC Px zx = (0, 0)) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hc0 : vw0.contains zx) (hu0 : ∀ w : CComplex,
      vw0.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hc1 : vw1.contains zy) (hu1 : ∀ w : CComplex,
      vw1.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hm : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m)
    (hNext : ∀ (st' : PoolState) (vw0' vw1' : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      vw0'.contains zx → (∀ w : CComplex, vw0'.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
      vw1'.contains zy → (∀ w : CComplex, vw1'.contains w → evalZPolyC Py w = (0, 0) → w = zy) →
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0' vw1' encX encY
        dG dQX dQY dRet dPX dPY R m' → wp Γ Q X eNext m')
    (hBrkFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       region scrPtr 400 ⋆ MemDom (fun k => (dG k ∨ dQX k) ∨ dQY k) ⋆ MemDom dRet ⋆
       WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆ AcbAt st' (xPtr + 24#64) encX ⋆
       WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆ AcbAt st' (yPtr + 24#64) encY ⋆ R) m' →
      wp Γ Q X eBrk m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
        (Arg.var arbPtr, Arg.var wPtr, Arg.var xPtr, Arg.var pr, ()) fun r1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var r1.fst, Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst) eBrk
         (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
            (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var wPtr, Arg.var p.fst, ()) } fun p1 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
            (Arg.var arbPtr, Arg.var p1.fst, Arg.var yPtr, Arg.var pr, ()) fun r2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var r2.fst, Arg.imm 0, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst) eBrk eNext)) m := by
  unfold EqLoopMem at hm
  have haR := qqbarCtxPtrs_to_arbCtx (m := m) (fperm% hm)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, scrCap - 400, st, Px, allocX, dPX, vw0, zx, _, hwf,
    hPxNe, hPxRt, hc0, hu0, by rw [hwEq]; exact fperm% haR,
    fun rcR1 stR1 vw0' mR1 _ hwfR1 hExtR1 => ⟨fun h1R1 hc0' hu0' hmR1 => ?_, fun h0R1 hmR1 => ?_⟩⟩
  · subst h1R1; rw [hwEq] at hmR1; fguard
    fsep_apply [q_acbAt_mono (p := scrPtr + 80#64) hExtR1,
      q_fmpzPolyAtCap_withDom_mono (p := yPtr) hExtR1] at hmR1
    fsteps_straight; refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, scrCap - 400, stR1, Py, allocY, dPY, vw1, zy, _, hwfR1,
      hPyNe, hPyRt, hc1, hu1, by rw [hwEq]; exact fperm!% hmR1,
      fun rcR2 stR2 vw1' mR2 _ hwfR2 hExtR2 =>
        ⟨fun h1R2 hc1' hu1' hmR2 => ?_, fun h0R2 hmR2 => ?_⟩⟩
    · subst h1R2; rw [hwEq] at hmR2; fguard
      have hExt12 := PoolState.Extends.trans hExtR1 hExtR2
      have hctxR2 := q_factor_qqbarCtx_of_arbCtx (m := mR2) (fperm!% hmR2)
      fsep_apply! [q_acbAt_mono hExtR2, q_fmpzPolyAtCap_withDom_mono hExtR2,
        q_fmpzPolyAtCap_withDom_mono hExt12, q_acbAt_mono hExt12] at hctxR2
      exact hNext stR2 vw0' vw1' mR2 hwfR2 hExt12 hc0' hu0' hc1' hu1' (fperm!% [EqLoopMem] hctxR2)
    · subst h0R2; rw [hwEq] at hmR2; fguard
      have hExt12 := PoolState.Extends.trans hExtR1 hExtR2
      have hctxR2 := q_factor_qqbarCtx_of_arbCtx (m := mR2) (fperm!% hmR2)
      have s0 := q_acbAt_to_slot_sep (fperm!% hctxR2 : (AcbAt stR1 scrPtr vw0' ⋆ _) mR2)
      have r400 := eq_collapse400 (p := scrPtr) (m := mR2) (fperm!% s0)
      fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
        q_factor_fmpzPolyAtCap_to_memDom (p := qxPtr),
        q_factor_fmpzPolyAtCap_to_memDom (p := qyPtr)] at r400
      have dm1 := q_factor_memDom_merge (fperm% r400 : (MemDom dG ⋆ MemDom dQX ⋆ _) mR2)
      have dm2 := q_factor_memDom_merge
        (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) mR2)
      fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExtR2, q_acbAt_mono hExt12] at dm2
      exact hBrkFail stR2 mR2 hwfR2 hExt12 (fperm% dm2)
  · subst h0R1; rw [hwEq] at hmR1; fguard
    have hctxR1 := q_factor_qqbarCtx_of_arbCtx (m := mR1) (fperm% hmR1)
    have s1 := q_acbAt_to_slot_sep (fperm% hctxR1 : (AcbAt st (scrPtr + 80#64) vw1 ⋆ _) mR1)
    have r400 := eq_collapse400 (p := scrPtr) (m := mR1) (fperm% s1)
    fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
      q_factor_fmpzPolyAtCap_to_memDom (p := qxPtr),
      q_factor_fmpzPolyAtCap_to_memDom (p := qyPtr)] at r400
    have dm1 := q_factor_memDom_merge (fperm% r400 : (MemDom dG ⋆ MemDom dQX ⋆ _) mR1)
    have dm2 := q_factor_memDom_merge
      (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) mR1)
    fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExtR1, q_acbAt_mono hExtR1] at dm2
    exact hBrkFail stR1 mR1 hwfR1 hExtR1 (fperm% dm2)

theorem eq_eval_loop_poly_wp {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr wPtr pArg zArg wprec :
      BitVec 64} {scrCap allocG allocQX allocQY allocX allocY allocPA : Nat} {st : PoolState}
    {ar3 : ArenaState} {G Qx Qy Px Py PA : FmpzPoly} {vw0 vw1 encX encY vZ : AcbVal}
    {dG dQX dQY dRet dPX dPY dPA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {eNz eElse : Expr Val Cont rs}
    (hwf : st.Wf) (hwEq : wPtr = scrPtr)
    (hSplit : ∀ (st0 : PoolState) (m0 : Mem 64),
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st0 ar3 G Qx Qy Px Py vw0 vw1 encX encY
        dG dQX dQY dRet dPX dPY R m0 →
      ∃ F : PoolState → Mem 64 → Prop,
        (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
        (∀ st1 m1,
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar3 (scrPtr + 400#64) (scrCap -
            400) ⋆
           AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st1 pArg PA allocPA) dPA ⋆
           AcbAt st1 zArg vZ ⋆ F st1) m1 →
          EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
            allocG allocQX allocQY allocX allocY st1 ar3 G Qx Qy Px Py vw0 vw1 encX encY
            dG dQX dQY dRet dPX dPY R m1) ∧
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st0 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
         AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st0 pArg PA allocPA) dPA ⋆
         AcbAt st0 zArg vZ ⋆ F st0) m0)
    (hm : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m)
    (hNz : ∀ (st' : PoolState) (vEv : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      (∀ w : CComplex, vZ.contains w → vEv.contains (evalZPolyComplex PA w)) →
      ¬ vEv.contains (0, 0) →
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0 vw1 encX encY
        dG dQX dQY dRet dPX dPY R m' → wp Γ Q X eNz m')
    (hElse : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
        allocG allocQX allocQY allocX allocY st' ar3 G Qx Qy Px Py vw0 vw1 encX encY
        dG dQX dQY dRet dPX dPY R m' → wp Γ Q X eElse m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_acb"
        (Arg.var arbPtr, Arg.var (wPtr + BitVec.signExtend 64 (2 : BitVec 32) * 80),
          Arg.var pArg, Arg.var zArg, Arg.var wprec, ()) fun rE =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var rE.fst, Arg.imm 0, ()) } fun cE =>
        Expr.jnz (Arg.var cE.fst)
          (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
             (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
             (Arg.var wPtr, Arg.var p.fst, ()) } fun p2 =>
           Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
             (Arg.var poolPtr, Arg.var p2.fst, ()) fun rZ =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var rZ.fst, Arg.imm 0, ()) } fun cZ =>
           Expr.jnz (Arg.var cZ.fst) eNz eElse)
          eElse) m := by
  obtain ⟨F, hFmono, hFjoin, hmF⟩ := hSplit st m hm
  refine eq_call_eval_con0_wp hEval hAcbCon0 hwf hwEq hmF
    (fun st' vEv m' hwf' hExt' hev hNoZ hm' =>
      hNz st' vEv m' hwf' hExt' hev hNoZ (hFjoin st' m' (by
        have h := sep_mono (P' := F st') (fun _ x => hFmono st st' _ hExt' x)
          (fperm% hm' : (F st ⋆ _) m')
        exact fperm% h)))
    (fun st' m' hwf' hExt' hm' =>
      hElse st' m' hwf' hExt' (hFjoin st' m' (by
        have h := sep_mono (P' := F st') (fun _ x => hFmono st st' _ hExt' x)
          (fperm% hm' : (F st ⋆ _) m')
        exact fperm% h)))

theorem eq_split_mono_aux {st1 st2 : PoolState} {p1 p2 p3 p4 p5 p6 : BitVec 64}
    {P1 P2 P3 P4 : FmpzPoly} {a1 a2 a3 a4 : Nat} {v1 v2 v3 : AcbVal}
    {d1 d2 d3 d4 dRet : BitVec 64 → Prop} {scrPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st1.Extends st2)
    (hm : (AcbAt st1 p1 v1 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      WithDom (FmpzPolyAtCap st1 p2 P1 a1) d1 ⋆ WithDom (FmpzPolyAtCap st1 p3 P2 a2) d2 ⋆
      MemDom dRet ⋆ WithDom (FmpzPolyAtCap st1 p4 P3 a3) d3 ⋆ AcbAt st1 p5 v2 ⋆
      WithDom (FmpzPolyAtCap st1 p6 P4 a4) d4 ⋆ AcbAt st1 (p6 + 24#64) v3 ⋆ R) m) :
    (AcbAt st2 p1 v1 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      WithDom (FmpzPolyAtCap st2 p2 P1 a1) d1 ⋆ WithDom (FmpzPolyAtCap st2 p3 P2 a2) d2 ⋆
      MemDom dRet ⋆ WithDom (FmpzPolyAtCap st2 p4 P3 a3) d3 ⋆ AcbAt st2 p5 v2 ⋆
      WithDom (FmpzPolyAtCap st2 p6 P4 a4) d4 ⋆ AcbAt st2 (p6 + 24#64) v3 ⋆ R) m := by
  fsep_apply! [q_acbAt_mono hExt, q_fmpzPolyAtCap_withDom_mono hExt] at hm
  exact fperm% hm


/-! ## 4. Factored Frame, Join, and Failure Helpers for `qqbar_equal` -/

@[expose] def EqRepackXY (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64)
    (scrCap allocX allocY : Nat) (ar : ArenaState) (Px Py : FmpzPoly) (encX encY : AcbVal)
    (zx zy : CComplex) (dX dY dPX dPY : BitVec 64 → Prop) (R : Mem 64 → Prop) : Prop :=
  ∀ (stF : PoolState) (mF : Mem 64),
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar scrPtr scrCap ⋆
     WithDom (FmpzPolyAtCap stF xPtr Px allocX) dPX ⋆ AcbAt stF (xPtr + 24#64) encX ⋆
     WithDom (FmpzPolyAtCap stF yPtr Py allocY) dPY ⋆ AcbAt stF (yPtr + 24#64) encY ⋆ R) mF →
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar scrPtr scrCap ⋆
     QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF

theorem eq_repack_xy {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly}
    {encX encY : AcbVal} {zx zy : CComplex}
    {dX dY dPX dPY dEX dEY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnePtr : xPtr ≠ yPtr) (hPxNe : Px ≠ []) (hPxRt : evalZPolyC Px zx = (0, 0))
    (hPxCn : encX.contains zx) (hPxUn : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdXEq : ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hPyNe : Py ≠ []) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hPyCn : encY.contains zy) (hPyUn : ∀ w, encY.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hdYEq : ∀ k, dY k ↔ dPY k ∨ dEY k)
    (hu2 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R) m) :
    EqRepackXY ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      ar Px Py encX encY zx zy dX dY dPX dPY R := by
  have hDomEX : (WithDom (AcbSlot (xPtr + 24#64)) dEX ⋆ _) m :=
    q_withDom_acbSlot_of_at (fperm% hu2 : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
  have hDomEY : (WithDom (AcbSlot (yPtr + 24#64)) dEY ⋆ _) m :=
    q_withDom_acbSlot_of_at (fperm% hu2 : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m)
  intro stF mF hmF
  have hEX := q_eq_withDom_acbSlot_to_at hDomEX
    (fperm% hmF : (AcbAt stF (xPtr + 24#64) encX ⋆ _) mF)
  have hEY := q_eq_withDom_acbSlot_to_at hDomEY
    (fperm% hEX : (AcbAt stF (yPtr + 24#64) encY ⋆ _) mF)
  have hIX := qqbarIsoAt_withDom_pack (m := mF) hPxNe hPxRt hPxCn hPxUn (fperm% hEY)
  have hIY := qqbarIsoAt_withDom_pack (m := mF) hPyNe hPyRt hPyCn hPyUn (fperm% hIX)
  rw [withDom_congr (fun k => (hdXEq k).symm), withDom_congr (fun k => (hdYEq k).symm)] at hIY
  unfold QqbarCmpPairDom; simp only [hnePtr, ↓reduceIte]; exact fperm% hIY

@[expose] def EqJoinInv (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64)
    (scrCap allocX allocY : Nat) (st : PoolState) (ar : ArenaState) (Px Py : FmpzPoly)
    (encX encY : AcbVal) (zx zy : CComplex) (dPX dPY : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (eqJ : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (stJ : PoolState) (arJ : ArenaState) (dDead : BitVec 64 → Prop),
    (eqJ = 0#64 ∨ eqJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧
    arJ.bufPtr = ar.bufPtr ∧ arJ.cap = ar.cap ∧ ar.top ≤ arJ.top ∧
    (∀ k,
      (dDead k ∨ arJ.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k) ∧
    (eqJ = 1#64 → zx = zy) ∧
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ scrPtr scrCap ⋆
     MemDom dDead ⋆ MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap stJ xPtr Px allocX) dPX ⋆ AcbAt stJ (xPtr + 24#64) encX ⋆
     WithDom (FmpzPolyAtCap stJ yPtr Py allocY) dPY ⋆ AcbAt stJ (yPtr + 24#64) encY ⋆ R) mJ

@[expose] def EqScrJoin (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64)
    (scrCap allocX allocY : Nat) (st : PoolState) (ar ar3 : ArenaState) (Px Py : FmpzPoly)
    (encX encY : AcbVal) (zx zy : CComplex) (dG dQX dQY dPX dPY : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (eqS : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ (stS : PoolState) (used : Nat),
    (eqS = 0#64 ∨ eqS = 1#64) ∧ stS.Wf ∧ st.Extends stS ∧ used ≤ scrCap ∧
    (eqS = 1#64 → zx = zy) ∧
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stS ar3
      (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
     MemDom (fun k => (dG k ∨ dQX k) ∨ dQY k) ⋆ MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap stS xPtr Px allocX) dPX ⋆ AcbAt stS (xPtr + 24#64) encX ⋆
     WithDom (FmpzPolyAtCap stS yPtr Py allocY) dPY ⋆ AcbAt stS (yPtr + 24#64) encY ⋆ R) mS

theorem eq_ovl_fail {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st st1 : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dX dY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]}
    (hQ : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m')
    (hRepackXY :
      EqRepackXY ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      ar Px Py encX encY zx zy dX dY dPX dPY R)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hm1 : (AcbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr ar ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R) m1) :
    Q (0#64, ()) m1 := by
  have hctx1 := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (fperm% [AcbCtxPtrs] hm1)
  fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExt1] at hctx1
  exact hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1 (fun h =>
    absurd h (by decide)) (hRepackXY st1 m1 (fperm% hctx1))

theorem eq_alloc_3zp_fail {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY nG nX nY : Nat} {st st1 : PoolState} {ar ar3 : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG0 dQX0 dQY0 dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (hwfAr3 : ar3.Wf)
    (hBuf3 : ar3.bufPtr = ar.bufPtr) (hCap3 : ar3.cap = ar.cap) (hTop3 : ar.top ≤ ar3.top)
    (hcov3 : ∀ k, (((dG0 k ∨ dQX0 k) ∨ dQY0 k) ∨ ar3.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hm4 : (OptZpSlot gPtr nG dG0 ⋆ OptZpSlot qxPtr nX dQX0 ⋆ OptZpSlot qyPtr nY dQY0 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar3 ⋆ region scrPtr scrCap ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆
      AcbAt st1 (yPtr + 24#64) encY ⋆ R) m4) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m4 := by
  fsep_apply! [optZpSlot_to_memDom] at hm4
  have hm12 := q_factor_memDom_merge (fperm% hm4 : (MemDom dG0 ⋆ MemDom dQX0 ⋆ _) m4)
  have hm123 :=
    q_factor_memDom_merge (fperm% hm12 : (MemDom (fun k => dG0 k ∨ dQX0 k) ⋆ MemDom dQY0 ⋆ _) m4)
  have hctx := qqbarCtxPtrs_pack (m := m4) hcap58 hscrPos hscrFit (fperm% hm123)
  exact ⟨st1, ar3, fun k => (dG0 k ∨ dQX0 k) ∨ dQY0 k, Or.inl rfl, hwf1, hExt1, hwfAr3,
    hBuf3, hCap3, hTop3, hcov3, fun h => absurd h (by decide), fperm% hctx⟩

theorem eq_exit400 {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st stB : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {eqB : BitVec 64} {mB : Mem 64}
    (h400Le : 400 ≤ scrCap) (h01B : eqB = 0#64 ∨ eqB = 1#64) (hwfB : stB.Wf)
    (hExtB : st.Extends stB) (hSndB : eqB = 1#64 → zx = zy)
    (hmB : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stB ar3 G Qx Qy Px Py
      vw0 vw1 encX encY dG dQX dQY ar.retired dPX dPY R mB) :
    EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R eqB mB := by
  unfold EqLoopMem at hmB
  have s0 := q_acbAt_to_slot_sep (fperm% hmB : (AcbAt stB scrPtr vw0 ⋆ _) mB)
  have s1 := q_acbAt_to_slot_sep (fperm% s0 : (AcbAt stB (scrPtr + 80#64) vw1 ⋆ _) mB)
  have r400 := eq_collapse400 (p := scrPtr) (m := mB) (fperm% s1)
  fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := qxPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := qyPtr)] at r400
  have dm1 := q_factor_memDom_merge (fperm% r400 : (MemDom dG ⋆ MemDom dQX ⋆ _) mB)
  have dm2 :=
    q_factor_memDom_merge (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) mB)
  exact ⟨stB, 400, h01B, hwfB, hExtB, h400Le, hSndB, fperm% dm2⟩

theorem eq_hw0_fail {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwf5 : st5.Wf) (hExt15 : st.Extends st5)
    (hm9 : (ArbCtxPtrs arbPtr poolPtr st5 scrPtr scrCap ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr ar3 ⋆ WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆
      WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
        WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆
      AcbAt st5 (xPtr + 24#64) encX ⋆ WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆
      AcbAt st5 (yPtr + 24#64) encY ⋆ R) m9) :
    EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R 0#64 m9 := by
  obtain ⟨_, _, _, hm9c⟩ := arbCtxPtrs_to_acbCtx (fperm% hm9)
  have hctx9 := qqbarCtxPtrs_pack (m := m9) hcap58 hscrPos hscrFit (fperm% [AcbCtxPtrs] hm9c)
  fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := qxPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := qyPtr)] at hctx9
  have dm1 := q_factor_memDom_merge (fperm% hctx9 : (MemDom dG ⋆ MemDom dQX ⋆ _) m9)
  have dm2 :=
    q_factor_memDom_merge (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) m9)
  exact ⟨st5, 0, Or.inl rfl, hwf5, hExt15, Nat.zero_le _, fun h => absurd h (by decide), by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
    exact fperm% dm2⟩

theorem eq_fail_dy {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 st4 st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwf5 : st5.Wf) (hExt15 : st.Extends st5) (hExt1to5 : st1.Extends st5) (hExt4to5 :
      st4.Extends st5)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hm8 :
      (WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆ WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆
        FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 ar3 ⋆
      WithDom (FmpzPolyAtCap st4 qxPtr Qx lenX) dQX ⋆
        WithDom (FmpzPolyAtCap st4 xPtr Px allocX) dPX ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m8) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m8 := by
  obtain ⟨hwfAr3, hBuf3, hCap3, hTop3, hcov3⟩ := hAr3
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := xPtr) hExt4to5,
    q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := qxPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := qyPtr)] at hm8
  fsep_apply! [q_acbAt_mono hExt1to5] at hm8
  have dm1 := q_factor_memDom_merge (fperm% hm8 : (MemDom dG ⋆ MemDom dQX ⋆ _) m8)
  have dm2 :=
    q_factor_memDom_merge (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) m8)
  have hctx8 := q_factor_qqbarCtx_of_polyCtx (m := m8) hcap58 hscrPos hscrFit (fperm% dm2)
  exact ⟨st5, ar3, fun k => (dG k ∨ dQX k) ∨ dQY k, Or.inl rfl, hwf5, hExt15, hwfAr3,
    hBuf3, hCap3, hTop3, hcov3, fun h => absurd h (by decide), fperm% hctx8⟩

theorem eq_fail_g_2slot {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 stX stY stF : PoolState} {ar ar3 :
      ArenaState}
    {G Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (hExt1F : st1.Extends stF)
    (hExtXF : stX.Extends stF) (hExtYF : stY.Extends stF)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hmF :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr stF ar3 ⋆
        WithDom (FmpzPolyAtCap stF gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap stX xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap stY yPtr Py allocY) dPY ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) mF) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 mF := by
  obtain ⟨hwfAr3, hBuf3, hCap3, hTop3, hcov3⟩ := hAr3
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := xPtr) hExtXF,
    q_fmpzPolyAtCap_withDom_mono (p := yPtr) hExtYF,
    q_factor_fmpzPolyAtCap_to_memDom (p := gPtr)] at hmF
  fsep_apply! [q_acbAt_mono hExt1F, q_factor_fmpzPolySlotCap_to_memDom] at hmF
  have dm1 := q_factor_memDom_merge (fperm% hmF : (MemDom dG ⋆ MemDom dQX ⋆ _) mF)
  have dm2 :=
    q_factor_memDom_merge (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) mF)
  have hctx := q_factor_qqbarCtx_of_polyCtx (m := mF) hcap58 hscrPos hscrFit (fperm% dm2)
  exact ⟨stF, ar3, fun k => (dG k ∨ dQX k) ∨ dQY k, Or.inl rfl, hwfF, hExtF, hwfAr3,
    hBuf3, hCap3, hTop3, hcov3, fun h => absurd h (by decide), fperm% hctx⟩

theorem eq_fail_3slot {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 stX stY stF : PoolState} {ar ar3 :
      ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfF : stF.Wf) (hExtF : st.Extends stF) (hExt1F : st1.Extends stF)
    (hExtXF : stX.Extends stF) (hExtYF : stY.Extends stF)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hmF :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr stF ar3 ⋆ WithDom (FmpzPolySlotCap gPtr lenG) dG ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap stX xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap stY yPtr Py allocY) dPY ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) mF) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 mF := by
  obtain ⟨hwfAr3, hBuf3, hCap3, hTop3, hcov3⟩ := hAr3
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := xPtr) hExtXF,
    q_fmpzPolyAtCap_withDom_mono (p := yPtr) hExtYF] at hmF
  fsep_apply! [q_acbAt_mono hExt1F, q_factor_fmpzPolySlotCap_to_memDom] at hmF
  have dm1 := q_factor_memDom_merge (fperm% hmF : (MemDom dG ⋆ MemDom dQX ⋆ _) mF)
  have dm2 :=
    q_factor_memDom_merge (fperm% dm1 : (MemDom (fun k => dG k ∨ dQX k) ⋆ MemDom dQY ⋆ _) mF)
  have hctx := q_factor_qqbarCtx_of_polyCtx (m := mF) hcap58 hscrPos hscrFit (fperm% dm2)
  exact ⟨stF, ar3, fun k => (dG k ∨ dQX k) ∨ dQY k, Or.inl rfl, hwfF, hExtF, hwfAr3,
    hBuf3, hCap3, hTop3, hcov3, fun h => absurd h (by decide), fperm% hctx⟩

theorem eq_split_qy {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr w1Ptr :
  BitVec 64}
    {scrCap allocG allocQX allocQY allocX allocY : Nat} {ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hw1p : w1Ptr = scrPtr + 80#64)
    (st0 : PoolState) (m0 : Mem 64)
    (hm0 : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st0 ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m0) :
    ∃ F : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st1 m1,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
         AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st1 qyPtr Qy allocQY) dQY ⋆
         AcbAt st1 w1Ptr vw1 ⋆ F st1) m1 →
        EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
          allocG allocQX allocQY allocX allocY st1 ar3 G Qx Qy Px Py vw0 vw1 encX encY
          dG dQX dQY dRet dPX dPY R m1) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st0 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st0 qyPtr Qy allocQY) dQY ⋆
       AcbAt st0 w1Ptr vw1 ⋆ F st0) m0 :=
  ⟨fun st1 => AcbAt st1 scrPtr vw0 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
    WithDom (FmpzPolyAtCap st1 gPtr G allocG) dG ⋆
      WithDom (FmpzPolyAtCap st1 qxPtr Qx allocQX) dQX ⋆
    MemDom dRet ⋆ WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
    WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R,
   fun _ _ _ hE h => eq_split_mono_aux hE h,
   fun _ _ h => by dsimp only at h; rw [hw1p] at h; exact fperm% [EqLoopMem] h,
   by dsimp only; rw [hw1p]; exact fperm% [EqLoopMem] hm0⟩

theorem eq_split_qx {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr wPtr :
  BitVec 64}
    {scrCap allocG allocQX allocQY allocX allocY : Nat} {ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hwEq : wPtr = scrPtr)
    (st0 : PoolState) (m0 : Mem 64)
    (hm0 : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st0 ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m0) :
    ∃ F : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st1 m1,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
         AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st1 qxPtr Qx allocQX) dQX ⋆
         AcbAt st1 wPtr vw0 ⋆ F st1) m1 →
        EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
          allocG allocQX allocQY allocX allocY st1 ar3 G Qx Qy Px Py vw0 vw1 encX encY
          dG dQX dQY dRet dPX dPY R m1) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st0 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st0 qxPtr Qx allocQX) dQX ⋆
       AcbAt st0 wPtr vw0 ⋆ F st0) m0 :=
  ⟨fun st1 =>
    AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
    WithDom (FmpzPolyAtCap st1 gPtr G allocG) dG ⋆
      WithDom (FmpzPolyAtCap st1 qyPtr Qy allocQY) dQY ⋆
    MemDom dRet ⋆ WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
    WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R,
   fun _ _ _ hE h => eq_split_mono_aux hE h,
   fun _ _ h => by dsimp only at h; rw [hwEq] at h; exact fperm% [EqLoopMem] h,
   by dsimp only; rw [hwEq]; exact fperm% [EqLoopMem] hm0⟩

theorem eq_split_gw1 {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr w1Ptr :
  BitVec 64}
    {scrCap allocG allocQX allocQY allocX allocY : Nat} {ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hw1p : w1Ptr = scrPtr + 80#64)
    (st0 : PoolState) (m0 : Mem 64)
    (hm0 : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st0 ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m0) :
    ∃ F : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st1 m1,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
         AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st1 gPtr G allocG) dG ⋆
         AcbAt st1 w1Ptr vw1 ⋆ F st1) m1 →
        EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
          allocG allocQX allocQY allocX allocY st1 ar3 G Qx Qy Px Py vw0 vw1 encX encY
          dG dQX dQY dRet dPX dPY R m1) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st0 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st0 gPtr G allocG) dG ⋆
       AcbAt st0 w1Ptr vw1 ⋆ F st0) m0 :=
  ⟨fun st1 => AcbAt st1 scrPtr vw0 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
    WithDom (FmpzPolyAtCap st1 qxPtr Qx allocQX) dQX ⋆
      WithDom (FmpzPolyAtCap st1 qyPtr Qy allocQY) dQY ⋆
    MemDom dRet ⋆ WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
    WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R,
   fun _ _ _ hE h => eq_split_mono_aux hE h,
   fun _ _ h => by dsimp only at h; rw [hw1p] at h; exact fperm% [EqLoopMem] h,
   by dsimp only; rw [hw1p]; exact fperm% [EqLoopMem] hm0⟩

theorem eq_split_gw0 {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr wPtr :
  BitVec 64}
    {scrCap allocG allocQX allocQY allocX allocY : Nat} {ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dRet dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hwEq : wPtr = scrPtr)
    (st0 : PoolState) (m0 : Mem 64)
    (hm0 : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
      allocG allocQX allocQY allocX allocY st0 ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dRet dPX dPY R m0) :
    ∃ F : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st1 m1,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
         AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st1 gPtr G allocG) dG ⋆
         AcbAt st1 wPtr vw0 ⋆ F st1) m1 →
        EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr scrCap
          allocG allocQX allocQY allocX allocY st1 ar3 G Qx Qy Px Py vw0 vw1 encX encY
          dG dQX dQY dRet dPX dPY R m1) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st0 ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
       AcbSlot (scrPtr + 160#64) ⋆ WithDom (FmpzPolyAtCap st0 gPtr G allocG) dG ⋆
       AcbAt st0 wPtr vw0 ⋆ F st0) m0 :=
  ⟨fun st1 =>
    AcbAt st1 (scrPtr + 80#64) vw1 ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
    WithDom (FmpzPolyAtCap st1 qxPtr Qx allocQX) dQX ⋆
      WithDom (FmpzPolyAtCap st1 qyPtr Qy allocQY) dQY ⋆
    MemDom dRet ⋆ WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
    WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R,
   fun _ _ _ hE h => eq_split_mono_aux hE h,
   fun _ _ h => by dsimp only at h; rw [hwEq] at h; exact fperm% [EqLoopMem] h,
   by dsimp only; rw [hwEq]; exact fperm% [EqLoopMem] hm0⟩

theorem eq_short_circuit_linear {Γ : Env}
    (hPolyEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dX dY dPX dPY dEX dEY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwfSt : st.Wf) (hPxNorm : zPolyIsNormal Px)
    (hPxRt : evalZPolyC Px zx = (0, 0)) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hltX : Px.length < 2 ^ 58) (hltY : Py.length < 2 ^ 58)
    (hx2 : BitVec.ofNat 64 Px.length = 2#64) (hy2 : BitVec.ofNat 64 Py.length = 2#64)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hQ : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m')
    (hctxU : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ R) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_equal"
      (Arg.var poolPtr, Arg.var xPtr, Arg.var yPtr, ())
      fun rc => Expr.ret (Arg.var rc.fst, ())) m := by
  have hlenX : Px.length = 2 := by
    have := congrArg BitVec.toNat hx2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hlenY : Py.length = 2 := by
    have := congrArg BitVec.toNat hy2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hmPxAt := withDom_elim (fperm% hctxU : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
  have hmPyAt := withDom_elim
    (fperm% hmPxAt : (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m)
  fsep_apply! [fmpzPolyAtCap_to_at] at hmPyAt
  refine wp_call_spec hPolyEq ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, Py, _, hwfSt, fperm% hmPyAt, ?_⟩
  fsteps_straight
  by_cases hpeq : Px = Py
  · simp only [hpeq, ↓reduceIte]
    refine hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) (fun _ => ?_) hm
    subst hpeq
    rcases Px with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlenX
    have hc1Nz : c1 ≠ 0 := by have := zPolyIsNormal_last_ne_zero hPxNorm (by simp); simpa using this
    rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1Nz] at hPxRt hPyRt
    exact hPxRt.trans hPyRt.symm
  · simp only [hpeq, ↓reduceIte]
    exact hQ 0#64 st m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) hm

theorem eq_bin_gcd_pre {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap allocX allocY : Nat} {st1 : PoolState} {ar ar3 : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {dG0 dQX0 dQY0 dPX dPY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {maxl : BitVec 64} {m4 : Mem 64}
    (hgNz : gPtr ≠ 0#64) (hqxNz : qxPtr ≠ 0#64) (hqyNz : qyPtr ≠ 0#64)
    (hmaxEq : maxl.toNat = max Px.length Py.length)
    (hltX : Px.length < 2 ^ 58) (hltY : Py.length < 2 ^ 58) (hPxNe : Px ≠ []) (hPyNe : Py ≠ [])
    (hm4 : (OptZpSlot gPtr (if maxl.toNat = 0 then 1 else maxl.toNat) dG0 ⋆
      OptZpSlot qxPtr (if (BitVec.ofNat 64 Px.length).toNat =
        0 then 1 else (BitVec.ofNat 64 Px.length).toNat) dQX0 ⋆
      OptZpSlot qyPtr (if (BitVec.ofNat 64 Py.length).toNat =
        0 then 1 else (BitVec.ofNat 64 Py.length).toNat) dQY0 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar3 ⋆ region scrPtr scrCap ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆
      AcbAt st1 (yPtr + 24#64) encY ⋆ R) m4) :
    ∃ (lenG lenX lenY : Nat),
      lenG < 2 ^ 58 ∧ lenX < 2 ^ 58 ∧ lenY < 2 ^ 58 ∧
      max Px.length Py.length ≤ lenG ∧ Px.length ≤ lenX ∧ Py.length ≤ lenY ∧
      gPtr ≠ xPtr ∧ gPtr ≠ yPtr ∧ xPtr ≠ yPtr ∧
      loadVal m4 i64 ctx = some polyPtr ∧
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar3 ⋆
       WithDom (FmpzPolySlotCap gPtr lenG) dG0 ⋆
       WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
       WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆
       WithDom (FmpzPolySlotCap qxPtr lenX) dQX0 ⋆
       WithDom (FmpzPolySlotCap qyPtr lenY) dQY0 ⋆
       AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆
       cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
       cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       region scrPtr scrCap ⋆ MemDom ar.retired ⋆ R) m4 := by
  obtain ⟨_, wsG, hwsGLen, hm4a⟩ :=
    optZpSlot_unpack_ne hgNz (fperm% hm4 : (OptZpSlot gPtr _ dG0 ⋆ _) m4)
  obtain ⟨_, wsX, hwsXLen, hm4b⟩ :=
    optZpSlot_unpack_ne hqxNz (fperm% hm4a : (OptZpSlot qxPtr _ dQX0 ⋆ _) m4)
  obtain ⟨_, wsY, hwsYLen, hm4c⟩ :=
    optZpSlot_unpack_ne hqyNz (fperm% hm4b : (OptZpSlot qyPtr _ dQY0 ⋆ _) m4)
  have hPxPos : 1 ≤ Px.length := List.length_pos_iff.mpr hPxNe
  have hPyPos : 1 ≤ Py.length := List.length_pos_iff.mpr hPyNe
  have hwsGLt : wsG.length < 2 ^ 58 := by rw [hwsGLen]; rw [hmaxEq]; split <;> omega
  have hwsXLt : wsX.length < 2 ^ 58 := by
    rw [hwsXLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hwsYLt : wsY.length < 2 ^ 58 := by
    rw [hwsYLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hwsGGe : max Px.length Py.length ≤ wsG.length := by rw [hwsGLen, hmaxEq]; split <;> omega
  have hwsXGe : Px.length ≤ wsX.length := by
    rw [hwsXLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hwsYGe : Py.length ≤ wsY.length := by
    rw [hwsYLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  fsep_apply! [q_factor_fmpzPolyBufAt_to_slotCap] at hm4c
  obtain ⟨hneGX, hneGY, hneXY, hBinGcd⟩ := q_factor_binCapPre_disj
    (fperm% hm4c : (WithDom (FmpzPolySlotCap gPtr wsG.length) dG0 ⋆
      WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
      WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ _) m4)
  unfold FmpzPolyBinCapPre at hBinGcd; simp only [hneGX, hneGY, hneXY, ↓reduceIte] at hBinGcd
  exact ⟨wsG.length, wsX.length, wsY.length, hwsGLt, hwsXLt, hwsYLt, hwsGGe, hwsXGe, hwsYGe,
    hneGX, hneGY, hneXY, loadVal_cell64 (fperm% hBinGcd), fperm% [FlintPolyCtxPtrs] hBinGcd⟩

theorem eq_post_pp_prep {polyPtr poolPtr arenaPtr xPtr gPtr qxPtr : BitVec 64}
    {lenG lenX allocX : Nat} {st2 st3 : PoolState} {ar3 : ArenaState}
    {G Px : FmpzPoly} {dG dQX dPX : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m6 : Mem 64}
    (hExt3 : st2.Extends st3) (hInfoG : zPolyIsNormal G ∧ G.length ≤ lenG ∧
      loadVal m6 i64 (gPtr + 8#64) = some (BitVec.ofNat 64 G.length))
    (hGLt : lenG < 2 ^ 58) (hgGt1 : (1 : BitVec 64).toNat < (BitVec.ofNat 64 G.length).toNat)
    (hm6 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
        WithDom (FmpzPolyAtCap st3 gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
        R') m6) :
    1 < G.length ∧ qxPtr ≠ xPtr ∧ qxPtr ≠ gPtr ∧ xPtr ≠ gPtr ∧
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆ WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st3 xPtr Px allocX) dPX ⋆ WithDom (FmpzPolyAtCap st3 gPtr G lenG) dG ⋆
        R') m6 := by
  have hG1 : 1 < G.length := by
    have := hInfoG.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hgGt1; exact hgGt1
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := xPtr) hExt3] at hm6
  obtain ⟨hneQX, hneQG, hneXG, hBinDx⟩ := q_factor_binCapPre_disj
    (fperm% hm6 : (WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st3 xPtr Px allocX) dPX ⋆ WithDom (FmpzPolyAtCap st3 gPtr G lenG) dG ⋆
        _) m6)
  unfold FmpzPolyBinCapPre at hBinDx; simp only [hneQX, hneQG, hneXG, ↓reduceIte] at hBinDx
  exact ⟨hG1, hneQX, hneQG, hneXG, fperm% hBinDx⟩

theorem eq_post_dy_prep {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st1 st4 st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hExt1to5 : st1.Extends st5) (hExt4to5 : st4.Extends st5) (hExt5 : st4.Extends st5)
    (hm8 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 ar3 ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆
        WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st4 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st4 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m8) :
    zPolyIsNormal Qx ∧ zPolyIsNormal Qy ∧
    loadVal m8 i64 (arbPtr + 8#64) = some scrPtr ∧
    loadVal m8 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) ∧
    (ArbCtxPtrs arbPtr poolPtr st5 scrPtr scrCap ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m8 := by
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := xPtr) hExt5,
    q_fmpzPolyAtCap_withDom_mono (p := qxPtr) hExt4to5] at hm8
  fsep_apply! [q_acbAt_mono hExt1to5] at hm8
  have hctx8 := q_factor_qqbarCtx_of_polyCtx (m := m8) hcap58 hscrPos hscrFit (fperm% hm8)
  have hQxNorm : zPolyIsNormal Qx :=
    (q_eq_poly_info (fperm% hctx8 : (WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆ _) m8)).1
  have hQyNorm : zPolyIsNormal Qy :=
    (q_eq_poly_info (fperm% hctx8 : (WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ _) m8)).1
  obtain ⟨_, _, _, hu8⟩ := qqbarCtxPtrs_unpack (fperm% hctx8)
  have hu8Arb := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (fperm% [AcbCtxPtrs] hu8 :
    (AcbCtxPtrs arbPtr poolPtr st5 scrPtr scrCap ⋆
      (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R)) m8)
  exact ⟨hQxNorm, hQyNorm, loadVal_cell64 (fperm% hu8), loadVal_cell64 (fperm% hu8), fperm% hu8Arb⟩

theorem eq_hull_sound_exit {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st stY stD : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY vHull vD : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mD : Mem 64}
    (h400Le : 400 ≤ scrCap) (hwfD : stD.Wf) (hExtY : st.Extends stY) (hExtD : stY.Extends stD)
    (hPxNe : Px ≠ []) (hPyNe : Py ≠ [])
    (hMulQx : zPolyMul Qx G = Px) (hMulQy : zPolyMul Qy G = Py)
    (hPxRt : evalZPolyC Px zx = (0, 0)) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hc0 : vw0.contains zx) (hc1 : vw1.contains zy)
    (hxOkSnd : Qx.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, vw0.contains w → ev.contains (evalZPolyComplex Qx w)) ∧ ¬ ev.contains (0, 0))
    (hyOkSnd : Qy.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, vw1.contains w → ev.contains (evalZPolyComplex Qy w)) ∧ ¬ ev.contains (0, 0))
    (hQxNorm : zPolyIsNormal Qx) (hQyNorm : zPolyIsNormal Qy)
    (hsub0 : ∀ w : CComplex, vw0.contains w → vHull.contains w)
    (hsub1 : ∀ w : CComplex, vw1.contains w → vHull.contains w)
    (hD : ∀ w : CComplex, vHull.contains w → vD.contains (evalZPolyComplex (zPolyDeriv G) w))
    (hNoZ : ¬ vD.contains (0, 0))
    (hmD : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stD ar3 G Qx Qy Px Py
      vw0 vw1 encX encY dG dQX dQY ar.retired dPX dPY R mD) :
    EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R 1#64 mD :=
  eq_exit400 h400Le (Or.inr rfl) hwfD (PoolState.Extends.trans hExtY hExtD)
    (fun _ => qqbar_equal_general_sound hPxNe hPyNe hMulQx hMulQy
      (by rwa [← evalZPolyC_eq_evalZPolyComplex]) (by rwa [← evalZPolyC_eq_evalZPolyComplex])
      hc0 hc1 hxOkSnd hyOkSnd hQxNorm hQyNorm hsub0 hsub1 hD hNoZ) hmD

@[expose] def EqWhileInv (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64)
    (scrCap lenG lenX lenY allocX allocY : Nat) (st : PoolState) (ar ar3 : ArenaState)
    (G Qx Qy Px Py : FmpzPoly) (encX encY : AcbVal) (zx zy : CComplex)
    (dG dQX dQY dPX dPY : BitVec 64 → Prop) (R : Mem 64 → Prop) (pr : BitVec 64) (mL : Mem 64) :
      Prop :=
  ∃ (stL : PoolState) (vw0 vw1 : AcbVal),
    stL.Wf ∧ st.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
    vw0.contains zx ∧ (∀ w : CComplex, vw0.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
    vw1.contains zy ∧ (∀ w : CComplex, vw1.contains w → evalZPolyC Py w = (0, 0) → w = zy) ∧
    EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stL ar3 G Qx Qy Px Py
      vw0 vw1 encX encY dG dQX dQY ar.retired dPX dPY R mL

@[expose] def EqLoopInvSt (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64)
    (scrCap lenG lenX lenY allocX allocY : Nat) (st : PoolState) (ar ar3 : ArenaState)
    (G Qx Qy Px Py : FmpzPoly) (vw0 vw1 encX encY : AcbVal)
    (dG dQX dQY dPX dPY : BitVec 64 → Prop) (R : Mem 64 → Prop) (mS : Mem 64) : Prop :=
  ∃ stS : PoolState, stS.Wf ∧ st.Extends stS ∧
    EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stS ar3 G Qx Qy Px Py
      vw0 vw1 encX encY dG dQX dQY ar.retired dPX dPY R mS

@[expose] def EqOkInv (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64)
    (scrCap lenG lenX lenY allocX allocY : Nat) (st : PoolState) (ar ar3 : ArenaState)
    (G Qx Qy Px Py Qpoly : FmpzPoly) (vw vw0 vw1 encX encY : AcbVal)
    (dG dQX dQY dPX dPY : BitVec 64 → Prop) (R : Mem 64 → Prop) (ok : BitVec 64) (mO : Mem 64) :
      Prop :=
  ∃ stO : PoolState, stO.Wf ∧ st.Extends stO ∧
    (ok ≠ 0#64 → Qpoly.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, vw.contains w → ev.contains (evalZPolyComplex Qpoly w)) ∧ ¬ ev.contains (0,
        0)) ∧
    EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stO ar3 G Qx Qy Px Py
      vw0 vw1 encX encY dG dQX dQY ar.retired dPX dPY R mO

theorem eq_enter_general {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st st1 : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 :
      Mem 64}
    (hwfAr : ar.Wf) (hExt1 : st.Extends st1) (hcap58 : scrCap < 2 ^ 58)
    (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hm1 :
      (AcbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ cell64 ctx polyPtr ⋆
        cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R) m1) :
    ar.clearRetired.Wf ∧
    loadVal m1 i64 ctx = some polyPtr ∧
    loadVal m1 i64 (polyPtr + 8#64) = some arenaPtr ∧
    loadVal m1 i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
    loadVal m1 i64 (xPtr + 8#64) = some (BitVec.ofNat 64 Px.length) ∧
    loadVal m1 i64 (yPtr + 8#64) = some (BitVec.ofNat 64 Py.length) ∧
    (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
      FlintArenaAt arenaPtr ar.clearRetired ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ R) m1 := by
  have hctx1 := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit (fperm% [AcbCtxPtrs] hm1)
  fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExt1] at hctx1
  have hEnt := qqbarCtxPtrs_enter_frame (fperm% hctx1)
  obtain ⟨_, _, _, huE⟩ := qqbarCtxPtrs_unpack (fperm% hEnt)
  have hldTop := q_factor_flintArena_load_top (fperm% huE)
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLX1, _, _⟩ := fmpzPolyAtCap_reads (m := m1)
    (withDom_elim (fperm% huE : (WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ _) m1))
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLY1, _, _⟩ := fmpzPolyAtCap_reads (m := m1)
    (withDom_elim (fperm% huE : (WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ _) m1))
  exact ⟨ArenaState.Wf.clearRetired hwfAr, loadVal_cell64 (fperm% huE),
    loadVal_cell64 (fperm% huE), hldTop, hldLX1, hldLY1, fperm% huE⟩

theorem eq_cov3_combine
    {ar ar1 ar2 ar3 : ArenaState} {dG0 dQX0 dQY0 : BitVec 64 → Prop}
    (hwfAr2 : ar2.Wf) (hwfAr3 : ar3.Wf)
    (hExt1 : ar.clearRetired.Extends ar1) (hExt2 : ar1.Extends ar2) (hExt3 : ar2.Extends ar3)
    (hcovG : ∀ k,
      (dG0 k ∨ ar1.retired k) ↔ ar.clearRetired.retired k ∨
        inRange (ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top) (ar1.top -
          ar.clearRetired.top) k)
    (hcovQX : ∀ k,
      (dQX0 k ∨ ar2.retired k) ↔ ar1.retired k ∨
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (ar2.top - ar1.top) k)
    (hcovQY : ∀ k,
      (dQY0 k ∨ ar3.retired k) ↔ ar2.retired k ∨
        inRange (ar2.bufPtr + BitVec.ofNat 64 ar2.top) (ar3.top - ar2.top) k) :
    ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
    (∀ k,
      (((dG0 k ∨ dQX0 k) ∨ dQY0 k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k) := by
  refine ⟨hExt3.1.trans (hExt2.1.trans hExt1.1), hExt3.2.1.trans (hExt2.2.1.trans hExt1.2.1),
    Nat.le_trans hExt1.2.2.1 (Nat.le_trans hExt2.2.2.1 hExt3.2.2.1), fun k => ?_⟩
  have h := optZp_combine hwfAr3 (ArenaState.Extends.trans hExt1 hExt2) hExt3
    (optZp_combine hwfAr2 hExt1 hExt2 hcovG hcovQX) hcovQY k
  simpa [ArenaState.clearRetired] using h

theorem eq_post_dx_prep {polyPtr poolPtr arenaPtr yPtr gPtr qyPtr : BitVec 64}
    {lenG lenY allocY : Nat} {st2 st3 st4 : PoolState} {ar3 : ArenaState}
    {G Py : FmpzPoly} {dG dQY dPY : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m7 : Mem 64}
    (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4)
    (hm7 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar3 ⋆
        WithDom (FmpzPolyAtCap st4 gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆ WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
        R') m7) :
    qyPtr ≠ yPtr ∧ qyPtr ≠ gPtr ∧ yPtr ≠ gPtr ∧
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar3 ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st4 yPtr Py allocY) dPY ⋆ WithDom (FmpzPolyAtCap st4 gPtr G lenG) dG ⋆
        R') m7 := by
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := yPtr) (PoolState.Extends.trans hExt3 hExt4)] at hm7
  obtain ⟨hneQY, hneQYG, hneYG, hBinDy⟩ := q_factor_binCapPre_disj
    (fperm% hm7 : (WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st4 yPtr Py allocY) dPY ⋆ WithDom (FmpzPolyAtCap st4 gPtr G lenG) dG ⋆
        _) m7)
  unfold FmpzPolyBinCapPre at hBinDy; simp only [hneQY, hneQYG, hneYG, ↓reduceIte] at hBinDy
  exact ⟨hneQY, hneQYG, hneYG, fperm% hBinDy⟩

theorem eq_prep400 {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr wPtr :
  BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwEq : wPtr = scrPtr) (h400Le :
      (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) + 7) / 8) * 8 ≤
        scrCap)
    (hm9 :
      (ArbCtxPtrs arbPtr poolPtr st5 (scrPtr +
        BitVec.ofNat 64
          (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) +
            7) / 8 * 8))
        (scrCap -
          (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) +
            7) / 8 * 8)) ⋆
      region scrPtr
        (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) + 7) / 8 * 8) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m9) :
    400 ≤ scrCap ∧
    (scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧ (scrPtr + 400#64).toNat +
      (scrCap - 400) < 2 ^ 64) ∧
    wPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80 = scrPtr + 80#64 ∧
    (AcbCtxPtrs arbPtr poolPtr st5 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m9 := by
  have h400Al :
    (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) + 7) / 8) * 8 =
      400 := by decide
  rw [h400Al] at h400Le hm9
  have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h400Le
  have hm9s := eq_split400 (p := scrPtr) (m := m9) (fperm% hm9)
  have hw1p : wPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80 = scrPtr + 80#64 := by
    rw [hwEq, show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by decide]
  obtain ⟨_, _, _, hm9c⟩ := arbCtxPtrs_to_acbCtx (fperm% hm9s)
  exact ⟨h400Le, hs1, hw1p, fperm% hm9c⟩

theorem eq_loop_init_post {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m11 : Mem 64}
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧ (scrPtr + 400#64).toNat +
      (scrCap - 400) < 2 ^ 64)
    (hwf5 : st5.Wf) (hExt15 : st.Extends st5)
    (hPxCn : encX.contains zx) (hPxUn : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hPyCn : encY.contains zy) (hPyUn : ∀ w, encY.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hm11 : (ArbCtxPtrs arbPtr poolPtr st5 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbAt st5 scrPtr encX ⋆ AcbAt st5 (scrPtr + 80#64) encY ⋆
      AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m11) :
    EqWhileInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx Qy Px Py encX encY zx zy
      dG dQX dQY dPX dPY R 128#64 m11 := by
  obtain ⟨_, _, _, hm11c⟩ := arbCtxPtrs_to_acbCtx (fperm% hm11)
  have hctx11 := qqbarCtxPtrs_pack (m := m11) hs1.1 hs1.2.1 hs1.2.2 (fperm% [AcbCtxPtrs] hm11c)
  exact ⟨st5, encX, encY, hwf5, hExt15, by decide, by decide, hPxCn, hPxUn, hPyCn, hPyUn,
    fperm% [EqLoopMem] hctx11⟩

theorem eq_maxl_step {len1 len2 : Nat} {m1 : Mem 64}
    (hlt1 : len1 < 2 ^ 58) (hlt2 : len2 < 2 ^ 58)
    (hc : (BitVec.ofNat 64 len2).toNat < (BitVec.ofNat 64 len1).toNat) :
    m1 = m1 ∧ (BitVec.ofNat 64 len1).toNat = max len1 len2 := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hc
  exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩

theorem eq_maxl_step_le {len1 len2 : Nat} {m1 : Mem 64}
    (hlt1 : len1 < 2 ^ 58) (hlt2 : len2 < 2 ^ 58)
    (hc : (BitVec.ofNat 64 len1).toNat ≤ (BitVec.ofNat 64 len2).toNat) :
    m1 = m1 ∧ (BitVec.ofNat 64 len2).toNat = max len1 len2 := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hc
  exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩

theorem eq_unpack_pair_reads {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal}
    {dPX dEX dPY dEY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hu2 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R) m) :
    zPolyIsNormal Px ∧ Px.length < 2 ^ 58 ∧ loadVal m i64 (xPtr + 8#64) =
      some (BitVec.ofNat 64 Px.length) ∧
    zPolyIsNormal Py ∧ Py.length < 2 ^ 58 ∧ loadVal m i64 (yPtr + 8#64) =
      some (BitVec.ofNat 64 Py.length) ∧
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    loadVal m i64 ctx = some polyPtr ∧ loadVal m i64 (polyPtr + 8#64) = some arenaPtr ∧
    loadVal m i64 (ctx + 8#64) = some arbPtr ∧ loadVal m i64 polyPtr = some poolPtr ∧
    (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        FlintArenaAt arenaPtr ar ⋆
      region scrPtr scrCap ⋆ WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R) m := by
  obtain ⟨_, _, _, hPxNorm, _, hleX, hltX, _, _, hldLenX, _, _⟩ := fmpzPolyAtCap_reads (m := m)
    (withDom_elim (fperm% hu2 : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m))
  obtain ⟨_, _, _, hPyNorm, _, hleY, hltY, _, _, hldLenY, _, _⟩ := fmpzPolyAtCap_reads (m := m)
    (withDom_elim (fperm% hu2 : (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m))
  obtain ⟨hcap58, hscrPos, hscrFit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hu2)
  exact ⟨hPxNorm, by omega, hldLenX, hPyNorm, by omega, hldLenY, hcap58, hscrPos, hscrFit,
    loadVal_cell64 (fperm% hctxU), loadVal_cell64 (fperm% hctxU),
    loadVal_cell64 (fperm% hctxU), loadVal_cell64 (fperm% hctxU), fperm% hctxU⟩

theorem eq_refine_next_ok {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr :
  BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st stR stR2 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0' vw1' encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {pr : BitVec 64} {mR2 : Mem 64}
    (hExtR : st.Extends stR) (hExtR2 : stR.Extends stR2) (hwfR2 : stR2.Wf)
    (hprHi : pr.toNat ≤ 8192) (hprLe : pr.toNat ≤ 4096) (hprLo : 128 ≤ pr.toNat)
    (hc0' : vw0'.contains zx) (hu0' : ∀ w, vw0'.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hc1' : vw1'.contains zy) (hu1' : ∀ w, vw1'.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hmR2 : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stR2 ar3 G Qx Qy Px Py vw0' vw1' encX encY
      dG dQX dQY ar.retired dPX dPY R mR2) :
    (pr * 2#64).toNat = 2 * pr.toNat ∧
    4097 - (pr * 2#64).toNat < 4097 - pr.toNat ∧
    EqWhileInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx Qy Px Py encX encY zx zy
      dG dQX dQY dPX dPY R (pr * 2#64) mR2 := by
  have h2pr : (pr * 2#64).toNat = 2 * pr.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)];
    omega
  exact ⟨h2pr, by rw [h2pr]; omega,
    ⟨stR2, vw0', vw1', hwfR2, PoolState.Extends.trans hExtR hExtR2, by rw [h2pr]; omega,
      by rw [h2pr]; omega, hc0', hu0', hc1', hu1', hmR2⟩⟩

theorem eq_eval_ok_le1 {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr pPtr :
  BitVec 64}
    {scrCap lenG lenX lenY allocX allocY lenPA : Nat} {st stO : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py Qpoly : FmpzPoly} {vw vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mO : Mem 64}
    (hInfo : zPolyIsNormal Qpoly ∧ Qpoly.length ≤ lenPA ∧ loadVal mO i64 (pPtr + 8#64) =
      some (BitVec.ofNat 64 Qpoly.length))
    (hPA : lenPA < 2 ^ 58) (hwfO : stO.Wf) (hExtO : st.Extends stO)
    (hle1 : (BitVec.ofNat 64 Qpoly.length).toNat ≤ (1 : BitVec 64).toNat)
    (hmO : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stO ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mO) :
    EqOkInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx Qy Px Py Qpoly vw vw0 vw1 encX encY
      dG dQX dQY dPX dPY R 1#64 mO := by
  have hlen1 : Qpoly.length ≤ 1 := by
    have :=
      hInfo.2.1;
      rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hle1; exact hle1
  exact ⟨stO, hwfO, hExtO, fun _ => Or.inl hlen1, hmO⟩


end

end LeanQbe.T.Examples.Flint.Proofs
