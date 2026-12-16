/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.NumFieldMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10b WP Proofs — Bivariate Zero Test & Certified BKS Horizontal Box-Wall Non-Vanishing
  (`BRep/Proofs/BivPolyWallWp.lean`)

`Γ`-parametric `FrameCalc` V2.10b (`<= std3`, `0 sorry`, `#assert_std3`) WP proofs for:
* `brep_biv_is_zero_wp` (`3`)
* `brep_biv_bks_wall_nonzero_wp` (`12`): returning `1` with `*nz_out = 1` unconditionally certifies
  `∀ s : CReal, ArbVal.contains s sBox → evalZPolyCReal P s ≠ 0` — the exact BKS horizontal box-wall
  non-crossing certificate!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## Private Math, WP, & Heap Helpers -/

private theorem wp_ld64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (h : (cell64 p v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, loadVal_cell64 h, hk⟩

private theorem wp_st64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val i64} {p : BitVec 64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (Arg.imm v) (Arg.var p) k) m := ⟨hs, hk⟩

private theorem evalZPolyCReal_eq_evalZPolyReal (P : FmpzPoly) (x : CReal) :
    evalZPolyCReal P x = evalZPolyReal P x := by
  induction P with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalZPolyCReal, evalZPolyReal, ih]
    rfl

private theorem evalZPolyC_re_of_real (P : FmpzPoly) (x : CReal) :
    (evalZPolyC P (x, (0 : CReal))).1 = evalZPolyCReal P x := by
  have h1 := evalZPolyC_eq_evalZPolyComplex P (x, (0 : CReal))
  have h2 := evalZPolyComplex_ofReal P x
  have h3 : (x, (0 : CReal)) = CComplex.ofReal x := rfl
  rw [h3] at h1
  rw [h3, h1, h2]
  exact (evalZPolyCReal_eq_evalZPolyReal P x).symm

private def wallOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

private theorem wall_arena_absorb_optRegion {arenaPtr p : BitVec 64} {n : Nat}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ 2 ^ 64) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ wallOptRegion p n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ R) m := by
  by_cases hp : p = 0#64
  · refine ⟨ar, hArWf, ArenaState.Extends.refl ar, ?_⟩
    unfold wallOptRegion at hm; simp only [hp, ↓reduceIte] at hm; fperm hm
  · unfold wallOptRegion at hm; simp only [hp, ↓reduceIte] at hm
    refine ⟨ar.retire (inRange p n), ArenaState.Wf.retire hArWf, ArenaState.Extends.retire ar _, ?_⟩
    exact arena_absorb_region hn (fperm% hm)

private theorem wall_region16_to_magSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    MagSlot p m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 2 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  rw [h1] at hxs; fperm hxs

private theorem wall_magSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : MagSlot p m) :
    region p 16 m := by
  rcases hm with ⟨w0, w1, hcells⟩
  rcases sep_iff.mp hcells with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩

private theorem wall_region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs; fperm hxs

private theorem wall_cells24_to_region {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) : region p 24 m := by
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ cell64 (p + 16#64) w2) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m01, m2, hu, hd, h01, h2⟩
  rcases sep_iff.mp h01 with ⟨m0, m1, hu0, hd0, hc0, hc1⟩
  have hr01 : region p 16 m01 := by
    rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨m0, m1, hu0, hd0, cell64_to_region hc0, cell64_to_region hc1⟩
  rw [show (24 : Nat) = 16 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m01, m2, hu, hd, hr01, cell64_to_region h2⟩

private theorem wall_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_region24_to_cells h1, wall_region16_to_magSlot h2⟩

private theorem wall_arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨w0, w1, w2, h1⟩, h2⟩
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_cells24_to_region h1, wall_magSlot_to_region16 h2⟩

private theorem wall_region80_to_acbSlot {a : BitVec 64} {m : Mem 64}
    (hm : region a 80 m) : AcbSlot a m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_region40_to_arbSlot h1, wall_region40_to_arbSlot h2⟩

private theorem wall_acbSlot_to_region80 {a : BitVec 64} {m : Mem 64}
    (hm : AcbSlot a m) : region a 80 m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, wall_arbSlot_to_region40 h1, wall_arbSlot_to_region40 h2⟩

private theorem wall_acbAt_to_acbSlot {st : PoolState} {a : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st a v m) : AcbSlot a m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  have toArbSlot : ∀ {p : BitVec 64} {x : ArbVal} {mx : Mem 64},
      ArbAt st p x mx → ArbSlot p mx := by
    intro p x mx hx
    rcases hx with ⟨mv, rv, _, hsep⟩
    rcases sep_iff.mp hsep with ⟨ma, mb, hua, hda, ⟨w0, w1, w2, _, hma⟩, ⟨w3, w4, hmb⟩⟩
    exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨w0, w1, w2, hma⟩, ⟨w3, w4, hmb.2.2⟩⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, toArbSlot h1, toArbSlot h2⟩

private theorem wall_arbAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (hm : ArbAt st p v m) : ArbAt st' p v m := by
  rcases hm with ⟨mv, rv, hrel, hsep⟩
  rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, ⟨mant, exp, spec, hwf, hcells⟩, h2⟩
  refine ⟨mv, rv, hrel, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mant, exp, spec, ?_, hcells⟩, h2⟩⟩
  cases mv with
  | finite q =>
    rcases hwf with ⟨hspec, z, hden, hz0, hlo, hhi, hq⟩
    exact ⟨hspec, z, BigInt.Denotes.mono hExt hden, hz0, hlo, hhi, hq⟩
  | posInf => exact hwf
  | negInf => exact hwf
  | nan => exact hwf

private theorem wall_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hsep⟩, hm2⟩
  rcases sep_iff.mp hsep with ⟨mA, mM, huA, hdA, ⟨mant, exp, spec, hwf, hcells⟩, hMag⟩
  have hFlat : (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆
      MagAt (p + 24#64) rv ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mA, mM, huA, hdA, hcells, hMag⟩, hm2⟩
    fperm h0
  exact ⟨mv, rv, hrel,
    ⟨mant, exp, spec, hwf,
      loadVal_cell64 (fperm% hFlat),
      loadVal_cell64 (fperm% hFlat),
      loadVal_cell64 (fperm% hFlat)⟩,
    ⟨cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec ⋆ R, fperm% hFlat⟩⟩

private theorem wall_acbAt_to_arbReads_re {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    ArbReads st m p v.1 := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, hm2⟩
  rcases sep_iff.mp h1 with ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩
  have h0 : (ArbAt st p v.1 ⋆ (ArbAt st (p + 40#64) v.2 ⋆ R)) m := by
    have h := sep_iff.mpr
      ⟨m1a.union m1b, m2, hu, hd, sep_iff.mpr ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩, hm2⟩
    fperm h
  exact wall_arbReads_of_arbAt h0

private theorem wp_wall_alloc80 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arenaPtr : BitVec 64} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hCont : ∀ p ar' m', ar'.Wf → ar.Extends ar' →
      (FlintArenaAt arenaPtr ar' ⋆ wallOptRegion p 80 ⋆ R) m' → wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_arena_alloc"
      (Arg.var arenaPtr, Arg.imm 80, ()) k) m := by
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar, R, hArWf, hm, ?_⟩
  dsimp only; intro p m' hAl
  have hal80 :
      (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := rfl
  rw [hal80] at hAl
  rcases hAl with ⟨rfl, hm'⟩ | ⟨_, hNe, _, hWf', hExt', hm'⟩
  · exact hCont 0#64 ar m' hArWf (ArenaState.Extends.refl ar)
      (by unfold wallOptRegion; simp only [↓reduceIte]; fperm hm')
  · exact hCont p (ar.bump 80) m' hWf' hExt'
      (by unfold wallOptRegion; simp only [hNe, ↓reduceIte]; fperm hm')

/-! ## 1. `brep_biv_is_zero_wp` (`3`) -/

public theorem brep_biv_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, brepBivIsZeroSpec xs m Q X → Func.wp Γ brep_biv_is_zero.body xs m Q X := by
  dsimp [brep_biv_is_zero]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X ⟨st, F, R, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mB, mR, hu, hd, ⟨_, cPtr, alloc, hLe, h56, hB⟩, hmR⟩
  have hflat : (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
      FmpzPolyArrayAt st cPtr F ⋆
      FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, hu, hd, hB, hmR⟩; fperm h0
  unfold Func.wp brep_biv_is_zero_body
  intro ⟨J, ⟨⟩⟩ hCl
  fsteps_straight
  apply wp_ld64; · fperm hflat
  fsteps_straight
  fguard => hEq hNe
  · fsteps_straight
    apply hCl.1 (1#64, ()) m
    have hF0 : F = [] := by
      have h1 := congrArg BitVec.toNat hEq
      have hlt : F.length < 2 ^ 64 := Nat.lt_of_le_of_lt hLe (Nat.lt_trans h56 (by decide))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
      exact List.eq_nil_of_length_eq_zero h1
    simpa [hF0] using hQ
  · fsteps_straight
    apply hCl.1 (0#64, ()) m
    have hFne : F ≠ [] := fun h0 => hNe (by simp [h0])
    simpa [hFne] using hQ

#assert_std3 brep_biv_is_zero_wp

/-! ## 2. `brep_biv_bks_wall_nonzero_wp` (`12`) -/

public theorem brep_biv_bks_wall_nonzero_wp (Γ : Env)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSetArb : Γ.Has "acb_set_arb" acbSetArbFullSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hNonzero : Γ.Has "arb_is_nonzero" arbIsNonzeroFullSpec) :
    ∀ xs m Q X, brepBivBksWallNonzeroSpec xs m Q X →
      Func.wp Γ brep_biv_bks_wall_nonzero.body xs m Q X := by
  dsimp [brep_biv_bks_wall_nonzero]
  rintro ⟨qctxPtr, nzPtr, pPtr, sBoxPtr, prec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, oldNz, P, sBox, R, hStWf, hArWf, hScrPos, hScrEnd, hm, hQ⟩
  unfold Func.wp brep_biv_bks_wall_nonzero_body
  -- Store *nz_out = 0ULL
  obtain ⟨hst0, hm0⟩ := store_cell64 0#64 (fperm% hm : (cell64 nzPtr oldNz ⋆ _) m)
  let m0 := storeMem m i64 nzPtr 0#64
  fsteps_straight; refine wp_st64 hst0 ?_; fsteps_straight
  -- Call fmpz_poly_is_zero(p_s)
  apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
  refine ⟨st, P, QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ cell64 nzPtr 0#64 ⋆
    ArbAt st sBoxPtr sBox ⋆ R, hStWf, fperm% hm0, ?_⟩
  by_cases hPnil : P = []
  · simp only [hPnil, ↓reduceIte]; fguard; fsteps_straight
    exact hQ 1#64 0#64 st ar m0 (Or.inr rfl) (Or.inl rfl)
      hStWf (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
      (fun _ h1 => absurd h1 (by decide)) (fperm% hm0)
  · simp only [hPnil, ↓reduceIte]; fguard; fsteps_straight
    -- Unpack QqbarCtxAt qctxPtr st ar scrPtr scrCap
    have hmCtx : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆
        (cell64 nzPtr 0#64 ⋆ FmpzPolyAt st pPtr P ⋆ ArbAt st sBoxPtr sBox ⋆ R)) m0 := fperm% hm0
    rcases sep_iff.mp hmCtx with
      ⟨mC, mRest, huC, hdC, ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScr58, hC⟩, hmRest⟩
    have hFlat0 : (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆
        cell64 nzPtr 0#64 ⋆ FmpzPolyAt st pPtr P ⋆ ArbAt st sBoxPtr sBox ⋆ R) m0 := by
      have h0 := sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, hmRest⟩; fperm h0
    have hPackCtx : ∀ {st' : PoolState} {ar' : ArenaState} {m' : Mem 64} {R' : Mem 64 → Prop},
        (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         BiPool.At poolPtr st' ⋆ FlintArenaAt arenaPtr ar' ⋆ region scrPtr scrCap ⋆ R') m' →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ R') m' := by
      intro st' ar' m' R' hm'
      have h1 : ((cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
          BiPool.At poolPtr st' ⋆ FlintArenaAt arenaPtr ar' ⋆ region scrPtr scrCap) ⋆ R') m' :=
        fperm% hm'
      rcases sep_iff.mp h1 with ⟨ma, mb, hua, hda, hma, hmb⟩
      exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScr58, hma⟩, hmb⟩
    apply wp_ld64; · fperm hFlat0
    fsteps_straight
    apply wp_ld64; · fperm hFlat0
    fsteps_straight
    -- 1st & 2nd arena allocs: zbox (80 B) and ev (80 B)
    refine wp_wall_alloc80 hAlloc hArWf (fperm% hFlat0) fun zbox ar1 m1 hAr1Wf hArExt1 hm1 => ?_
    fsteps_straight
    refine wp_wall_alloc80 hAlloc hAr1Wf (fperm% hm1) fun ev ar2 m2 hAr2Wf hArExt12 hm2 => ?_
    have hArExt2 := ArenaState.Extends.trans hArExt1 hArExt12
    have hEarlyOom : Q (0#64, ()) m2 := by
      obtain ⟨ar3, hAr3Wf, hArExt23, h3⟩ := wall_arena_absorb_optRegion (by decide) hAr2Wf
        (fperm% hm2 : (FlintArenaAt arenaPtr ar2 ⋆ wallOptRegion ev 80 ⋆ _) m2)
      obtain ⟨ar4, hAr4Wf, hArExt34, h4⟩ := wall_arena_absorb_optRegion (by decide) hAr3Wf
        (fperm% h3 : (FlintArenaAt arenaPtr ar3 ⋆ wallOptRegion zbox 80 ⋆ _) m2)
      have hExt04 := ArenaState.Extends.trans hArExt2 (ArenaState.Extends.trans hArExt23 hArExt34)
      have h5 := hPackCtx (m' := m2) (fperm% h4)
      exact hQ 0#64 0#64 st ar4 m2 (Or.inl rfl) (Or.inl rfl)
        hStWf (PoolState.Extends.refl st) hAr4Wf hExt04
        (fun h => absurd h (by decide)) (fperm% h5)
    fsteps_straight
    fguard_ok hEarlyOom => hZbNe
    fguard_ok hEarlyOom => hEvNe
    fsteps_straight
    unfold wallOptRegion at hm2
    simp only [hZbNe, hEvNe, ↓reduceIte] at hm2
    fsep_apply [* wall_region80_to_acbSlot] at hm2
    -- Call acb_set_arb(zbox, s_box)
    apply wp_call_of_spec; apply hAcbSetArb; dsimp only [vals, Arg.val]
    refine ⟨st, sBox, _, hStWf, fperm% hm2, ?_⟩
    intro m3 hm3
    -- Lift FmpzPolyAt st pPtr P -> WithDom (FmpzPolyAtCap st pPtr P allocP) dP
    have hmPDom0 : (FmpzPolyAt st pPtr P ⋆ _) m3 := fperm% hm3
    rcases sep_iff.mp hmPDom0 with ⟨mP, mR3, huP, hdP, ⟨hPn, cP, hsP, tP, hLP, hAP, hDP, hMP⟩, hmR3⟩
    have hCapP : FmpzPolyAtCap st pPtr P (hsP.length + tP.length) mP :=
      ⟨hPn, cP, hsP, tP, hLP, rfl, hAP, hDP, hMP⟩
    obtain ⟨dP, hmPDom⟩ := withDom_intro (sep_iff.mpr ⟨mP, mR3, huP, hdP, hCapP, hmR3⟩)
    -- Pack ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap
    have hLiftArbCtx : ∀ m', (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap) m' →
        ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap m' :=
      fun _ hm' => ⟨hScr58, hScrPos, hScrEnd, fperm% hm'⟩
    have hmArbCtx : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆
        AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st pPtr P (hsP.length + tP.length)) dP ⋆
        AcbAt st zbox (sBox, .ball (RatBall.point 0)) ⋆
        (ArbAt st sBoxPtr sBox ⋆ FlintArenaAt arenaPtr ar2 ⋆
         cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 nzPtr 0#64 ⋆ R)) m3 := by
      have h1 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
          BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆ _) m3 := fperm% hmPDom
      have h2 := sep_mono hLiftArbCtx h1; fperm h2
    fsteps_straight
    apply wp_ld64; · fperm hmArbCtx
    fsteps_straight
    -- Call qqbar_eval_poly_acb(qctx->arb, ev, p_s, zbox, prec)
    apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, P, hsP.length + tP.length, dP,
      (sBox, .ball (RatBall.point 0)), _, hStWf, hmArbCtx, ?_⟩
    intro rcE st1 vEv m4 hrcE hSt1Wf hStExt1
    have hRetireFinish : ∀ (rcOut nzOut : BitVec 64) (mFin : Mem 64),
        (rcOut = 0#64 ∨ rcOut = 1#64) → (nzOut = 0#64 ∨ nzOut = 1#64) →
        (rcOut = 1#64 → nzOut = 1#64 →
          ∀ s : CReal, ArbVal.contains s sBox → evalZPolyCReal P s ≠ (0 : CReal)) →
        (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆
         AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st1 pPtr P (hsP.length + tP.length)) dP ⋆
         AcbAt st1 zbox (sBox, .ball (RatBall.point 0)) ⋆
         ArbAt st sBoxPtr sBox ⋆ FlintArenaAt arenaPtr ar2 ⋆
         cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 nzPtr nzOut ⋆ R) mFin →
        Q (rcOut, ()) mFin := by
      intro rcOut nzOut mFin hrcO hnzO hSound hmFin
      have hCapToAt : ∀ {m' : Mem 64},
          FmpzPolyAtCap st1 pPtr P (hsP.length + tP.length) m' → FmpzPolyAt st1 pPtr P m' := by
        rintro _ ⟨h1, c1, hs1, t1, hL1, hA1, hB1, hD1, hM1⟩
        exact ⟨h1, c1, hs1, t1, hL1, hA1.symm ▸ hB1, hD1, by simpa [hA1] using hM1⟩
      have h1 := withDom_elim (fperm% hmFin :
        (WithDom (FmpzPolyAtCap st1 pPtr P (hsP.length + tP.length)) dP ⋆ _) mFin)
      fsep_apply [hCapToAt, wall_arbAt_mono hStExt1, wall_acbAt_to_acbSlot,
        * wall_acbSlot_to_region80] at h1
      have hUnp : (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) mFin := fperm% h1
      rcases sep_iff.mp hUnp with ⟨ma, mb, hua, hda, ⟨_, _, _, hma⟩, hmb⟩
      have hUnpAc := sep_iff.mpr ⟨ma, mb, hua, hda, hma, hmb⟩
      have hOpt1 : (FlintArenaAt arenaPtr ar2 ⋆ wallOptRegion ev 80 ⋆
          (wallOptRegion zbox 80 ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
           BiPool.At poolPtr st1 ⋆ region scrPtr scrCap ⋆
           ArbAt st1 sBoxPtr sBox ⋆ FmpzPolyAt st1 pPtr P ⋆
           cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
           cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
           cell64 nzPtr nzOut ⋆ R)) mFin := by
        unfold wallOptRegion; simp only [hEvNe, hZbNe, ↓reduceIte]; fperm hUnpAc
      obtain ⟨ar3, hAr3Wf, hArExt23, h3⟩ :=
        wall_arena_absorb_optRegion (by decide) hAr2Wf hOpt1
      obtain ⟨ar4, hAr4Wf, hArExt34, h4⟩ :=
        wall_arena_absorb_optRegion (by decide) hAr3Wf
          (fperm% h3 : (FlintArenaAt arenaPtr ar3 ⋆ wallOptRegion zbox 80 ⋆ _) mFin)
      have hExt04 := ArenaState.Extends.trans hArExt2 (ArenaState.Extends.trans hArExt23 hArExt34)
      have hPacked := hPackCtx (st' := st1) (ar' := ar4) (m' := mFin) (fperm% h4)
      exact hQ rcOut nzOut st1 ar4 mFin hrcO hnzO hSt1Wf hStExt1 hAr4Wf hExt04 hSound
        (fperm% hPacked)
    constructor
    · intro hOkE hEvEnc hm4
      fsteps_straight; fguard; fsteps_straight
      -- Unpack ArbCtxPtrs to read poolPtr and call arb_is_nonzero(qctx->poly->pool, &ev->real)
      have hm4Ac : (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) m4 := fperm% hm4
      rcases sep_iff.mp hm4Ac with ⟨mA4, mR4, hu4, hd4, ⟨_, _, _, hA4⟩, hmR4⟩
      have hFlat4 := sep_iff.mpr ⟨mA4, mR4, hu4, hd4, hA4, hmR4⟩
      have hArbReadsEv : ArbReads st1 m4 ev vEv.1 :=
        wall_acbAt_to_arbReads_re (fperm% hFlat4 : (AcbAt st1 ev vEv ⋆ _) m4)
      intro ⟨J, ⟨⟩⟩ hCl
      have hJ : ∀ mFin, Q (1#64, ()) mFin → J () mFin := fun mFin hq => hCl.1 () mFin hq
      fsteps_straight
      apply wp_ld64; · fperm hFlat4
      fsteps_straight
      apply wp_ld64; · fperm hFlat4
      fsteps_straight
      apply wp_call_of_spec; apply hNonzero; dsimp only [vals, Arg.val]
      refine ⟨st1, vEv.1, _, hSt1Wf, hArbReadsEv, fperm% hFlat4, ?_⟩
      intro rcNz hrcNz hNzIff
      have hm4Slot := hm4
      fsep_apply [wall_acbAt_to_acbSlot] at hm4Slot
      rcases hrcNz with rfl | rfl
      · -- arb_is_nonzero returned 0 -> keep *nz_out = 0 and return BREP_OK (1)
        fsteps_straight; fguard; fsteps_straight
        exact hJ m4 (hRetireFinish 1#64 0#64 m4 (Or.inr rfl) (Or.inl rfl)
          (fun _ h1 => absurd h1 (by decide)) (fperm% hm4Slot))
      · -- arb_is_nonzero returned 1 -> store *nz_out = 1 and certify ∀ s ∈ sBox, P(s) ≠ 0!
        have hZeroNotIn : ¬ vEv.1.contains (0 : CReal) := hNzIff.mp rfl
        have hWallSound : ∀ s : CReal, ArbVal.contains s sBox →
            evalZPolyCReal P s ≠ (0 : CReal) := by
          intro s hs hEq0
          have hInZ : AcbVal.contains (s, (0 : CReal)) (sBox, .ball (RatBall.point 0)) := by
            refine ⟨hs, ?_⟩
            unfold ArbVal.contains RatBall.point CReal.inBall; dsimp only
            rw [CReal.ofRat_sub, CReal.ofRat_add]
            have h0 : CReal.ofRat (0 : Rat) = (0 : CReal) := rfl
            rw [h0, CReal.sub_zero, CReal.add_zero]
            exact ⟨CReal.le_refl _, CReal.le_refl _⟩
          have hInEv := hEvEnc (s, (0 : CReal)) hInZ
          have hRe : (evalZPolyC P (s, (0 : CReal))).1 = (0 : CReal) := by
            rw [evalZPolyC_re_of_real, hEq0]
          exact hZeroNotIn (hRe ▸ hInEv.1)
        obtain ⟨hst1, hm5⟩ := store_cell64 1#64 (fperm% hm4Slot : (cell64 nzPtr 0#64 ⋆ _) m4)
        fsteps_straight; fguard; fsteps_straight
        refine wp_st64 hst1 ?_; fsteps_straight
        exact hJ _ (hRetireFinish 1#64 1#64 _ (Or.inr rfl) (Or.inr rfl)
          (fun _ _ => hWallSound) (fperm% hm5))
    · intro hOomE hm4
      fsteps_straight; fguard; fsteps_straight
      exact hRetireFinish 0#64 0#64 m4 (Or.inl rfl) (Or.inl rfl)
        (fun h => absurd h (by decide)) (fperm% hm4)

#assert_std3 brep_biv_is_zero_wp
#assert_std3 brep_biv_bks_wall_nonzero_wp

end LeanQbe.T.Examples.BRep.Proofs
