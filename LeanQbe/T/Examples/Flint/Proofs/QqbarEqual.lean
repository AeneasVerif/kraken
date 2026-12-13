/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
public import LeanQbe.T.Examples.Flint.Proofs.QqbarFactor
import LeanQbe.T.Examples.Flint.Proofs.QqbarEqualBody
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

/-! ## 2. Fn 47: `qqbar_simplify_poly` -/

theorem qqbar_simplify_poly_wp (Γ : Env)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hSelectSq : Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hTryRat : Γ.Has "qqbar_try_rat_root" qqbarTryFactorSpec)
    (hTryEven : Γ.Has "qqbar_try_even_quad_factor" qqbarTryFactorSpec)
    (hTryCplx : Γ.Has "qqbar_try_complex_quad_factor" qqbarTryFactorSpec) :
    ∀ xs m Q X, qqbarSimplifyPolyFullSpec xs m Q X →
      Func.wp Γ qqbar_simplify_poly.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_simplify_poly, qqbar_simplify_poly_body]
  obtain ⟨enc, allocX, dPX, dEX, hPxNe, hPxRoot, hPxCon, hPxUniq, hdXEq, hu⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hm :
      (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  have hDomE : (WithDom (AcbSlot (xPtr + 24#64)) dEX ⋆ _) m :=
    q_withDom_acbSlot_of_at (by framecalc using hu :
      (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m)
  have hRet0 : ∀ (stF : PoolState) (arF : ArenaState) (allocF : Nat) (dPF : BitVec 64 → Prop)
      (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → ar.Conserves arF dPX dPF →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
       WithDom (FmpzPolySlotCap xPtr allocF) dPF ⋆ AcbSlot (xPtr + 24#64) ⋆ R) mF →
      Q (0#64, ()) mF := fun stF arF allocF dPF mF hwfF hExtF hwfArF hExtArF hConsF hmF => by
    have hE :=
      q_eq_withDom_acbSlot_of_slot hDomE (by framecalc using hmF : (AcbSlot (xPtr + 24#64) ⋆ _) mF)
    have hSlot := qqbarSlot_withDom_pack (m := mF) (by framecalc using hE)
    have hConsFull := ArenaState.Conserves.congr (fun k => (hdXEq k).symm) (fun _ => Iff.rfl)
      (ArenaState.Conserves.or_right (dE := dEX) hConsF)
    exact (hQ 0#64 stF arF (fun k => dPF k ∨ dEX k) mF (Or.inl rfl) hwfF hExtF hwfArF hExtArF
      hConsFull).2 rfl (by framecalc using hSlot)
  have hRet1 : ∀ (stF : PoolState) (arF : ArenaState) (allocF : Nat) (dPF : BitVec 64 → Prop)
      (PF : FmpzPoly) (vzF : AcbVal) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → ar.Conserves arF dPX dPF →
      PF ≠ [] → evalZPolyC PF zx = (0, 0) → vzF.contains zx →
      (∀ w : CComplex, vzF.contains w → evalZPolyC PF w = (0, 0) → w = zx) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap stF xPtr PF allocF) dPF ⋆ AcbAt stF (xPtr + 24#64) vzF ⋆ R) mF →
      Q (1#64, ()) mF := fun stF arF allocF dPF PF vzF mF hwfF hExtF hwfArF hExtArF hConsF
      hNe hRt hCn hUn hmF => by
    have hE :=
      q_eq_withDom_acbSlot_to_at hDomE (by framecalc using hmF :
        (AcbAt stF (xPtr + 24#64) vzF ⋆ _) mF)
    have hIso := qqbarIsoAt_withDom_pack (m := mF) hNe hRt hCn hUn (by framecalc using hE)
    have hConsFull := ArenaState.Conserves.congr (fun k => (hdXEq k).symm) (fun _ => Iff.rfl)
      (ArenaState.Conserves.or_right (dE := dEX) hConsF)
    exact (hQ 1#64 stF arF (fun k => dPF k ∨ dEX k) mF (Or.inr rfl) hwfF hExtF hwfArF hExtArF
      hConsFull).1 rfl PF (by framecalc using hIso)
  let IsoState : Mem 64 → Prop := fun mS =>
    ∃ (stS : PoolState) (arS : ArenaState) (allocS : Nat) (dPS : BitVec 64 → Prop)
      (PS : FmpzPoly) (vzS : AcbVal),
      stS.Wf ∧ st.Extends stS ∧ arS.Wf ∧ ar.Extends arS ∧ ar.Conserves arS dPX dPS ∧
      PS ≠ [] ∧ evalZPolyC PS zx = (0, 0) ∧ vzS.contains zx ∧
      (∀ w : CComplex, vzS.contains w → evalZPolyC PS w = (0, 0) → w = zx) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stS arS scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap stS xPtr PS allocS) dPS ⋆ AcbAt stS (xPtr + 24#64) vzS ⋆ R) mS
  have hDoRefine : ∀ mS, IsoState mS →
      loadVal mS i64 (ctx + 8#64) = some arbPtr ∧
      qqbarRefineEnclosureFullSpec (arbPtr, xPtr + 24#64, xPtr, 128#64, ()) mS (fun r mR =>
        Q r mR) X :=
    fun mS ⟨stS, arS, allocS, dPS, PS, vzS, hwfS, hExtS, hwfArS, hExtArS, hConsS, hNe, hRt, hCn,
      hUn, hmS⟩ => by
    have haS :=
      qqbarCtxPtrs_to_arbCtx (m :=
        mS) (by framecalc using hmS :
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stS arS scrPtr scrCap ⋆ _) mS)
    refine ⟨loadVal_cell64 (by framecalc using haS), poolPtr, scrPtr, scrCap, stS, PS, allocS, dPS,
      vzS, zx, _,
      hwfS, hNe, hRt, hCn, hUn, by framecalc using haS,
      fun rcR stR vzR mR _ hwfR hExtR => ⟨fun h1 hCnR hUnR hmR => ?_, fun h0 hmR => ?_⟩⟩
    · subst h1
      have hctxR := q_factor_qqbarCtx_of_arbCtx (m := mR) (by framecalc using hmR)
      exact hRet1 stR arS allocS dPS PS vzR mR hwfR (PoolState.Extends.trans hExtS hExtR)
        hwfArS hExtArS hConsS hNe hRt hCnR hUnR (by framecalc using hctxR)
    · subst h0
      have hctxR := q_factor_qqbarCtx_of_arbCtx (m := mR) (by framecalc using hmR)
      have hpS :=
        withDom_mono_pred (P' := FmpzPolySlotCap xPtr allocS) (fun _ h =>
          fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hctxR : (WithDom (FmpzPolyAtCap stR xPtr PS allocS) dPS ⋆ _) mR)
      exact hRet0 stR arS allocS dPS mR hwfR (PoolState.Extends.trans hExtS hExtR)
        hwfArS hExtArS hConsS (by framecalc using hpS)
  have hReads0 := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hu : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st xPtr Px allocX ⋆ _) m)
  obtain ⟨_, _, _, hPxNorm, _, _, hlt0, _, _, hldLen0, _, _⟩ := hReads0
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLen0, ?_⟩
  fbranch hle1 hgt1
  · have hpS :=
      withDom_mono_pred (P' := FmpzPolySlotCap xPtr allocX) (fun _ h => fmpzPolyAtCap_to_slotCap h)
      (by framecalc using hu : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
    have hzS :=
      q_acbAt_to_slot_sep
        (withDom_elim (by framecalc using hpS : (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m))
    exact hRet0 st ar allocX dPX m hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dPX) (by framecalc using hzS)
  · obtain ⟨hcap58, hscrPos, hscrFit, hctxU⟩ := qqbarCtxPtrs_unpack
      (by framecalc using hu :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
    have hctxE :=
      withDom_elim (by framecalc using hctxU : (WithDom (AcbAt st (xPtr + 24#64) enc) dEX ⋆ _) m)
    refine ⟨polyPtr, loadVal_cell64 (by framecalc using hctxE), ?_⟩
    refine wp_call_spec hPrimPart ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar, Px, allocX, allocX, dPX, dPX, _, hwfSt, hwfAr,
      by unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hctxE,
      fun rcP st1 ar1 alloc1 dP1 m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hCons1 _ =>
        ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1;
      simp only [↓reduceIte] at hm1
      dsimp only; fbranch hpp0 hpp1
      · exact absurd hpp0 (by decide)
      · let P1 := zPolyPrimitivePart Px
        have hP1Ne : P1 ≠ [] := zPolyPrimitivePart_ne_nil hPxNorm hPxNe
        have hP1Rt : evalZPolyC P1 zx = (0, 0) := by
          rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff,
            ← evalZPolyC_eq_evalZPolyComplex]
          exact hPxRoot
        have hP1Un : ∀ w : CComplex, enc.contains w → evalZPolyC P1 w = (0, 0) → w = zx :=
          fun w hw hpw => by
          rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff,
            ← evalZPolyC_eq_evalZPolyComplex] at hpw
          exact hPxUniq w hw hpw
        have hm1z := sep_mono (P' := AcbAt st1 (xPtr + 24#64) enc) (fun _ h => q_acbAt_mono hExt1 h)
          (by framecalc using hm1 : (AcbAt st (xPtr + 24#64) enc ⋆ _) m1)
        have hctx1 :=
          q_factor_qqbarCtx_of_polyCtx (m := m1) hcap58 hscrPos hscrFit (by framecalc using hm1z)
        have hReads1 := fmpzPolyAtCap_reads (m := m1) (by
          have h1 :=
            withDom_elim (by framecalc using hctx1 :
              (WithDom (FmpzPolyAtCap st1 xPtr P1 alloc1) dP1 ⋆ _) m1)
          framecalc using h1 : (FmpzPolyAtCap st1 xPtr P1 alloc1 ⋆ _) m1)
        obtain ⟨_, _, _, _, _, _, _, _, _, hldLen1, _, _⟩ := hReads1
        wp_unfold; refine ⟨BitVec.ofNat 64 P1.length, hldLen1, ?_⟩
        fbranch hlin hnonlin
        · obtain ⟨hldA, hRef⟩ :=
            hDoRefine m1 ⟨st1, ar1, alloc1, dP1, P1, enc, hwf1, hExt1, hwfAr1, hExtAr1,
            hCons1, hP1Ne, hP1Rt, hPxCon, hP1Un, by framecalc using hctx1⟩
          refine ⟨arbPtr, hldA, ?_⟩
          exact wp_call_spec hRefine hRef
        · -- `qqbar_select_sqfree_factor` + `qqbar_refine_enclosure`
          refine wp_call_spec hSelectSq ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st1, ar1, P1, alloc1, alloc1,
            dP1, dP1, enc, zx, _, hwf1, hwfAr1, hP1Ne, hP1Rt, hPxCon, hP1Un,
            by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hctx1,
            fun rcS st2 ar2 alloc2 dP2 vz2 m2 _ hwf2 hExt2 hwfAr2 hExtAr2 hCons2 =>
              ⟨fun h1S P2 hP2Ne hP2Rt _ hP2Cn hP2Un hm2 => ?_, fun h0S hm2 => ?_⟩⟩
          · subst h1S; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm2;
            simp only [↓reduceIte] at hm2
            dsimp only; fbranch hsq0 hsq1
            · exact absurd hsq0 (by decide)
            · have hExt12 := PoolState.Extends.trans hExt1 hExt2
              have hExtAr12 := ArenaState.Extends.trans hExtAr1 hExtAr2
              have hCons12 := ArenaState.Conserves.trans hExtAr1 hExtAr2 hwfAr2 hCons1 hCons2
              have ha2 :=
                qqbarCtxPtrs_to_arbCtx (m :=
                  m2) (by framecalc using hm2 :
                    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆ _) m2)
              wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using ha2), ?_⟩
              refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, scrPtr, scrCap, st2, P2, alloc2, dP2, vz2, zx, _, hwf2,
                hP2Ne, hP2Rt, hP2Cn, hP2Un, by framecalc using ha2,
                fun rcR st3 vz3 m3 _ hwf3 hExt3 => ⟨fun h1R hCn3 hUn3 hm3 => ?_, fun h0R hm3 => ?_⟩⟩
              · subst h1R; dsimp only; fbranch hr0 hr1
                · exact absurd hr0 (by decide)
                · have hExt13 := PoolState.Extends.trans hExt12 hExt3
                  have hctx3 := q_factor_qqbarCtx_of_arbCtx (m := m3) (by framecalc using hm3)
                  -- Optional `qqbar_poly_cert_real`, then `try_rat_root`, optional `try_even` +
                  -- `try_rat`, optional `try_complex`, final `refine`!
                  refine wp_join_group (fun _ mC => IsoState mC)
                    (fun _ _ mC ⟨stC, arC, allocC, dPC, PC, vzC, hwfC, hExtC, hwfArC, hExtArC,
                      hConsC, hNeC, hRtC, hCnC, hUnC, hmC⟩ => by
                      -- `qqbar_try_rat_root`
                      wp_unfold; refine wp_call_spec hTryRat ?_; dsimp only [vals, Arg.val, lift2]
                      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stC, arC, PC,
                        allocC, dPC, vzC, zx, _,
                        hwfC, hwfArC, hNeC, hRtC, hCnC, hUnC, by framecalc using hmC,
                        fun rcT stT arT allocT dPT PT vzT mT _ hwfT hExtT hwfArT hExtArT hConsT =>
                          ⟨fun h1T hNeT hRtT hCnT hUnT hmT => ?_, fun h0T hmT => ?_⟩⟩
                      · subst h1T; dsimp only; fbranch ht0 ht1
                        · exact absurd ht0 (by decide)
                        · have hExtCT := PoolState.Extends.trans hExtC hExtT
                          have hExtArCT := ArenaState.Extends.trans hExtArC hExtArT
                          have hConsCT :=
                            ArenaState.Conserves.trans hExtArC hExtArT hwfArT hConsC hConsT
                          -- Optional `if (x->poly.length >= 5)` (`try_even` + optional `try_rat`)
                          refine wp_join_group (fun _ mE => IsoState mE)
                            (fun _ _ mE ⟨stE, arE, allocE, dPE, PE, vzE, hwfE, hExtE, hwfArE,
                              hExtArE, hConsE, hNeE, hRtE, hCnE, hUnE, hmE⟩ => by
                              -- Optional `if (x->poly.length >= 4)` (`try_complex`), then final
                              -- `refine`!
                              refine wp_join_group (fun _ mF => IsoState mF)
                                (fun _ _ mF hIsoF => by
                                  wp_unfold; obtain ⟨hldA, hRef⟩ := hDoRefine mF hIsoF
                                  refine ⟨arbPtr, hldA, ?_⟩; exact wp_call_spec hRefine hRef)
                                (fun Jfin hJfin => ?_)
                              have hReadsE := fmpzPolyAtCap_reads (m := mE) (by
                                have h1 :=
                                  withDom_elim (by framecalc using hmE :
                                    (WithDom (FmpzPolyAtCap stE xPtr PE allocE) dPE ⋆ _) mE)
                                framecalc using h1 : (FmpzPolyAtCap stE xPtr PE allocE ⋆ _) mE)
                              obtain ⟨_, _, _, _, _, _, _, _, _, hldLenE, _, _⟩ := hReadsE
                              wp_unfold; refine ⟨BitVec.ofNat 64 PE.length, hldLenE, ?_⟩
                              fbranch hge4 hlt4
                              · refine wp_call_spec hTryCplx ?_; dsimp only [vals, Arg.val, lift2]
                                refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stE,
                                  arE, PE, allocE, dPE, vzE, zx, _,
                                  hwfE, hwfArE, hNeE, hRtE, hCnE, hUnE, by framecalc using hmE,
                                  fun rcQ stQ arQ allocQ dPQ PQ vzQ mQ _ hwfQ hExtQ hwfArQ hExtArQ
                                    hConsQ =>
                                    ⟨fun h1Q hNeQ hRtQ hCnQ hUnQ hmQ => ?_, fun h0Q hmQ => ?_⟩⟩
                                · subst h1Q; dsimp only; fbranch hq0 hq1
                                  · exact absurd hq0 (by decide)
                                  · exact hJfin () mQ ⟨stQ, arQ, allocQ, dPQ, PQ, vzQ, hwfQ,
                                      PoolState.Extends.trans hExtE hExtQ, hwfArQ,
                                        ArenaState.Extends.trans hExtArE hExtArQ,
                                      ArenaState.Conserves.trans hExtArE hExtArQ hwfArQ hConsE
                                        hConsQ, hNeQ, hRtQ, hCnQ, hUnQ, hmQ⟩
                                · subst h0Q; dsimp only; fbranch hq0 hq1
                                  · exact hRet0 stQ arQ allocQ dPQ mQ hwfQ
                                      (PoolState.Extends.trans hExtE hExtQ)
                                      hwfArQ (ArenaState.Extends.trans hExtArE hExtArQ)
                                        (ArenaState.Conserves.trans hExtArE hExtArQ hwfArQ hConsE
                                          hConsQ) hmQ
                                  · exact absurd rfl hq1
                              · exact hJfin () mE ⟨stE, arE, allocE, dPE, PE, vzE, hwfE, hExtE,
                                  hwfArE, hExtArE, hConsE, hNeE, hRtE, hCnE, hUnE, hmE⟩)
                            (fun Jev hJev => ?_)
                          have hReadsT := fmpzPolyAtCap_reads (m := mT) (by
                            have h1 :=
                              withDom_elim (by framecalc using hmT :
                                (WithDom (FmpzPolyAtCap stT xPtr PT allocT) dPT ⋆ _) mT)
                            framecalc using h1 : (FmpzPolyAtCap stT xPtr PT allocT ⋆ _) mT)
                          obtain ⟨_, _, _, _, _, _, _, _, _, hldLenT, _, _⟩ := hReadsT
                          wp_unfold; refine ⟨BitVec.ofNat 64 PT.length, hldLenT, ?_⟩
                          fbranch hge5 hlt5
                          · refine ⟨BitVec.ofNat 64 PT.length, hldLenT, ?_⟩
                            refine wp_call_spec hTryEven ?_; dsimp only [vals, Arg.val, lift2]
                            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stT, arT,
                              PT, allocT, dPT, vzT, zx, _,
                              hwfT, hwfArT, hNeT, hRtT, hCnT, hUnT, by framecalc using hmT,
                              fun rcE stE arE allocE dPE PE vzE mE _ hwfE hExtE hwfArE hExtArE
                                hConsE =>
                                ⟨fun h1E hNeE hRtE hCnE hUnE hmE => ?_, fun h0E hmE => ?_⟩⟩
                            · subst h1E; dsimp only; fbranch he0 he1
                              · exact absurd he0 (by decide)
                              · have hExtTE := PoolState.Extends.trans hExtCT hExtE
                                have hExtArTE := ArenaState.Extends.trans hExtArCT hExtArE
                                have hConsTE :=
                                  ArenaState.Conserves.trans hExtArCT hExtArE hwfArE hConsCT hConsE
                                have hReadsE := fmpzPolyAtCap_reads (m := mE) (by
                                  have h1 :=
                                    withDom_elim (by framecalc using hmE :
                                      (WithDom (FmpzPolyAtCap stE xPtr PE allocE) dPE ⋆ _) mE)
                                  framecalc using h1 : (FmpzPolyAtCap stE xPtr PE allocE ⋆ _) mE)
                                obtain ⟨_, _, _, _, _, _, _, _, _, hldLenE, _, _⟩ := hReadsE
                                wp_unfold; refine ⟨BitVec.ofNat 64 PE.length, hldLenE, ?_⟩
                                fbranch hsh hsame
                                · refine wp_call_spec hTryRat ?_; dsimp only [vals, Arg.val, lift2]
                                  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stE,
                                    arE, PE, allocE, dPE, vzE, zx, _,
                                    hwfE, hwfArE, hNeE, hRtE, hCnE, hUnE, by framecalc using hmE,
                                    fun rcR2 stR2 arR2 allocR2 dPR2 PR2 vzR2 mR2 _ hwfR2 hExtR2
                                      hwfArR2 hExtArR2 hConsR2 =>
                                      ⟨fun h1R2 hNeR2 hRtR2 hCnR2 hUnR2 hmR2 => ?_, fun h0R2 hmR2 =>
                                        ?_⟩⟩
                                  · subst h1R2; dsimp only; fbranch hr20 hr21
                                    · exact absurd hr20 (by decide)
                                    · exact hJev () mR2 ⟨stR2, arR2, allocR2, dPR2, PR2, vzR2,
                                        hwfR2,
                                        PoolState.Extends.trans hExtTE hExtR2, hwfArR2,
                                          ArenaState.Extends.trans hExtArTE hExtArR2,
                                        ArenaState.Conserves.trans hExtArTE hExtArR2 hwfArR2 hConsTE
                                          hConsR2, hNeR2, hRtR2, hCnR2, hUnR2, hmR2⟩
                                  · subst h0R2; dsimp only; fbranch hr20 hr21
                                    · exact hRet0 stR2 arR2 allocR2 dPR2 mR2 hwfR2
                                        (PoolState.Extends.trans hExtTE hExtR2)
                                        hwfArR2 (ArenaState.Extends.trans hExtArTE hExtArR2)
                                          (ArenaState.Conserves.trans hExtArTE hExtArR2 hwfArR2
                                            hConsTE hConsR2) hmR2
                                    · exact absurd rfl hr21
                                · exact hJev () mE ⟨stE, arE, allocE, dPE, PE, vzE, hwfE, hExtTE,
                                    hwfArE, hExtArTE, hConsTE, hNeE, hRtE, hCnE, hUnE, hmE⟩
                            · subst h0E; dsimp only; fbranch he0 he1
                              · exact hRet0 stE arE allocE dPE mE hwfE
                                  (PoolState.Extends.trans hExtCT hExtE)
                                  hwfArE (ArenaState.Extends.trans hExtArCT hExtArE)
                                    (ArenaState.Conserves.trans hExtArCT hExtArE hwfArE hConsCT
                                      hConsE) hmE
                              · exact absurd rfl he1
                          · exact hJev () mT ⟨stT, arT, allocT, dPT, PT, vzT, hwfT, hExtCT, hwfArT,
                              hExtArCT, hConsCT, hNeT, hRtT, hCnT, hUnT, hmT⟩
                      · subst h0T; dsimp only; fbranch ht0 ht1
                        · exact hRet0 stT arT allocT dPT mT hwfT
                            (PoolState.Extends.trans hExtC hExtT)
                            hwfArT (ArenaState.Extends.trans hExtArC hExtArT)
                              (ArenaState.Conserves.trans hExtArC hExtArT hwfArT hConsC hConsT) hmT
                        · exact absurd rfl ht1)
                    (fun Jcr hJcr => ?_)
                  obtain ⟨_, _, _, hu3⟩ :=
                    qqbarCtxPtrs_unpack (by framecalc using hctx3 :
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar2 scrPtr scrCap ⋆
                        _) m3)
                  have hz3u :=
                    q_acbAt_unpack (by framecalc using hu3 : (AcbAt st3 (xPtr + 24#64) vz3 ⋆ _) m3)
                  wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hz3u),
                    poolPtr, loadVal_cell64 (by framecalc using hz3u), ?_⟩
                  refine wp_call_spec hArbCon0 ?_; dsimp only [vals, Arg.val]
                  refine ⟨st3, vz3.2, _, hwf3, q_arbReads_of_arbAt
                    (by rw [show xPtr + (64 : BitVec 64) = xPtr + 24#64 + 40#64 by
                      rw [BitVec.add_assoc]; rfl]; framecalc using hz3u),
                    by framecalc using hz3u, fun rc0 _ _ => ?_⟩
                  dsimp only; fbranch hhas0 hno0
                  · wp_unfold; refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
                    refine ⟨st3, vz3, _, hwf3, by framecalc using hctx3, ?_⟩
                    dsimp only; fbranch hnotR hisR
                    · have ha3 :=
                        qqbarCtxPtrs_to_arbCtx (m :=
                          m3) (by framecalc using hctx3 :
                            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar2 scrPtr scrCap
                              ⋆ _) m3)
                      wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using ha3), ?_⟩
                      refine wp_call_spec hCertReal ?_; dsimp only [vals, Arg.val]
                      refine ⟨poolPtr, scrPtr, scrCap, st3, P2, alloc2, dP2, vz3, zx, _, hwf3,
                        hP2Ne, hP2Rt, hCn3, hUn3, by framecalc using ha3,
                        fun _ st4 vz4 m4 _ hwf4 hExt4 hCn4 hUn4 _ hm4 => ?_⟩
                      dsimp only
                      have hctx4 := q_factor_qqbarCtx_of_arbCtx (m := m4) (by framecalc using hm4)
                      exact hJcr () m4 ⟨st4, ar2, alloc2, dP2, P2, vz4, hwf4,
                        PoolState.Extends.trans hExt13 hExt4,
                        hwfAr2, hExtAr12, hCons12, hP2Ne, hP2Rt, hCn4, hUn4, by
                          framecalc using hctx4⟩
                    · exact hJcr () m3 ⟨st3, ar2, alloc2, dP2, P2, vz3, hwf3, hExt13, hwfAr2,
                        hExtAr12,
                        hCons12, hP2Ne, hP2Rt, hCn3, hUn3, by framecalc using hctx3⟩
                  · exact hJcr () m3 ⟨st3, ar2, alloc2, dP2, P2, vz3, hwf3, hExt13, hwfAr2,
                      hExtAr12,
                      hCons12, hP2Ne, hP2Rt, hCn3, hUn3, by framecalc using hctx3⟩
              · subst h0R; dsimp only; fbranch hr0 hr1
                · have hctx3 := q_factor_qqbarCtx_of_arbCtx (m := m3) (by framecalc using hm3)
                  have hpS :=
                    withDom_mono_pred (P' := FmpzPolySlotCap xPtr alloc2) (fun _ h =>
                      fmpzPolyAtCap_to_slotCap h)
                    (by framecalc using hctx3 :
                      (WithDom (FmpzPolyAtCap st3 xPtr P2 alloc2) dP2 ⋆ _) m3)
                  exact hRet0 st3 ar2 alloc2 dP2 m3 hwf3 (PoolState.Extends.trans hExt12 hExt3)
                    hwfAr2 hExtAr12 hCons12 (by framecalc using hpS)
                · exact absurd rfl hr1
          · subst h0S; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm2;
            simp only [↓reduceIte] at hm2
            dsimp only; fbranch hsq0 hsq1
            · exact hRet0 st2 ar2 alloc2 dP2 m2 hwf2 (PoolState.Extends.trans hExt1 hExt2)
                hwfAr2 (ArenaState.Extends.trans hExtAr1 hExtAr2)
                  (ArenaState.Conserves.trans hExtAr1 hExtAr2 hwfAr2 hCons1 hCons2)
                    (by framecalc using hm2)
            · exact absurd rfl hsq1
    · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1;
      simp only [↓reduceIte] at hm1
      dsimp only; fbranch hpp0 hpp1
      · have hm1z :=
          q_acbAt_to_slot_sep (by framecalc using hm1 : (AcbAt st (xPtr + 24#64) enc ⋆ _) m1)
        have hctx1 :=
          q_factor_qqbarCtx_of_polyCtx (m := m1) hcap58 hscrPos hscrFit (by framecalc using hm1z)
        exact hRet0 st1 ar1 alloc1 dP1 m1 hwf1 hExt1 hwfAr1 hExtAr1 hCons1
          (by framecalc using hctx1)
      · exact absurd rfl hpp1


/-! ## 3. Fn 48: `qqbar_equal` -/

private theorem eq_refine_brk_inv {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st stR stRb : PoolState} {ar ar3 : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mRb : Mem 64}
    (h400Le : 400 ≤ scrCap) (hwfRb : stRb.Wf) (hExtR : st.Extends stR) (hExtRb : stR.Extends stRb)
    (hmRb :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stRb ar3 (scrPtr + 400#64) (scrCap - 400) ⋆
      region scrPtr 400 ⋆ MemDom (fun k => (dG k ∨ dQX k) ∨ dQY k) ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap stRb xPtr Px allocX) dPX ⋆ AcbAt stRb (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap stRb yPtr Py allocY) dPY ⋆ AcbAt stRb (yPtr + 24#64) encY ⋆ R) mRb) :
    EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R 0#64 mRb :=
  ⟨stRb, 400, Or.inl rfl, hwfRb, PoolState.Extends.trans hExtR hExtRb, h400Le, (fun h => by
    cases h), hmRb⟩

private theorem eq_hull_cont_inv
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st stY stD : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mD : Mem 64}
    (hwfD : stD.Wf) (hExtY : st.Extends stY) (hExtD : stY.Extends stD)
    (hmD : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stD ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mD) :
    EqLoopInvSt ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY dPX dPY R mD :=
  ⟨stD, hwfD, PoolState.Extends.trans hExtY hExtD, hmD⟩

private theorem eq_eval_ok_ok
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st st0 stE : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py Qpoly : FmpzPoly} {vw vw0 vw1 encX encY vEv : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mE : Mem 64}
    (hwfE : stE.Wf) (hExt0 : st.Extends st0) (hExtE : st0.Extends stE)
    (hev : ∀ w,
      vw.contains w → vEv.contains (evalZPolyComplex Qpoly w)) (hNoZ : ¬ vEv.contains (0, 0))
    (hmE : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stE ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mE) :
    EqOkInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx Qy Px Py Qpoly vw vw0 vw1 encX encY
      dG dQX dQY dPX dPY R 1#64 mE :=
  ⟨stE, hwfE, PoolState.Extends.trans hExt0 hExtE, fun _ => Or.inr ⟨vEv, hev, hNoZ⟩, hmE⟩

private theorem eq_eval_ok_fail
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st st0 stE : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py Qpoly : FmpzPoly} {vw vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mE : Mem 64}
    (hwfE : stE.Wf) (hExt0 : st.Extends st0) (hExtE : st0.Extends stE)
    (hmE : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stE ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mE) :
    EqOkInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx Qy Px Py Qpoly vw vw0 vw1 encX encY
      dG dQX dQY dPX dPY R 0#64 mE :=
  ⟨stE, hwfE, PoolState.Extends.trans hExt0 hExtE, fun h => absurd rfl h, hmE⟩

private theorem eq_poly_info_eqloop
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr pPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {stO : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mO : Mem 64}
    (hSel : pPtr = qyPtr ∨ pPtr = qxPtr)
    (hmO : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stO ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mO) :
    (pPtr = qyPtr → zPolyIsNormal Qy ∧ Qy.length ≤ lenY ∧ loadVal mO i64 (qyPtr + 8#64) =
      some (BitVec.ofNat 64 Qy.length)) ∧
    (pPtr = qxPtr → zPolyIsNormal Qx ∧ Qx.length ≤ lenX ∧ loadVal mO i64 (qxPtr + 8#64) =
      some (BitVec.ofNat 64 Qx.length)) := by
  unfold EqLoopMem at hmO
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h;
    exact q_eq_poly_info (by framecalc using hmO :
      (WithDom (FmpzPolyAtCap stO pPtr Qy lenY) dQY ⋆ _) mO)
  · subst h;
    exact q_eq_poly_info (by framecalc using hmO :
      (WithDom (FmpzPolyAtCap stO pPtr Qx lenX) dQX ⋆ _) mO)

private theorem eq_fail_dy_wrap
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 st2 st3 st4 st5 : PoolState} {ar ar3 arDy :
      ArenaState}
    {G Qx Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dQY' dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {allocDy : Nat} {m8 : Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf5 : st5.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hnr : arDy = ar3 ∧ dQY' = dQY ∧ allocDy = lenY)
    (hm8 :
      (WithDom (FmpzPolySlotCap qyPtr allocDy) dQY' ⋆
        WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆
        FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 arDy ⋆
      WithDom (FmpzPolyAtCap st4 qxPtr Qx lenX) dQX ⋆
        WithDom (FmpzPolyAtCap st4 xPtr Px allocX) dPX ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m8) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m8 := by
  rw [hnr.1, hnr.2.1, hnr.2.2] at hm8
  have h14 :=
    PoolState.Extends.trans hExt1
      (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
  have h25 :=
    PoolState.Extends.trans hExt2
      (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))
  exact eq_fail_dy hCtx.1 hCtx.2.1 hCtx.2.2 hwf5 (PoolState.Extends.trans h14 hExt5) h25 hExt5 hAr3
    (by framecalc using hm8)

private theorem eq_fail_dx_wrap
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 st2 st3 st4 : PoolState} {ar ar3 arDx :
      ArenaState}
    {G Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQX' dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {allocDx : Nat} {m7 : Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf4 : st4.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
      (hExt4 : st3.Extends st4)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hnr : arDx = ar3 ∧ dQX' = dQX ∧ allocDx = lenX)
    (hm7 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 arDx ⋆
        WithDom (FmpzPolyAtCap st4 gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qxPtr allocDx) dQX' ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st4 xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m7) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m7 := by
  rw [hnr.1, hnr.2.1, hnr.2.2] at hm7
  have h14 :=
    PoolState.Extends.trans hExt1
      (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
  exact eq_fail_g_2slot hCtx.1 hCtx.2.1 hCtx.2.2 hwf4 h14
    (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4))
    (PoolState.Extends.refl st4) (PoolState.Extends.trans hExt3 hExt4) hAr3 (by framecalc using hm7)

private theorem eq_fail_g1_wrap
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 st2 st3 : PoolState} {ar ar3 : ArenaState}
    {G Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hm6 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
        WithDom (FmpzPolyAtCap st3 gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m6) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m6 :=
  eq_fail_g_2slot hCtx.1 hCtx.2.1 hCtx.2.2 hwf3
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3))
    (PoolState.Extends.trans hExt2 hExt3) hExt3 hExt3 hAr3 (by framecalc using hm6)

private theorem eq_fail_pp_wrap
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 st2 st3 : PoolState} {ar ar3 arP :
      ArenaState}
    {G0 Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dG2 dQX dQY dPX dPY : BitVec 64 → Prop} {R R' : Mem 64 → Prop} {allocP' : Nat} {m5 m6 :
      Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hm5 : (WithDom (FmpzPolyAtCap st2 gPtr G0 lenG) dG ⋆ R') m5)
    (hNoReP : G0.length ≤ lenG → arP = ar3 ∧ dG2 = dG ∧ allocP' = lenG)
    (hm6 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 arP ⋆
        WithDom (FmpzPolySlotCap gPtr allocP') dG2 ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m6) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m6 := by
  have hG0Le := (q_eq_poly_info hm5).2.1
  have hnr := hNoReP hG0Le; rw [hnr.1, hnr.2.1, hnr.2.2] at hm6
  exact eq_fail_3slot hCtx.1 hCtx.2.1 hCtx.2.2 hwf3
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3))
    (PoolState.Extends.trans hExt2 hExt3) hExt3 hExt3 hAr3 (by framecalc using hm6)

private theorem eq_fail_g_wrap
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st1 st2 : PoolState} {ar ar3 arG : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dG' dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {allocG : Nat} {m5 : Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf2 : st2.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hnr : arG = ar3 ∧ dG' = dG ∧ allocG = lenG)
    (hm5 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 arG ⋆
        WithDom (FmpzPolySlotCap gPtr allocG) dG' ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
      AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m5) :
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m5 := by
  rw [hnr.1, hnr.2.1, hnr.2.2] at hm5
  exact eq_fail_3slot hCtx.1 hCtx.2.1 hCtx.2.2 hwf2 (PoolState.Extends.trans hExt1 hExt2)
    hExt2 (PoolState.Extends.refl st2) (PoolState.Extends.refl st2) hAr3 (by framecalc using hm5)

private theorem eq_same_ptr_ok {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hwfSt : st.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr xPtr Px Py zx zy dX dY ⋆ R) m)
    (hQ : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr xPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m') :
    Q (1#64, ()) m := by
  unfold QqbarCmpPairDom at hm; simp only [↓reduceIte] at hm
  obtain ⟨mL, _, _, _, hL, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, _, _, hzxEq, _⟩ := sep_iff.mp hL
  exact hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) (fun _ => hzxEq)
    (by unfold QqbarCmpPairDom; simp only [↓reduceIte]; exact hm)

private theorem eq_hull_exit_wrap
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st stY stD : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY vHull vD : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {pr : BitVec 64} {mD : Mem 64}
    {Jbrk : Tup Val [i64, i64] → Mem 64 → Prop}
    (hJbrk : ∀ xs m,
      EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R xs.fst m → Jbrk xs m)
    (h400Le : 400 ≤ scrCap) (hwfD : stD.Wf) (hExtY : st.Extends stY) (hExtD : stY.Extends stD)
    (hPxNe : Px ≠ []) (hPyNe : Py ≠ []) (hMulQx : zPolyMul Qx G = Px) (hMulQy : zPolyMul Qy G = Py)
    (hPxRt : evalZPolyC Px zx = (0, 0)) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hc0 : vw0.contains zx) (hc1 : vw1.contains zy)
    (hxOkSnd : Qx.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w, vw0.contains w → ev.contains (evalZPolyComplex Qx w)) ∧ ¬ ev.contains (0, 0))
    (hyOkSnd : Qy.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w, vw1.contains w → ev.contains (evalZPolyComplex Qy w)) ∧ ¬ ev.contains (0, 0))
    (hQxNorm : zPolyIsNormal Qx) (hQyNorm : zPolyIsNormal Qy)
    (hsub0 : ∀ w, vw0.contains w → vHull.contains w) (hsub1 : ∀ w,
      vw1.contains w → vHull.contains w)
    (hD : ∀ w, vHull.contains w → vD.contains (evalZPolyComplex (zPolyDeriv G) w))
    (hNoZ : ¬ vD.contains (0, 0))
    (hmD : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stD ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mD) :
    Jbrk (1#64, pr, ()) mD :=
  hJbrk (1#64, pr, ()) mD (eq_hull_sound_exit h400Le hwfD hExtY hExtD hPxNe hPyNe hMulQx hMulQy
    hPxRt hPyRt hc0 hc1 hxOkSnd hyOkSnd hQxNorm hQyNorm hsub0 hsub1 hD hNoZ hmD)

private theorem eq_eval_g_brk
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st st0 stE : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {vw0 vw1 encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {pr : BitVec 64} {mE : Mem 64}
    {Jbrk : Tup Val [i64, i64] → Mem 64 → Prop}
    (hJbrk : ∀ xs m,
      EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R xs.fst m → Jbrk xs m)
    (h400Le : 400 ≤ scrCap) (hwfE : stE.Wf) (hExt0 : st.Extends st0) (hExtE : st0.Extends stE)
    (hmE : EqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr
      scrCap lenG lenX lenY allocX allocY stE ar3 G Qx Qy Px Py vw0 vw1 encX encY
      dG dQX dQY ar.retired dPX dPY R mE) :
    Jbrk (0#64, pr, ()) mE :=
  hJbrk (0#64, pr, ()) mE (eq_exit400 h400Le (Or.inl rfl) hwfE (PoolState.Extends.trans hExt0 hExtE)
    (fun h => by cases h) hmE)

private theorem eq_pp_ok_prep {polyPtr poolPtr arenaPtr gPtr : BitVec 64}
    {lenG allocP' : Nat} {st2 st3 : PoolState} {ar3 arP : ArenaState}
    {G0 : FmpzPoly} {dG dG2 : BitVec 64 → Prop} {R5 R6 : Mem 64 → Prop} {m5 m6 : Mem 64}
    (hm5 : (WithDom (FmpzPolyAtCap st2 gPtr G0 lenG) dG ⋆ R5) m5)
    (hNoReP : G0.length ≤ lenG → arP = ar3 ∧ dG2 = dG ∧ allocP' = lenG)
    (hm6 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 arP ⋆
      WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) allocP') dG2 ⋆ R6) m6) :
    (zPolyIsNormal (zPolyPrimitivePart G0) ∧ (zPolyPrimitivePart G0).length ≤ lenG ∧
      loadVal m6 i64 (gPtr + 8#64) = some (BitVec.ofNat 64 (zPolyPrimitivePart G0).length)) ∧
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
      WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) lenG) dG ⋆ R6) m6 := by
  have hG0Le := (q_eq_poly_info hm5).2.1
  have hnrP := hNoReP hG0Le; rw [hnrP.1, hnrP.2.1, hnrP.2.2] at hm6
  exact
    ⟨q_eq_poly_info (by framecalc using hm6 :
      (WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) lenG) dG ⋆ _) m6), hm6⟩

private theorem eq_dy_ok_prep (ctx arbPtr gPtr qxPtr qyPtr : BitVec 64)
    {polyPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY allocDy : Nat} {st st1 st2 st3 st4 st5 : PoolState}
      {ar ar3 arDy : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal}
    {dG dQX dQY dQY' dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} (m8 : Mem 64)
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3) (hExt4 :
      st3.Extends st4) (hExt5 : st4.Extends st5)
    (hnrDy : arDy = ar3 ∧ dQY' = dQY ∧ allocDy = lenY)
    (hm8 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st5 arDy ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy allocDy) dQY' ⋆
        WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st4 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st4 xPtr Px allocX) dPX ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      AcbAt st1 (yPtr + 24#64) encY ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom ar.retired ⋆
        R) m8) :
    st.Extends st5 ∧ zPolyIsNormal Qx ∧ zPolyIsNormal Qy ∧
    loadVal m8 i64 (arbPtr + 8#64) = some scrPtr ∧
    loadVal m8 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) ∧
    (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st5 ⋆
        region scrPtr scrCap ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m8 := by
  rw [hnrDy.1, hnrDy.2.1, hnrDy.2.2] at hm8
  have h15 :=
    PoolState.Extends.trans hExt1
      (PoolState.Extends.trans hExt2
        (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)))
  obtain ⟨hQx, hQy, hldS, hldC, hm8Arb⟩ :=
    eq_post_dy_prep (ctx := ctx) (polyPtr := polyPtr) (arbPtr := arbPtr)
    (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr) (xPtr := xPtr) (yPtr :=
      yPtr) (gPtr := gPtr)
    (qxPtr := qxPtr) (qyPtr := qyPtr) (G := G) (Qx := Qx) (Qy := Qy) (m8 := m8)
    hCtx.1 hCtx.2.1 hCtx.2.2
    (PoolState.Extends.trans hExt2
      (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5)))
    hExt5 hExt5 (by framecalc using hm8)
  obtain ⟨_, _, _, hm8Acb⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm8Arb : (ArbCtxPtrs arbPtr poolPtr st5 scrPtr scrCap ⋆ _) m8)
  unfold AcbCtxPtrs at hm8Acb
  exact ⟨h15, hQx, hQy, hldS, hldC, by framecalc using hm8Acb⟩

private theorem eq_dx_ok_prep (yPtr gPtr qyPtr : BitVec 64) {polyPtr poolPtr arenaPtr : BitVec 64}
    (G : FmpzPoly) {lenG lenY allocY : Nat} {st2 st3 st4 : PoolState} {ar3 : ArenaState}
    {Py : FmpzPoly} {dG dQY dPY : BitVec 64 → Prop} {R' : Mem 64 → Prop} (m7 : Mem 64)
    (hExt3 : st2.Extends st3) (hExt4 : st3.Extends st4)
    (hm7 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar3 ⋆
        WithDom (FmpzPolyAtCap st4 gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆ WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
        R') m7) :
    qyPtr ≠ yPtr ∧ qyPtr ≠ gPtr ∧ yPtr ≠ gPtr ∧
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar3 ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY ⋆
      WithDom (FmpzPolyAtCap st4 yPtr Py allocY) dPY ⋆ WithDom (FmpzPolyAtCap st4 gPtr G lenG) dG ⋆
        R') m7 :=
  eq_post_dx_prep hExt3 hExt4 hm7

private theorem eq_ovl_pre {arbPtr poolPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {encX encY : AcbVal} {dEX dEY : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m :
      Mem 64}
    (hm : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        region scrPtr scrCap ⋆ R') m) :
    (AcbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st (xPtr + 24#64) encX ⋆
      AcbAt st (yPtr + 24#64) encY ⋆ R') m := by
  have hmEx :=
    withDom_elim (by framecalc using hm : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
  have hmEy :=
    withDom_elim (by framecalc using hmEx : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m)
  unfold AcbCtxPtrs; framecalc using hmEy

private theorem eq_alloc_3zp_fail'
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY nG nX nY : Nat} {st st1 : PoolState} {ar ar3 : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG0 dQX0 dQY0 dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG0 k ∨ dQX0 k) ∨ dQY0 k) ∨ ar3.retired k) ↔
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
      st ar Px Py encX encY zx zy dPX dPY R 0#64 m4 :=
  eq_alloc_3zp_fail hCtx.1 hCtx.2.1 hCtx.2.2 hwf1 hExt1 hAr3.1 hAr3.2.1 hAr3.2.2.1 hAr3.2.2.2.1
    hAr3.2.2.2.2 hm4

private theorem eq_scr_restore_exit {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr :
  BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar ar3 : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {eqS : BitVec 64} {mS : Mem 64}
    (hCtx : scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64)
    (hAr3 : ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
      ∀ k, (((dG k ∨ dQX k) ∨ dQY k) ∨ ar3.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k)
    (hI : EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R eqS mS) :
    storeOk mS i64 (arbPtr + 8#64) ∧
      storeOk (storeMem mS i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64) ∧
    EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R eqS
      (storeMem (storeMem mS i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  obtain ⟨stS, used, h01S, hwfS, hExtS, hleU, hSndS, hmS⟩ := hI
  obtain ⟨hok1, hok2, hmR⟩ :=
    q_factor_qqbarCtx_restore_scr (m := mS) hCtx.1 hCtx.2.1 hCtx.2.2 hleU (by framecalc using hmS)
  exact ⟨hok1, hok2, ⟨stS, ar3, fun k => (dG k ∨ dQX k) ∨ dQY k, h01S, hwfS, hExtS,
    hAr3.1, hAr3.2.1, hAr3.2.2.1, hAr3.2.2.2.1, hAr3.2.2.2.2, hSndS, by framecalc using hmR⟩⟩

private def EqOvlR (ctx polyPtr arbPtr poolPtr arenaPtr xPtr yPtr : BitVec 64)
    (allocX allocY : Nat) (st : PoolState) (ar : ArenaState) (Px Py : FmpzPoly)
    (dPX dPY : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
    cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
    WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
    WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ R

private theorem eq_ovl_pre_r {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly}
    {encX encY : AcbVal} {dPX dEX dPY dEY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        FlintArenaAt arenaPtr ar ⋆
      region scrPtr scrCap ⋆ WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R) m) :
    (AcbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st (xPtr + 24#64) encX ⋆
      AcbAt st (yPtr + 24#64) encY ⋆ EqOvlR ctx polyPtr arbPtr poolPtr arenaPtr xPtr yPtr
        allocX allocY st ar Px Py dPX dPY R) m := by
  unfold EqOvlR; exact eq_ovl_pre (by framecalc using hm)

private theorem eq_enter_gen_wrap {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    (xPtr yPtr : BitVec 64) {scrCap allocX allocY : Nat} {st st1 : PoolState} {ar : ArenaState}
    (Px Py : FmpzPoly) {encX encY : AcbVal} {dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (m1 : Mem 64) (hwfAr : ar.Wf) (hExt1 : st.Extends st1) (hcap58 : scrCap < 2 ^ 58)
    (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hm1 : (AcbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      AcbAt st1 (yPtr + 24#64) encY ⋆
      EqOvlR ctx polyPtr arbPtr poolPtr arenaPtr xPtr yPtr allocX allocY st ar Px Py dPX dPY R) m1)
        :
    ar.clearRetired.Wf ∧ loadVal m1 i64 ctx = some polyPtr ∧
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
  unfold EqOvlR at hm1
  exact eq_enter_general (xPtr := xPtr) (yPtr := yPtr) (Px := Px) (Py := Py) (m1 := m1)
    hwfAr hExt1 hcap58 hscrPos hscrFit (by framecalc using hm1)

private theorem eq_cov3_wrap {ar ar1 ar2 ar3 : ArenaState} {dG0 dQX0 dQY0 : BitVec 64 → Prop}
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
    ar3.Wf ∧ ar3.bufPtr = ar.bufPtr ∧ ar3.cap = ar.cap ∧ ar.top ≤ ar3.top ∧
    ∀ k, (((dG0 k ∨ dQX0 k) ∨ dQY0 k) ∨ ar3.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k :=
  ⟨hwfAr3, eq_cov3_combine hwfAr2 hwfAr3 hExt1 hExt2 hExt3 hcovG hcovQX hcovQY⟩

private theorem eq_bin_gcd_pre_w (arbPtr scrPtr xPtr yPtr : BitVec 64) (ar : ArenaState) (m4 :
  Mem 64)
    {ctx polyPtr poolPtr arenaPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st1 : PoolState} {ar3 : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {dG0 dQX0 dQY0 dPX dPY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {maxl : BitVec 64}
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
      gPtr ≠ xPtr ∧ gPtr ≠ yPtr ∧ xPtr ≠ yPtr ∧ loadVal m4 i64 ctx = some polyPtr ∧
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar3 ⋆ WithDom (FmpzPolySlotCap gPtr lenG) dG0 ⋆
       WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
         WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆
       WithDom (FmpzPolySlotCap qxPtr lenX) dQX0 ⋆ WithDom (FmpzPolySlotCap qyPtr lenY) dQY0 ⋆
       AcbAt st1 (xPtr + 24#64) encX ⋆ AcbAt st1 (yPtr + 24#64) encY ⋆
       cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
       cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       region scrPtr scrCap ⋆ MemDom ar.retired ⋆ R) m4 :=
  eq_bin_gcd_pre (arbPtr := arbPtr) (scrPtr := scrPtr) (xPtr := xPtr) (yPtr := yPtr)
    (ar := ar) (m4 := m4) hgNz hqxNz hqyNz hmaxEq hltX hltY hPxNe hPyNe hm4

private theorem eq_pp_ok_prep_w (st2 : PoolState) (gPtr : BitVec 64) (G0 : FmpzPoly) (m5 m6 :
  Mem 64)
    {polyPtr poolPtr arenaPtr : BitVec 64} {lenG allocP' : Nat} {st3 : PoolState} {ar3 arP :
      ArenaState}
    {dG dG2 : BitVec 64 → Prop} {R5 R6 : Mem 64 → Prop}
    (hm5 : (WithDom (FmpzPolyAtCap st2 gPtr G0 lenG) dG ⋆ R5) m5)
    (hNoReP : G0.length ≤ lenG → arP = ar3 ∧ dG2 = dG ∧ allocP' = lenG)
    (hm6 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 arP ⋆
      WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) allocP') dG2 ⋆ R6) m6) :
    (zPolyIsNormal (zPolyPrimitivePart G0) ∧ (zPolyPrimitivePart G0).length ≤ lenG ∧
      loadVal m6 i64 (gPtr + 8#64) = some (BitVec.ofNat 64 (zPolyPrimitivePart G0).length)) ∧
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
      WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) lenG) dG ⋆ R6) m6 :=
  eq_pp_ok_prep (st2 := st2) (gPtr := gPtr) (G0 := G0) (m5 := m5) (m6 := m6) hm5 hNoReP hm6

private theorem eq_post_pp_prep_w (xPtr gPtr qxPtr : BitVec 64) (m6 : Mem 64)
    {polyPtr poolPtr arenaPtr : BitVec 64} {lenG lenX allocX : Nat} {st2 st3 : PoolState} {ar3 :
      ArenaState}
    {G Px : FmpzPoly} {dG dQX dPX : BitVec 64 → Prop} {R' : Mem 64 → Prop}
    (hExt3 : st2.Extends st3)
    (hInfoG : zPolyIsNormal G ∧ G.length ≤ lenG ∧ loadVal m6 i64 (gPtr + 8#64) =
      some (BitVec.ofNat 64 G.length))
    (hGLt : lenG < 2 ^ 58) (hgGt1 : (1 : BitVec 64).toNat < (BitVec.ofNat 64 G.length).toNat)
    (hm6 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
        WithDom (FmpzPolyAtCap st3 gPtr G lenG) dG ⋆
      WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆ WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
        R') m6) :
    1 < G.length ∧ qxPtr ≠ xPtr ∧ qxPtr ≠ gPtr ∧ xPtr ≠ gPtr ∧
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆ WithDom (FmpzPolySlotCap qxPtr lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st3 xPtr Px allocX) dPX ⋆ WithDom (FmpzPolyAtCap st3 gPtr G lenG) dG ⋆
        R') m6 :=
  eq_post_pp_prep (xPtr := xPtr) (gPtr := gPtr) (qxPtr := qxPtr) (m6 :=
    m6) hExt3 hInfoG hGLt hgGt1 hm6

private theorem eq_gcd_need {A B : FmpzPoly} {g : Nat} (h : max A.length B.length ≤ g) :
    (if A = [] then B.length else if B = [] then A.length else min A.length B.length) ≤ g := by
  split <;> (try split) <;> omega

private theorem eq_prep400_w (ctx arbPtr gPtr qxPtr qyPtr : BitVec 64) (m9 : Mem 64)
    {polyPtr poolPtr arenaPtr scrPtr xPtr yPtr wPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwEq : wPtr = scrPtr)
    (h400Le :
      (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) + 7) / 8) * 8 ≤
        scrCap)
    (hm9 : (cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr +
        BitVec.ofNat 64
          (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) +
            7) / 8 * 8)) ⋆
      cell64 (arbPtr + 16#64)
        (BitVec.ofNat 64 (scrCap -
          (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) +
            7) / 8 * 8))) ⋆
      region (scrPtr +
        BitVec.ofNat 64
          (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) +
            7) / 8 * 8))
        (scrCap -
          (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) +
            7) / 8 * 8)) ⋆
      region scrPtr
        (((if (5 * 80 : BitVec 64).toNat = 0 then 8 else (5 * 80 : BitVec 64).toNat) + 7) / 8 * 8) ⋆
      BiPool.At poolPtr st5 ⋆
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
  have hm9s :=
    eq_split400 (p := scrPtr) (m := m9) (by framecalc using hm9 : (region scrPtr 400 ⋆ _) m9)
  have hw1p : wPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80 = scrPtr + 80#64 := by
    rw [hwEq, show BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 by decide]
  have hm9c : (AcbCtxPtrs arbPtr poolPtr st5 (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m9 := by
    unfold AcbCtxPtrs; framecalc using hm9s
  exact ⟨h400Le, hs1, hw1p, hm9c⟩

private theorem eq_loop_init_post_w
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr gPtr qxPtr qyPtr : BitVec 64}
    {scrCap lenG lenX lenY allocX allocY : Nat} {st st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} (m11 : Mem 64)
    (hs1 : scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧ (scrPtr + 400#64).toNat +
      (scrCap - 400) < 2 ^ 64)
    (hwf5 : st5.Wf) (hExt15 : st.Extends st5)
    (hPxCn : encX.contains zx) (hPxUn : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hPyCn : encY.contains zy) (hPyUn : ∀ w, encY.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hm11 : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 400#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
        region (scrPtr + 400#64) (scrCap - 400) ⋆
      BiPool.At poolPtr st5 ⋆ AcbAt st5 scrPtr encX ⋆ AcbAt st5 (scrPtr + 80#64) encY ⋆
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
  have hm11Acb : (AcbCtxPtrs arbPtr poolPtr st5 (scrPtr + 400#64) (scrCap - 400) ⋆
      (AcbAt st5 scrPtr encX ⋆ AcbAt st5 (scrPtr + 80#64) encY ⋆
      AcbSlot (scrPtr + 160#64) ⋆ AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R)) m11 := by
    unfold AcbCtxPtrs
    framecalc using hm11
  have hm11Arb := acbCtxPtrs_to_arbCtx hs1.1 hs1.2.1 hs1.2.2 hm11Acb
  exact eq_loop_init_post hs1 hwf5 hExt15 hPxCn hPxUn hPyCn hPyUn (by framecalc using hm11Arb)

private theorem eq_hw0_fail_w (gPtr qxPtr qyPtr : BitVec 64)
  {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY lenG lenX lenY : Nat} {st st5 : PoolState} {ar ar3 : ArenaState}
    {G Qx Qy Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dG dQX dQY dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} (m9 : Mem 64)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwf5 : st5.Wf) (hExt15 : st.Extends st5)
    (hm9 : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
        BiPool.At poolPtr st5 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R) m9) :
    EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar ar3 Px Py encX encY zx zy dG dQX dQY dPX dPY R 0#64 m9 := by
  have hm9Acb : (AcbCtxPtrs arbPtr poolPtr st5 scrPtr scrCap ⋆
      (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆
      WithDom (FmpzPolyAtCap st5 gPtr G lenG) dG ⋆ WithDom (FmpzPolyAtCap st5 qxPtr Qx lenX) dQX ⋆
      WithDom (FmpzPolyAtCap st5 qyPtr Qy lenY) dQY ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st5 xPtr Px allocX) dPX ⋆ AcbAt st5 (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st5 yPtr Py allocY) dPY ⋆ AcbAt st5 (yPtr + 24#64) encY ⋆ R)) m9 := by
    unfold AcbCtxPtrs
    framecalc using hm9
  have hm9Arb := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit hm9Acb
  exact eq_hw0_fail hcap58 hscrPos hscrFit hwf5 hExt15 (by framecalc using hm9Arb)

private theorem eq_len_read_w {st : PoolState} (pPtr : BitVec 64) (P : FmpzPoly) {allocP : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m) :
    loadVal m i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
  (q_eq_poly_info hm).2.2

private theorem eq_divex_need {A B : FmpzPoly} {alloc : Nat} (hAne : A ≠ [])
    (h1 : 1 < B.length) (h2 : A.length ≤ alloc) :
    (if A = [] then 0 else A.length - B.length + 1) ≤ alloc := by
  have _ : 1 ≤ A.length := List.length_pos_iff.mpr hAne
  simp [hAne]; omega

private theorem eq_join_inv_exit_raw {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr :
    BitVec 64} {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {eqJ : BitVec 64} {mJ : Mem 64}
    {Q : Post [i64]}
    (hQRaw : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆ AcbAt st' (xPtr + 24#64) encX ⋆
       WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆ AcbAt st' (yPtr + 24#64) encY ⋆ R) m' →
      Q (rc, ()) m')
    (hJ : EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY
      st ar Px Py encX encY zx zy dPX dPY R eqJ mJ) :
    storeOk mJ i64 (arenaPtr + 8#64) ∧ Q (eqJ,
      ()) (storeMem mJ i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨stJ, arJ, dDead, h01, hwfJ, hExtJ, hwfArJ, hbuf, hcap, htop, hcov, hSnd, hmJ⟩ := hJ
  obtain ⟨hokA, hmA⟩ :=
    qqbarCtxPtrs_release_frame (ar0 := ar) (m :=
      mJ) hwfArJ hbuf hcap htop hcov (by framecalc using hmJ)
  exact ⟨hokA, hQRaw eqJ stJ _ h01 hwfJ hExtJ hSnd (by framecalc using hmA)⟩

private theorem eq_ovl_fail_raw {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st st1 : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hQRaw : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆ AcbAt st' (xPtr + 24#64) encX ⋆
       WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆ AcbAt st' (yPtr + 24#64) encY ⋆ R) m' →
      Q (rc, ()) m')
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hm1 : (AcbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ AcbAt st1 (xPtr + 24#64) encX ⋆
      AcbAt st1 (yPtr + 24#64) encY ⋆
      EqOvlR ctx polyPtr arbPtr poolPtr arenaPtr xPtr yPtr allocX allocY st ar Px Py dPX dPY R)
      m1) :
    Q (0#64, ()) m1 := by
  unfold EqOvlR at hm1
  have hctx1 := qqbarCtxPtrs_pack (m := m1) hcap58 hscrPos hscrFit
    (by unfold AcbCtxPtrs at hm1; framecalc using hm1)
  have hP1x := sep_mono (P' := WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hctx1 : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m1)
  have hP1y := sep_mono (P' := WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hP1x : (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m1)
  exact hQRaw 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1 (fun h => absurd h (by decide))
    (by framecalc using hP1y)

private theorem eq_short_circuit_linear_raw {Γ : Env}
    (hPolyEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dPX dPY dEX dEY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwfSt : st.Wf) (hPxNorm : zPolyIsNormal Px)
    (hPxRt : evalZPolyC Px zx = (0, 0)) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hltX : Px.length < 2 ^ 58) (hltY : Py.length < 2 ^ 58)
    (hx2 : BitVec.ofNat 64 Px.length = 2#64) (hy2 : BitVec.ofNat 64 Py.length = 2#64)
    (hu2 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R) m)
    (hQRaw : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆ AcbAt st' (xPtr + 24#64) encX ⋆
       WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆ AcbAt st' (yPtr + 24#64) encY ⋆ R) m' →
      Q (rc, ()) m')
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
  have hmRaw : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ AcbAt st (xPtr + 24#64) encX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ AcbAt st (yPtr + 24#64) encY ⋆ R) m := by
    have h1 := withDom_elim
      (by framecalc using hu2 : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    have h2 := withDom_elim
      (by framecalc using h1 : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m)
    framecalc using h2
  have hmPxAt := withDom_elim (by framecalc using hctxU :
    (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
  have hmPyAt := withDom_elim (by framecalc using hmPxAt :
    (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m)
  have hmPx := sep_mono (P' := FmpzPolyAt st xPtr Px) (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hmPyAt : (FmpzPolyAtCap st xPtr Px allocX ⋆ _) m)
  have hmPy := sep_mono (P' := FmpzPolyAt st yPtr Py) (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hmPx : (FmpzPolyAtCap st yPtr Py allocY ⋆ _) m)
  refine wp_call_spec hPolyEq ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, Py, _, hwfSt, by framecalc using hmPy, ?_⟩
  dsimp only; wp_unfold
  by_cases hpeq : Px = Py
  · simp only [hpeq, ↓reduceIte]
    refine hQRaw 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) (fun _ => ?_) hmRaw
    subst hpeq
    rcases Px with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlenX
    have hc1Nz : c1 ≠ 0 := by
      have := zPolyIsNormal_last_ne_zero hPxNorm (by simp); simpa using this
    rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1Nz] at hPxRt hPyRt
    exact hPxRt.trans hPyRt.symm
  · simp only [hpeq, ↓reduceIte]
    exact hQRaw 0#64 st m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) hmRaw

private theorem eq_fmpzPolyAt_to_withDom_cap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (alloc : Nat) (dP : BitVec 64 → Prop), (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hNorm, cPtr, hs, tail, hlen, hlt, hden, hsep⟩, hm2⟩ := sep_iff.mp hm
  exact ⟨hs.length + tail.length, (fun k => k ∈ m1), sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨⟨hNorm, cPtr, hs, tail, hlen, rfl, hlt, hden, hsep⟩, fun _ => Iff.rfl⟩, hm2⟩⟩

private theorem eq_acbAt_to_withDom_any {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    ∃ dE : BitVec 64 → Prop, (WithDom (AcbAt st p v) dE ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, hm2⟩ := sep_iff.mp hm
  exact ⟨(fun k => k ∈ m1), sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, fun _ => Iff.rfl⟩, hm2⟩⟩

private theorem eq_fmpzPolyAtCap_sep_ne {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {allocX allocY : Nat} {dPX dPY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ R) m) : xPtr ≠ yPtr := by
  intro heq; subst heq
  have h1 := withDom_elim (by framecalc using hm :
    (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
  have h2 := withDom_elim (by framecalc using h1 :
    (WithDom (FmpzPolyAtCap st xPtr Py allocY) dPY ⋆ _) m)
  obtain ⟨c1, _, _, _, _, _, _, _, hu1⟩ := fmpzPolyAtCap_unpack
    (by framecalc using h2 : (FmpzPolyAtCap st xPtr Px allocX ⋆ _) m)
  obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
    (by framecalc using hu1 : (FmpzPolyAtCap st xPtr Py allocY ⋆ _) m)
  exact cell64_sep_ne (by framecalc using hu2 : (cell64 xPtr c1 ⋆ cell64 xPtr c2 ⋆ _) m) rfl

private theorem eq_gcd_cap_pre {polyPtr poolPtr arenaPtr gPtr xPtr yPtr : BitVec 64}
    {st1 : PoolState} {ar3 : ArenaState} {Px Py : FmpzPoly} {lenG allocX allocY : Nat}
    {dG dPX dPY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf1 : st1.Wf) (hwfAr3 : ar3.Wf)
    (hneGX : gPtr ≠ xPtr) (hneGY : gPtr ≠ yPtr) (hneXY : xPtr ≠ yPtr)
    (hwsGGe : max Px.length Py.length ≤ lenG)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar3 ⋆
      WithDom (FmpzPolySlotCap gPtr lenG) dG ⋆
      WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
      WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ R) m4)
    (hOk : ∀ (st2 : PoolState) (G0 : FmpzPoly) (m5 : Mem 64),
      st2.Wf → st1.Extends st2 →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar3 ⋆
       WithDom (FmpzPolyAtCap st2 gPtr G0 lenG) dG ⋆
       WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
       WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆ R) m5 → Q (1#64, ()) m5)
    (hFail : ∀ (st2 : PoolState) (m5 : Mem 64),
      st2.Wf → st1.Extends st2 →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar3 ⋆
       WithDom (FmpzPolySlotCap gPtr lenG) dG ⋆
       WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
       WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆ R) m5 → Q (0#64, ()) m5) :
    fmpzPolyGcdCapSpec (polyPtr, gPtr, xPtr, yPtr, ()) m4 Q X := by
  refine ⟨poolPtr, arenaPtr, st1, ar3, Px, Py, lenG, allocX, allocY, dG, dPX, dPY, R, hwf1, hwfAr3,
    by unfold FmpzPolyBinCapPre; simp only [hneGX, hneGY, hneXY, ↓reduceIte]; framecalc using hm,
    fun rcG st2 arG allocG dG' m5 _ hwf2 hExt2 _ _ _ hNoReG =>
      ⟨fun h1G G0 _ hm5 => ?_, fun h0G hm5 => ?_⟩⟩
  · subst h1G; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm5
    simp only [hneGX, hneGY, hneXY, ↓reduceIte] at hm5
    have hnr := hNoReG (eq_gcd_need hwsGGe); rw [hnr.1, hnr.2.1, hnr.2.2] at hm5
    exact hOk st2 G0 m5 hwf2 hExt2 (by framecalc using hm5)
  · subst h0G; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm5
    simp only [hneGX, hneGY, hneXY, ↓reduceIte] at hm5
    have hnr := hNoReG (eq_gcd_need hwsGGe); rw [hnr.1, hnr.2.1, hnr.2.2] at hm5
    exact hFail st2 m5 hwf2 hExt2 (by framecalc using hm5)

private theorem eq_pp_cap_pre {polyPtr poolPtr arenaPtr gPtr : BitVec 64}
    {st2 : PoolState} {ar3 : ArenaState} {G0 : FmpzPoly} {lenG : Nat}
    {dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {m5 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf2 : st2.Wf) (hwfAr3 : ar3.Wf)
    (hm5 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar3 ⋆
      WithDom (FmpzPolyAtCap st2 gPtr G0 lenG) dG ⋆ R) m5)
    (hOk : ∀ (st3 : PoolState) (m6 : Mem 64), st3.Wf → st2.Extends st3 →
      (zPolyIsNormal (zPolyPrimitivePart G0) ∧ (zPolyPrimitivePart G0).length ≤ lenG ∧
       loadVal m6 i64 (gPtr + 8#64) = some (BitVec.ofNat 64 (zPolyPrimitivePart G0).length)) →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
       WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) lenG) dG ⋆ R) m6 → Q (1#64, ()) m6)
    (hFail : ∀ (st3 : PoolState) (m6 : Mem 64), st3.Wf → st2.Extends st3 →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar3 ⋆
       WithDom (FmpzPolySlotCap gPtr lenG) dG ⋆ R) m6 → Q (0#64, ()) m6) :
    fmpzPolyPrimitivePartCapSpec (polyPtr, gPtr, gPtr, ()) m5 Q X := by
  have hG0Le : G0.length ≤ lenG := (q_eq_poly_info
    (by framecalc using hm5 : (WithDom (FmpzPolyAtCap st2 gPtr G0 lenG) dG ⋆ _) m5)).2.1
  refine ⟨poolPtr, arenaPtr, st2, ar3, G0, lenG, lenG, dG, dG, R, hwf2, hwfAr3,
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm5,
    fun rcP st3 arP allocP' dG2 m6 _ hwf3 hExt3 _ _ _ hNoReP =>
      ⟨fun h1P hm6 => ?_, fun h0P hm6 => ?_⟩⟩
  · subst h1P; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm6
    simp only [↓reduceIte] at hm6
    have hnr := hNoReP hG0Le; rw [hnr.1, hnr.2.1, hnr.2.2] at hm6
    have hInfoG := q_eq_poly_info
      (by framecalc using hm6 :
        (WithDom (FmpzPolyAtCap st3 gPtr (zPolyPrimitivePart G0) lenG) dG ⋆ _) m6)
    exact hOk st3 m6 hwf3 hExt3 hInfoG (by framecalc using hm6)
  · subst h0P; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm6
    simp only [↓reduceIte] at hm6
    have hnr := hNoReP hG0Le; rw [hnr.1, hnr.2.1, hnr.2.2] at hm6
    exact hFail st3 m6 hwf3 hExt3 (by framecalc using hm6)

private theorem eq_divex_cap_pre {polyPtr poolPtr arenaPtr qPtr aPtr bPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzPoly} {alloc allocA allocB : Nat}
    {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hne1 : qPtr ≠ aPtr) (hne2 : qPtr ≠ bPtr) (hne3 : aPtr ≠ bPtr)
    (hAne : A ≠ []) (hB1 : 1 < B.length) (hAlloc : A.length ≤ alloc)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap qPtr alloc) dRes ⋆
      WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m)
    (hOk : ∀ (st' : PoolState) (Qp : FmpzPoly) (m' : Mem 64),
      st'.Wf → st.Extends st' → zPolyMul Qp B = A →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolyAtCap st' qPtr Qp alloc) dRes ⋆
       WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolySlotCap qPtr alloc) dRes ⋆
       WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m') :
    fmpzPolyDivexactCapSpec (polyPtr, qPtr, aPtr, bPtr, ()) m Q X := by
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, hwfAr,
    by unfold FmpzPolyBinCapPre; simp only [hne1, hne2, hne3, ↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dRes' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1 Qp _ hMul hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hnr := hNoRe (eq_divex_need hAne hB1 hAlloc); rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' Qp m' hwf' hExt' hMul (by framecalc using hm')
  · subst h0; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hnr := hNoRe (eq_divex_need hAne hB1 hAlloc); rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (by framecalc using hm')

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
private theorem qqbar_equal_disj_core (Γ : Env)
    (hPolyEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec)
    (hAcbOvl : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbHull : Γ.Has "qqbar_acb_hull" qqbarAcbHullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64}
    {scrCap allocX allocY : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {encX encY : AcbVal} {zx zy : CComplex}
    {dPX dEX dPY dEY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hnePtr : xPtr ≠ yPtr) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hPxNe : Px ≠ []) (hPxRt : evalZPolyC Px zx = (0, 0))
    (hPxCn : encX.contains zx) (hPxUn : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hPyNe : Py ≠ []) (hPyRt : evalZPolyC Py zy = (0, 0))
    (hPyCn : encY.contains zy) (hPyUn : ∀ w, encY.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hu2 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R) m)
    (hQRaw : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → zx = zy) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆ AcbAt st' (xPtr + 24#64) encX ⋆
       WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆ AcbAt st' (yPtr + 24#64) encY ⋆ R) m' →
      Q (rc, ()) m') :
    Func.wp Γ qqbar_equal.body (ctx, xPtr, yPtr, ()) m Q X := by
  dsimp only [Func.wp, qqbar_equal, qqbar_equal_body]
  fbranch heqPtr _hnePtr'
  · exact absurd heqPtr hnePtr
  · obtain ⟨hPxNorm, hltX, hldLenX, hPyNorm, hltY, hldLenY, hcap58, hscrPos, hscrFit,
      hldCtx0, _, hldArb0, hldPool0, hctxU⟩ :=
      eq_unpack_pair_reads (ctx := ctx) (polyPtr := polyPtr) (arbPtr := arbPtr)
        (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr) (xPtr := xPtr)
        (yPtr := yPtr) (Px := Px) (Py := Py) (encX := encX) (encY := encY)
        (dPX := dPX) (dEX := dEX) (dPY := dPY) (dEY := dEY) (R := R) (m := m) hu2
    wp_unfold; refine ⟨polyPtr, hldCtx0, poolPtr, hldPool0, arbPtr, hldArb0, ?_⟩
    refine wp_join_group (fun _ m0 => m = m0)
      (fun _ _ m0 hEq => by
        subst hEq
        refine wp_call_spec (hAcbOvl.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨poolPtr, scrPtr, scrCap, st, encX, encY,
          EqOvlR ctx polyPtr arbPtr poolPtr arenaPtr xPtr yPtr allocX allocY st ar Px Py dPX dPY R,
          hwfSt, hcap58, hscrPos, hscrFit, eq_ovl_pre_r hctxU, fun rcO st1 m1 _ hwf1 hExt1 _ hm1 =>
            ?_⟩
        dsimp only; fbranch hov0 hov1
        · exact eq_ovl_fail_raw hQRaw hcap58 hscrPos hscrFit hwf1 hExt1 hm1
        · obtain ⟨hwfAr0, hldC1, hldA1, hldTop, hldLX1, hldLY1, huE⟩ :=
            eq_enter_gen_wrap xPtr yPtr Px Py m1 hwfAr hExt1 hcap58 hscrPos hscrFit hm1
          wp_unfold; refine ⟨polyPtr, hldC1, arenaPtr, hldA1, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
          fjoin_vars (inv := fun maxl mM => m1 = mM ∧ maxl.toNat = max Px.length Py.length)
          · rintro ⟨rfl, hmaxEq⟩
            let EqJoinInv' :=
              EqJoinInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr scrCap allocX allocY st
                ar Px Py encX encY zx zy dPX dPY R
            refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
            refine ⟨ar.clearRetired, _, hwfAr0, by omega, by
              framecalc using huE, fun gPtr ar1 m2 hwfAr1 hExtAr1 hgRes => ?_⟩
            dsimp only; obtain ⟨dG0, hcovG, hm2⟩ := optZpSlot_of_alloc hgRes
            wp_unfold;
            refine ⟨BitVec.ofNat 64 Px.length, eq_len_read_w xPtr Px (by framecalc using hm2), ?_⟩
            refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
            refine ⟨ar1, _, hwfAr1, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
              by framecalc using hm2, fun qxPtr ar2 m3 hwfAr2 hExtAr2 hqxRes => ?_⟩
            dsimp only; obtain ⟨dQX0, hcovQX, hm3⟩ := optZpSlot_of_alloc hqxRes
            wp_unfold;
            refine ⟨BitVec.ofNat 64 Py.length, eq_len_read_w yPtr Py (by framecalc using hm3), ?_⟩
            refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
            refine ⟨ar2, _, hwfAr2, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
              by framecalc using hm3, fun qyPtr ar3 m4 hwfAr3 hExtAr3 hqyRes => ?_⟩
            dsimp only; obtain ⟨dQY0, hcovQY, hm4⟩ := optZpSlot_of_alloc hqyRes
            have hCtx := And.intro hcap58 (And.intro hscrPos hscrFit)
            have hAr3 := eq_cov3_wrap hwfAr2 hwfAr3 hExtAr1 hExtAr2 hExtAr3 hcovG hcovQX hcovQY
            fjoin_vars (inv := fun eqJ mJ => EqJoinInv' eqJ mJ)
            · intro hJ'
              wp_unfold; exact eq_join_inv_exit_raw hQRaw hJ'
            · have hAllocFail : EqJoinInv' 0#64 m4 :=
                eq_alloc_3zp_fail' hCtx hwf1 hExt1 hAr3 (by framecalc using hm4)
              fbranch hgNz hgZ
              · fbranch hqxNz hqxZ
                · fbranch hqyNz hqyZ
                  · obtain ⟨lenG, lenX, lenY, hwsGLt, hwsXLt, hwsYLt, hwsGGe, hwsXGe, hwsYGe, hneGX,
                      hneGY, hneXY, hldP4, hBinGcd⟩ :=
                      eq_bin_gcd_pre_w arbPtr scrPtr xPtr yPtr ar m4 hgNz hqxNz hqyNz hmaxEq hltX
                        hltY hPxNe hPyNe (by framecalc using hm4)
                    let dG := dG0; let dQX := dQX0; let dQY := dQY0
                    wp_unfold; refine ⟨polyPtr, hldP4, ?_⟩
                    refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
                    refine eq_gcd_cap_pre (dG := dG) hwf1 hwfAr3 hneGX hneGY hneXY hwsGGe
                      (by framecalc using hBinGcd)
                      (fun st2 G0 m5 hwf2 hExt2 hm5 => ?_) (fun st2 m5 hwf2 hExt2 hm5 => ?_)
                    · dsimp only; fbranch hgOk hgBad
                      · wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hm5), ?_⟩
                        refine wp_call_spec hPrimPart ?_; dsimp only [vals, Arg.val]
                        refine eq_pp_cap_pre hwf2 hwfAr3 (by framecalc using hm5)
                          (fun st3 m6 hwf3 hExt3 hInfoG hm6 => ?_)
                          (fun st3 m6 hwf3 hExt3 hm6 => ?_)
                        · dsimp only; fbranch hpOk hpBad
                          · let G := zPolyPrimitivePart G0
                            wp_unfold; refine ⟨BitVec.ofNat 64 G.length, hInfoG.2.2, ?_⟩
                            fbranch hgGt1 hgLe1
                            · obtain ⟨hG1, hneQX, hneQG, hneXG, hBinDx⟩ :=
                                eq_post_pp_prep_w xPtr gPtr qxPtr m6 hExt3 hInfoG hwsGLt hgGt1
                                  (by framecalc using hm6)
                              refine ⟨polyPtr, loadVal_cell64 (by framecalc using hBinDx), ?_⟩
                              refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
                              refine eq_divex_cap_pre (dRes := dQX) hwf3 hwfAr3 hneQX hneQG hneXG
                                hPxNe hG1 hwsXGe (by framecalc using hBinDx)
                                (fun st4 Qx m7 hwf4 hExt4 hMulQx hm7 => ?_)
                                (fun st4 m7 hwf4 hExt4 hm7 => ?_)
                              · dsimp only; fbranch hdxOk hdxBad
                                · obtain ⟨hneQY, hneQYG, hneYG, hBinDy⟩ :=
                                    eq_dx_ok_prep yPtr gPtr qyPtr G m7
                                    hExt3 hExt4 (by framecalc using hm7)
                                  wp_unfold;
                                  refine ⟨polyPtr, loadVal_cell64 (by framecalc using hBinDy), ?_⟩
                                  refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
                                  refine eq_divex_cap_pre (dRes := dQY) hwf4 hwfAr3 hneQY hneQYG
                                    hneYG hPyNe hG1 hwsYGe (by framecalc using hBinDy)
                                    (fun st5 Qy m8 hwf5 hExt5 hMulQy hm8 => ?_)
                                    (fun st5 m8 hwf5 hExt5 hm8 => ?_)
                                  · dsimp only; fbranch hdyOk hdyBad
                                    · obtain ⟨hExt15, hQxNorm, hQyNorm, hldS, hldC, hu8⟩ :=
                                        eq_dy_ok_prep ctx arbPtr gPtr qxPtr qyPtr m8 hCtx hExt1
                                          hExt2 hExt3 hExt4 hExt5 ⟨rfl, rfl, rfl⟩
                                          (by framecalc using hm8)
                                      wp_unfold;
                                      refine ⟨scrPtr, hldS, BitVec.ofNat 64 scrCap, hldC, ?_⟩
                                      refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                                      refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
                                        by framecalc using hu8, fun wPtr m9 hwRes => ?_⟩
                                      dsimp only
                                      let ScrJoin :=
                                        EqScrJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr
                                          yPtr scrCap allocX allocY st ar ar3 Px Py encX encY zx zy
                                            dG dQX dQY dPX dPY R
                                      fjoin_vars (inv := fun eqS mS => ScrJoin eqS mS)
                                      · intro hS
                                        obtain ⟨hok1, hok2, hmR⟩ := eq_scr_restore_exit hCtx hAr3 hS
                                        wp_unfold; exact ⟨hok1, hok2, hJ eqS _ hmR⟩
                                      · fbranch hwNz hwZ
                                        · rcases hwRes with ⟨h0, _⟩ | ⟨hwEq, _, h400Le, hm9⟩
                                          · exact absurd h0 hwNz
                                          · obtain ⟨h400Le, hs1, hw1p, hm9s⟩ :=
                                              eq_prep400_w ctx arbPtr gPtr qxPtr qyPtr m9 hcap58
                                                hscrPos hscrFit hwEq h400Le
                                                (by framecalc using hm9)
                                            wp_unfold;
                                            refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨st5, encX, _, hwf5, by
                                              rw [hwEq]; framecalc using hm9s, fun m10 hm10 => ?_⟩
                                            rw [hwEq] at hm10; wp_unfold
                                            refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨st5, encY, _, hwf5, by
                                              rw [hw1p]; framecalc using hm10, fun m11 hm11 => ?_⟩
                                            rw [hw1p] at hm11; unfold AcbCtxPtrs at hm11
                                            refine wp_call_spec hMaxBits ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨st5, Px, allocX, dPX, _, hwf5, by
                                              framecalc using hm11, fun _ => ?_⟩
                                            dsimp only; refine wp_call_spec hMaxBits ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨st5, Py, allocY, dPY, _, hwf5, by
                                              framecalc using hm11, fun _ => ?_⟩
                                            dsimp only
                                            refine wp_join_group (fun xs mB => ScrJoin xs.1 mB)
                                              (fun _ xs mB hI => by
                                                wp_unfold;
                                                exact hJ xs.1 mB hI) (fun Jbrk hJbrk => ?_)
                                            fwhile_vars (μ := fun pr => 4097 - pr.toNat)
                                              (inv := fun pr mL =>
                                                EqWhileInv ctx polyPtr arbPtr poolPtr arenaPtr
                                                  scrPtr xPtr yPtr gPtr qxPtr qyPtr
                                                scrCap lenG lenX lenY allocX allocY st ar ar3 G Qx
                                                  Qy Px Py encX encY zx zy dG dQX dQY dPX dPY R pr
                                                    mL)
                                            · rintro ⟨stL, vw0, vw1, hwfL, hExtL, hprLo, hprHi, hc0,
                                                hu0, hc1, hu1, hmL⟩
                                              fbranch hleMax hgtMax
                                              · have hprLe : pr.toNat ≤ 4096 := hleMax
                                                wp_unfold;
                                                refine eq_call_ovl_w01_wp hAcbOvl hwfL hs1 hwEq hw1p
                                                  hmL fun rcO stA mA hwfA hExtA hmA => ?_
                                                dsimp only;
                                                have hExtLA := PoolState.Extends.trans hExtL hExtA
                                                fbranch hov0 hov1
                                                · exact eq_eval_g_brk hJbrk h400Le hwfA hExtL hExtA
                                                    hmA
                                                · wp_unfold; refine wp_call_spec hClamp ?_;
                                                  dsimp only [vals, Arg.val]
                                                  let LoopInvSt :=
                                                    EqLoopInvSt ctx polyPtr arbPtr poolPtr arenaPtr
                                                      scrPtr xPtr yPtr gPtr qxPtr qyPtr
                                                    scrCap lenG lenX lenY allocX allocY st ar ar3 G
                                                      Qx Qy Px Py vw0 vw1 encX encY dG dQX dQY dPX
                                                        dPY R
                                                  let OkInv :=
                                                    EqOkInv ctx polyPtr arbPtr poolPtr arenaPtr
                                                      scrPtr xPtr yPtr gPtr qxPtr qyPtr
                                                    scrCap lenG lenX lenY allocX allocY st ar ar3 G
                                                      Qx Qy Px Py
                                                  refine wp_join_group (fun _ mG1 => LoopInvSt mG1)
                                                    (fun _ _ mG1 ⟨stG1, hwfG1, hExtG1, hmG1⟩ => by
                                                      refine wp_join_group (fun _ mG =>
                                                        LoopInvSt mG)
                                                        (fun _ _ mG ⟨stG, hwfG, hExtG, hmG⟩ => by
                                                          fjoin_vars (inv := fun ok mX =>
                                                            OkInv Qx vw0 vw0 vw1 encX encY dG dQX
                                                              dQY dPX dPY R ok mX)
                                                          · rintro ⟨stX, hwfX, hExtX, hxOkSnd, hmX⟩
                                                            fjoin_vars (inv := fun ok mY =>
                                                              OkInv Qy vw1 vw0 vw1 encX encY dG dQX
                                                                dQY dPX dPY R ok mY)
                                                            · rintro ⟨stY, hwfY, hExtY, hyOkSnd,
                                                                hmY⟩
                                                              refine wp_join_group (fun _ mR =>
                                                                LoopInvSt mR)
                                                                (fun _ _ mR ⟨stR, hwfR, hExtR,
                                                                  hmR⟩ => by
                                                                  refine eq_call_refine_pair_wp
                                                                    hRefine hwfR hwEq hPxNe hPyNe
                                                                      hPxRt hPyRt hc0 hu0 hc1 hu1
                                                                        hmR
                                                                    (fun stR2 vw0' vw1' mR2 hwfR2
                                                                      hExtR2 hc0' hu0' hc1' hu1'
                                                                        hmR2 => by
                                                                      obtain ⟨_, hDec, hInv⟩ :=
                                                                        eq_refine_next_ok hExtR
                                                                          hExtR2 hwfR2 hprHi hprLe
                                                                            hprLo hc0' hu0' hc1'
                                                                              hu1' hmR2
                                                                      wp_unfold;
                                                                      exact hBack
                                                                        (pr * 2#64) mR2 hDec hInv)
                                                                    (fun stRb mRb hwfRb hExtRb hmRb
                                                                      => by
                                                                      wp_unfold;
                                                                      exact hJbrk (0#64, pr,
                                                                        ()) mRb
                                                                          (eq_refine_brk_inv h400Le
                                                                            hwfRb hExtR hExtRb
                                                                              hmRb)))
                                                                (fun Jref hJref => ?_)
                                                              fbranch hx1 hx0
                                                              · fbranch hy1 hy0
                                                                · refine eq_call_hull_deriv_wp
                                                                    hAcbHull hDeriv hAcbCon0 hwfY
                                                                      hwEq hmY
                                                                    (fun stD vHull vD mD hwfD hExtD
                                                                      hsub0 hsub1 hD hNoZ hmD => by
                                                                      wp_unfold;
                                                                      exact eq_hull_exit_wrap hJbrk
                                                                        h400Le hwfD hExtY hExtD
                                                                        hPxNe hPyNe hMulQx hMulQy
                                                                          hPxRt hPyRt hc0 hc1
                                                                            (hxOkSnd hx1)
                                                                              (hyOkSnd hy1)
                                                                        hQxNorm hQyNorm hsub0 hsub1
                                                                          hD hNoZ hmD)
                                                                    (fun stD mD hwfD hExtD hmD => by
                                                                      wp_unfold;
                                                                      exact hJref () mD
                                                                        (eq_hull_cont_inv hwfD hExtY
                                                                          hExtD hmD))
                                                                · exact hJref () mY
                                                                    (eq_hull_cont_inv hwfY hExtY
                                                                      (PoolState.Extends.refl stY)
                                                                        hmY)
                                                              · exact hJref () mY
                                                                  (eq_hull_cont_inv hwfY hExtY
                                                                    (PoolState.Extends.refl stY)
                                                                      hmY)
                                                            · have hInfoQy :=
                                                                (eq_poly_info_eqloop
                                                                  (Or.inl rfl) hmX).1 rfl
                                                              wp_unfold;
                                                              refine ⟨BitVec.ofNat 64 Qy.length,
                                                                hInfoQy.2.2, ?_⟩
                                                              fbranch hqyLe1 hqyGt1
                                                              · exact hJ 1#64 mX
                                                                  (eq_eval_ok_le1 hInfoQy hwsYLt
                                                                    hwfX hExtX hqyLe1 hmX)
                                                              · refine eq_eval_loop_poly_wp (PA :=
                                                                  Qy) (allocPA := lenY) (dPA :=
                                                                    dQY) (vZ := vw1)
                                                                  hEval hAcbCon0 hwfX hwEq
                                                                    (eq_split_qy hw1p) hmX
                                                                  (fun stE vEv mE hwfE hExtE hev
                                                                    hNoZ hmE => by
                                                                    wp_unfold;
                                                                    exact hJ 1#64 mE
                                                                      (eq_eval_ok_ok hwfE hExtX
                                                                        hExtE hev hNoZ hmE))
                                                                  (fun stE mE hwfE hExtE hmE => by
                                                                    wp_unfold;
                                                                    exact hJ 0#64 mE
                                                                      (eq_eval_ok_fail hwfE hExtX
                                                                        hExtE hmE))
                                                          · have hInfoQx :=
                                                              (eq_poly_info_eqloop
                                                                (Or.inr rfl) hmG).2 rfl
                                                            wp_unfold;
                                                            refine ⟨BitVec.ofNat 64 Qx.length,
                                                              hInfoQx.2.2, ?_⟩
                                                            fbranch hqxLe1 hqxGt1
                                                            · exact hJ 1#64 mG
                                                                (eq_eval_ok_le1 hInfoQx hwsXLt hwfG
                                                                  hExtG hqxLe1 hmG)
                                                            · refine eq_eval_loop_poly_wp (PA :=
                                                                Qx) (allocPA := lenX) (dPA :=
                                                                  dQX) (vZ := vw0)
                                                                hEval hAcbCon0 hwfG hwEq
                                                                  (eq_split_qx hwEq) hmG
                                                                (fun stE vEv mE hwfE hExtE hev hNoZ
                                                                  hmE => by
                                                                  wp_unfold;
                                                                  exact hJ 1#64 mE
                                                                    (eq_eval_ok_ok hwfE hExtG hExtE
                                                                      hev hNoZ hmE))
                                                                (fun stE mE hwfE hExtE hmE => by
                                                                  wp_unfold;
                                                                  exact hJ 0#64 mE
                                                                    (eq_eval_ok_fail hwfE hExtG
                                                                      hExtE hmE)))
                                                        (fun Jg hJg => ?_)
                                                      wp_unfold;
                                                      refine eq_eval_loop_poly_wp (PA :=
                                                        G) (allocPA := lenG) (dPA := dG) (vZ := vw1)
                                                        hEval hAcbCon0 hwfG1 hwEq
                                                          (eq_split_gw1 hw1p) hmG1
                                                        (fun stE _ mE hwfE hExtE _ _ hmE => by
                                                          wp_unfold;
                                                          exact eq_eval_g_brk hJbrk h400Le hwfE
                                                            hExtG1 hExtE hmE)
                                                        (fun stE mE hwfE hExtE hmE => by
                                                          wp_unfold;
                                                          exact hJg () mE
                                                            (eq_hull_cont_inv hwfE hExtG1 hExtE
                                                              hmE)))
                                                    (fun Jg1 hJg1 => ?_)
                                                  wp_unfold;
                                                  refine eq_eval_loop_poly_wp (PA := G) (allocPA :=
                                                    lenG) (dPA := dG) (vZ := vw0)
                                                    hEval hAcbCon0 hwfA hwEq (eq_split_gw0 hwEq) hmA
                                                    (fun stE _ mE hwfE hExtE _ _ hmE => by
                                                      wp_unfold;
                                                      exact eq_eval_g_brk hJbrk h400Le hwfE hExtLA
                                                        hExtE hmE)
                                                    (fun stE mE hwfE hExtE hmE => by
                                                      wp_unfold;
                                                      exact hJg1 () mE
                                                        (eq_hull_cont_inv hwfE hExtLA hExtE hmE))
                                              · exact hJbrk (0#64, pr,
                                                  ()) mL
                                                    (eq_exit400 h400Le (Or.inl rfl) hwfL hExtL
                                                      (fun h => by cases h) hmL)
                                            · wp_unfold
                                              exact hJ 128#64 m11
                                                (eq_loop_init_post_w m11 hs1 hwf5 hExt15 hPxCn hPxUn
                                                  hPyCn hPyUn
                                                (by framecalc using hm11))
                                        · rcases hwRes with ⟨_, hm9⟩ | ⟨_, hne, _⟩
                                          · exact hJ 0#64 m9
                                              (eq_hw0_fail_w gPtr qxPtr qyPtr m9 hcap58 hscrPos
                                                hscrFit hwf5 hExt15
                                              (by framecalc using hm9))
                                          · exact absurd hwZ hne
                                    · exact absurd hdyBad (by decide)
                                  · dsimp only; fbranch hdyOk hdyBad
                                    · exact absurd hdyOk (by decide)
                                    · exact hJ 0#64 m8 (eq_fail_dy_wrap hCtx hwf5 hExt1 hExt2 hExt3
                                        hExt4 hExt5 hAr3 ⟨rfl, rfl, rfl⟩ (by framecalc using hm8))
                                · exact absurd hdxBad (by decide)
                              · dsimp only; fbranch hdxOk hdxBad
                                · exact absurd hdxOk (by decide)
                                · exact hJ 0#64 m7 (eq_fail_dx_wrap hCtx hwf4 hExt1 hExt2 hExt3
                                    hExt4 hAr3 ⟨rfl, rfl, rfl⟩ (by framecalc using hm7))
                            · exact hJ 0#64 m6
                                (eq_fail_g1_wrap hCtx hwf3 hExt1 hExt2 hExt3 hAr3
                                  (by framecalc using hm6))
                          · exact absurd hpBad (by decide)
                        · dsimp only; fbranch hpOk hpBad
                          · exact absurd hpOk (by decide)
                          · exact hJ 0#64 m6 (eq_fail_pp_wrap (m5 := m5) hCtx hwf3 hExt1 hExt2
                              hExt3 hAr3 (by framecalc using hm5) (fun _ => ⟨rfl, rfl, rfl⟩)
                              (by framecalc using hm6))
                      · exact absurd hgBad (by decide)
                    · dsimp only; fbranch hgOk hgBad
                      · exact absurd hgOk (by decide)
                      · exact hJ 0#64 m5 (eq_fail_g_wrap hCtx hwf2 hExt1 hExt2 hAr3 ⟨rfl, rfl, rfl⟩
                          (by framecalc using hm5))
                  · exact hJ 0#64 m4 hAllocFail
                · exact hJ 0#64 m4 hAllocFail
              · exact hJ 0#64 m4 hAllocFail
          · wp_unfold;
            refine ⟨BitVec.ofNat 64 Px.length, hldLX1, BitVec.ofNat 64 Py.length, hldLY1, ?_⟩
            fbranch hgtXY hleXY
            · refine ⟨BitVec.ofNat 64 Px.length, hldLX1,
                hJ (BitVec.ofNat 64 Px.length) m1 (eq_maxl_step hltX hltY hgtXY)⟩
            · refine ⟨BitVec.ofNat 64 Py.length, hldLY1,
                hJ (BitVec.ofNat 64 Py.length) m1 (eq_maxl_step_le hltX hltY hleXY)⟩)
      (fun Jgen hJgen => ?_)
    wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLenX, ?_⟩
    fbranch hx2 hxNe2
    · refine ⟨BitVec.ofNat 64 Py.length, hldLenY, ?_⟩
      fbranch hy2 hyNe2
      · exact eq_short_circuit_linear_raw hPolyEq hwfSt hPxNorm hPxRt hPyRt hltX hltY hx2 hy2
          hu2 hQRaw (by framecalc using hctxU)
      · exact hJgen () m rfl
    · exact hJgen () m rfl

theorem qqbar_equal_wp (Γ : Env)
    (hPolyEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec)
    (hAcbOvl : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbHull : Γ.Has "qqbar_acb_hull" qqbarAcbHullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarEqualFullSpec xs m Q X → Func.wp Γ qqbar_equal.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  by_cases heqPtr : xPtr = yPtr
  · subst heqPtr
    dsimp only [Func.wp, qqbar_equal, qqbar_equal_body]
    fbranch _heq hne
    · exact eq_same_ptr_ok hwfSt hm hQ
    · exact absurd rfl hne
  · unfold QqbarCmpPairDom at hm; simp only [heqPtr, ↓reduceIte] at hm
    obtain ⟨encX, allocX, dPX, dEX, hPxNe, hPxRt, hPxCn, hPxUn, hdXEq, hu1⟩ :=
      qqbarIsoAt_withDom_unpack (by framecalc using hm :
        (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
    obtain ⟨encY, allocY, dPY, dEY, hPyNe, hPyRt, hPyCn, hPyUn, hdYEq, hu2⟩ :=
      qqbarIsoAt_withDom_unpack (by framecalc using hu1 :
        (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)
    have hRepackXY := eq_repack_xy (m := m) heqPtr hPxNe hPxRt hPxCn hPxUn hdXEq
      hPyNe hPyRt hPyCn hPyUn hdYEq (by framecalc using hu2)
    exact qqbar_equal_disj_core Γ hPolyEq hAcbOvl hAllocZp hGcd hPrimPart hDivex hScrAlloc
      hAcbSet hMaxBits hClamp hEval hAcbCon0 hAcbHull hDeriv hRefine heqPtr hwfSt hwfAr
      hPxNe hPxRt hPxCn hPxUn hPyNe hPyRt hPyCn hPyUn (by framecalc using hu2)
      (fun rc st' m' h01 hwf' hExt' hSnd hm' =>
        hQ rc st' m' h01 hwf' hExt' hSnd (hRepackXY st' m' hm'))

theorem qqbar_equal_ca_wp (Γ : Env)
    (hPolyEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec)
    (hAcbOvl : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbHull : Γ.Has "qqbar_acb_hull" qqbarAcbHullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, CaDeps.qqbarEqualCtxSpec xs m Q X → Func.wp Γ qqbar_equal.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, encX, encY, zx, zy, R,
     hwfSt, hwfAr, hPxLen, hPyLen, hPxRt, hPyRt, hQSepX, hQSepY, hm, hQ⟩
  have hPxNe : Px ≠ [] := by intro h; subst h; simp at hPxLen
  have hPyNe : Py ≠ [] := by intro h; subst h; simp at hPyLen
  have hmQ : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      FmpzPolyAt st xPtr Px ⋆ AcbAt st (xPtr + 24#64) encX ⋆
      FmpzPolyAt st yPtr Py ⋆ AcbAt st (yPtr + 24#64) encY ⋆ R) m := hm
  obtain ⟨allocX, dPX, h1⟩ := eq_fmpzPolyAt_to_withDom_cap
    (by framecalc using hmQ : (FmpzPolyAt st xPtr Px ⋆ _) m)
  obtain ⟨dEX, h2⟩ := eq_acbAt_to_withDom_any
    (by framecalc using h1 : (AcbAt st (xPtr + 24#64) encX ⋆ _) m)
  obtain ⟨allocY, dPY, h3⟩ := eq_fmpzPolyAt_to_withDom_cap
    (by framecalc using h2 : (FmpzPolyAt st yPtr Py ⋆ _) m)
  obtain ⟨dEY, h4⟩ := eq_acbAt_to_withDom_any
    (by framecalc using h3 : (AcbAt st (yPtr + 24#64) encY ⋆ _) m)
  have hnePtr : xPtr ≠ yPtr := eq_fmpzPolyAtCap_sep_ne (m := m) (by
    framecalc using h4 :
      (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
       WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m)
  exact qqbar_equal_disj_core Γ hPolyEq hAcbOvl hAllocZp hGcd hPrimPart hDivex hScrAlloc
    hAcbSet hMaxBits hClamp hEval hAcbCon0 hAcbHull hDeriv hRefine hnePtr hwfSt hwfAr
    hPxNe hPxRt hQSepX.1 hQSepX.2 hPyNe hPyRt hQSepY.1 hQSepY.2 (by framecalc using h4)
    (fun rc st' m' h01 hwf' hExt' hSnd hm' => by
      have hDropX := sep_mono (P' := FmpzPolyAt st' xPtr Px)
        (fun _ hx => fmpzPolyAtCap_to_at hx.1)
        (by framecalc using hm' : (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆ _) m')
      have hDropY := sep_mono (P' := FmpzPolyAt st' yPtr Py)
        (fun _ hy => fmpzPolyAtCap_to_at hy.1)
        (by framecalc using hDropX : (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆ _) m')
      have hCaCtx : CaQqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr scrPtr scrCap st' ar =
          QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap := rfl
      exact hQ rc st' m' h01 ⟨hwf', hExt'⟩ hSnd (by rw [hCaCtx]; framecalc using hDropY))

#assert_std3 qqbar_simplify_poly_wp
#assert_std3 qqbar_equal_wp
#assert_std3 qqbar_equal_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
