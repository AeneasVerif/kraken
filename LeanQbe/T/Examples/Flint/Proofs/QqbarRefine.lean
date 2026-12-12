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
public import LeanQbe.T.Examples.Flint.Proofs.QqbarGeom
import LeanQbe.T.Examples.Flint.Proofs.QqbarRefineBody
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
# FrameCalc WP Proofs for FLINT `qqbar` Point-Newton & Enclosure Refinement (`20`–`21`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `20`–`21` of `Flint/Src/Qqbar.lean`:
* Fn `20`: `qqbar_point_newton_to_box` (heuristic point-Newton + Krawczyk certified sub-box)
* Fn `21`: `qqbar_refine_enclosure` (linear exact path + degree `≥ 2` Interval-Newton loop).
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

/-! ## 1. Pure-Math & Lazy Scratch-Region Helpers for Refinement (`20`–`21`) -/

/-! ## 2. Fn 20: `qqbar_point_newton_to_box` -/

theorem qqbar_point_newton_to_box_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hMidPt : Γ.Has "qqbar_set_mid_point" qqbarSetMidPointSpec)
    (hKrawczyk : Γ.Has "qqbar_krawczyk_cert" qqbarKrawczykCertSpec)
    (hAcbCon : Γ.Has "qqbar_acb_contains" qqbarAcbContainsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, qqbarPointNewtonToBoxSpec xs m Q X →
      Func.wp Γ qqbar_point_newton_to_box.body xs m Q X := by
  rintro ⟨ctx, resPtr, pPtr, zPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_point_newton_to_box, qqbar_point_newton_to_box_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
  have hldScr :=
    arbCtxPtrs_load_scr (by framecalc using hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
  have hldCap :=
    arbCtxPtrs_load_cap (by framecalc using hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
  let JoinInv : BitVec 64 → Mem 64 → Prop := fun certJ mJ =>
    ∃ (stJ : PoolState) (used : Nat) (vresJ : AcbVal),
      (certJ = 0#64 ∨ certJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
      (certJ = 1#64 → (∀ u : CComplex, vresJ.contains u → vz.contains u) ∧
        (∃ z0 : CComplex, vresJ.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
          ∀ u : CComplex, vresJ.contains u → evalZPolyC P u = (0, 0) → u = z0) ∧
        (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
         region scrPtr used ⋆ AcbAt stJ resPtr vresJ ⋆
         WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ) ∧
      (certJ = 0#64 →
        (ArbCtxPtrs ctx pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
         region scrPtr used ⋆ AcbSlot resPtr ⋆
         WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ AcbAt stJ zPtr vz ⋆ R) mJ)
  wp_unfold; refine ⟨scrPtr, hldScr, BitVec.ofNat 64 scrCap, hldCap, ?_⟩
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, scrCap,
    BiPool.At pool st ⋆ AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
      AcbAt st zPtr vz ⋆ R,
    hcap58, hscrPos, hscrFit, by
      unfold AcbCtxPtrs at hctxA; framecalc using hctxA, fun w m1 hwRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun certJ mJ => JoinInv certJ mJ)
  · intro hI; wp_unfold; exact pt_newt_join_body hcap58 hscrPos hscrFit hQ hI
  · fbranch hwNz hwZ
    · rcases hwRes with ⟨h0, _⟩ | ⟨hwEq, _, h400Le, hm1⟩
      · exact absurd h0 hwNz
      · have h400Al : (((if (5 * 80 : BitVec 64).toNat = 0 then 8
            else (5 * 80 : BitVec 64).toNat) + 7) / 8) * 8 = 400 := by decide
        rw [h400Al] at h400Le hm1
        have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h400Le
        obtain ⟨hw00, hw1p, hw2p, hw3p, hw4p, hw5⟩ := pt_newt_ptrs hwEq (m := m1)
          (by framecalc using hm1 : (region scrPtr 400 ⋆ _) m1)
        have hldPool : loadVal m1 i64 ctx = some pool :=
          loadVal_cell64 (by framecalc using hw5 : (cell64 ctx pool ⋆ _) m1)
        refine ⟨pool, hldPool, ?_⟩
        refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
        refine ⟨st, vz, _, hwf, by framecalc using hw5, ?_⟩; dsimp only
        refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
        refine ⟨st, P, allocP, dP, _, hwf, by
          framecalc using hw5, fun _ => ?_⟩; dsimp only; wp_unfold
        have hldLen1 : loadVal m1 i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) := by
          have hR1 := fmpzPolyAtCap_reads (m := m1) (by
            have h1 :=
              withDom_elim (by framecalc using hw5 :
                (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m1)
            framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m1)
          obtain ⟨_, _, _, _, _, _, _, _, _, hL, _, _⟩ := hR1; exact hL
        refine ⟨BitVec.ofNat 64 P.length, hldLen1, ?_⟩
        refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
        refine wp_call_spec hMidPt ?_; dsimp only [vals, Arg.val]
        refine ⟨st, vz, _, hwf, by rw [hwEq]; framecalc using hw5, fun vw0 m2 _ hm2 => ?_⟩
        rw [hwEq] at hm2
        have hExit400_0 : ∀ (stL : PoolState) (mL : Mem 64), stL.Wf → st.Extends stL →
            (ArbCtxPtrs ctx pool stL (scrPtr + 400#64) (scrCap - 400) ⋆
             AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
             AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
             WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) mL →
            JoinInv 0#64 mL := fun stL mL hwfL hExtL hmL =>
          ⟨stL, 400, (.indet, .indet), Or.inl rfl, hwfL, hExtL, h400Le, fun h =>
            absurd h (by decide), fun _ => by
            have hr := acbSlotsAtR_to_region (m := mL) 5 scrPtr (by decide)
              (by simp only [acbSlotsAtR]
                  rw [show scrPtr + 80#64 + 80#64 = scrPtr + 160#64 by rw [BitVec.add_assoc]; rfl,
                      show scrPtr + 160#64 + 80#64 = scrPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
                      show scrPtr + 240#64 + 80#64 = scrPtr + 320#64 by rw [BitVec.add_assoc]; rfl]
                  framecalc using hmL)
            framecalc using hr⟩
        refine wp_join_group (fun xs mB => JoinInv xs.1 mB)
          (fun _ xs mB hI => by wp_unfold; exact hJ xs.1 mB hI) (fun Jbrk hJbrk => ?_)
        fwhile_vars (μ := fun it => 12 - it.toNat) (inv := fun it mL =>
            ∃ (stL : PoolState) (vwL : AcbVal), stL.Wf ∧ st.Extends stL ∧ it.toNat ≤ 12 ∧
              (ArbCtxPtrs ctx pool stL (scrPtr + 400#64) (scrCap - 400) ⋆
               AcbAt stL scrPtr vwL ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
               AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
               WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ AcbAt stL zPtr vz ⋆ R) mL)
        · rintro ⟨stL, vwL, hwfL, hExtL, hitLe, hmL⟩
          have hBrk0 := fun m' (st' : PoolState) hwf' hExt' hm' =>
            hJbrk (0#64, it, ()) m' (hExit400_0 st' m' hwf' hExt' hm')
          fbranch hitLt hitGe
          · have h12 : (12 : BitVec 64).toNat = 12 := rfl; rw [h12] at hitLt
            fbranch hcert0 hcertNz
            · refine wp_join_group
                (fun _ mS => ∃ stS : PoolState, stS.Wf ∧ st.Extends stS ∧
                  (ArbCtxPtrs ctx pool stS (scrPtr + 400#64) (scrCap - 400) ⋆
                   AcbAt stS scrPtr vwL ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
                   AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ AcbSlot resPtr ⋆
                   WithDom (FmpzPolyAtCap stS pPtr P allocP) dP ⋆ AcbAt stS zPtr vz ⋆ R) mS)
                (fun _ _ mS ⟨stS, hwfS, hExtS, hmS⟩ => by
                  wp_unfold; refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scrPtr + 400#64, scrCap - 400, stS, P, allocP, dP, vwL, _, hwfS,
                    by rw [hw1p, hwEq]; framecalc using hmS,
                    fun rc1 st1 vw1 m3 _ hwf1 hExt1 => ⟨fun h1 _ hm3 => ?_, fun h0 hm3 => ?_⟩⟩
                  · subst h1; rw [hw1p, hwEq] at hm3; dsimp only; fbranch h0z h1nz
                    · exact absurd h0z (by decide)
                    · have hExtS1 := PoolState.Extends.trans hExtS hExt1
                      wp_unfold; refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
                      refine ⟨pool, scrPtr + 400#64, scrCap - 400, st1, P, allocP, dP, vwL, _, hwf1,
                        by rw [hw2p, hwEq]; framecalc using hm3,
                        fun rc2 st2 vw2 m4 _ hwf2 hExt2 => ⟨fun h1 _ hm4 => ?_, fun h0 hm4 => ?_⟩⟩
                      · subst h1; rw [hw2p, hwEq] at hm4; dsimp only; fbranch h0z2 h1nz2
                        · exact absurd h0z2 (by decide)
                        · have hExtS2 := PoolState.Extends.trans hExtS1 hExt2
                          obtain ⟨_, _, _, hm4a⟩ := arbCtxPtrs_to_acbCtx
                            (by framecalc using hm4 : (ArbCtxPtrs ctx pool st2 _ _ ⋆ _) m4)
                          wp_unfold; refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
                          refine ⟨st2, vw2, _, hwf2, by
                            unfold AcbCtxPtrs at hm4a; rw [hw2p]; framecalc using hm4a,
                            fun rcZ _ _ => ?_⟩
                          dsimp only; fbranch hhas0 hno0
                          · exact hBrk0 m4 st2 hwf2 hExtS2 (pt_newt_brk_m4 (fun h =>
                              PoolState.Extends.trans hExt1 h)
                              hExt2 (m4 := m4) (by framecalc using hm4a) hsub1)
                          · wp_unfold
                            refine pt_newt_div_wp hAcbDiv hsub1
                              (PoolState.Extends.trans hExt1 hExt2) hExt2
                              (fun _ h2' => PoolState.Extends.trans hExtS h2') hwf2 hw3p hw1p hw2p
                              (by framecalc using hm4a) (fun st3 vw3 m5 hwf3 hExt3 hm5 => ?_)
                              (fun stF m5 hwfF hExtF hmF => by
                                dsimp only; fbranch h0z3 h1nz3
                                · exact hBrk0 m5 stF hwfF hExtF hmF
                                · exact absurd rfl h1nz3)
                            dsimp only; fbranch h0z3 h1nz3
                            · exact absurd h0z3 (by decide)
                            · have hExtS3 := PoolState.Extends.trans hExtS2 hExt3
                              wp_unfold; refine wp_call_spec ((hAcbSub.of_le Spec.le_or_right).of_le
                                Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
                              refine ⟨pool, scrPtr + 400#64, scrCap - 400, st3, vwL, vw3, _, rfl,
                                hwf3,
                                hsub1.1, hsub1.2.1, hsub1.2.2, by
                                  rw [hw3p, hwEq]; framecalc using hm5,
                                fun rc4 st4 vw4 m6 _ hwf4 hExt4 =>
                                  ⟨fun h1 _ hm6 => ?_, fun h0 hm6 => ?_⟩⟩
                              · subst h1; rw [hw3p, hwEq] at hm6; dsimp only; fbranch h0z4 h1nz4
                                · exact absurd h0z4 (by decide)
                                · have hExtS4 := PoolState.Extends.trans hExtS3 hExt4
                                  have hm6ctx :=
                                    pt_newt_sub_collapse hsub1
                                      (PoolState.Extends.trans hExt1 hExt2) hExt3
                                    hExt4 (m6 := m6) (by framecalc using hm6)
                                  obtain ⟨mR, _rR, _, hw0ru⟩ :=
                                    pt_newt_zero_re_unpack (m6 := m6) hm6ctx
                                  wp_unfold; refine wp_call_spec hMagZero ?_;
                                  dsimp only [vals, Arg.val]
                                  refine ⟨_, (by rw [hw00]; framecalc using hw0ru), fun m7 hm7 =>
                                    ?_⟩
                                  rw [hw00] at hm7
                                  obtain ⟨vrNew, hm7re⟩ := arb_zero_rad_repack
                                    (by framecalc using hm7 :
                                      (ArfAt st4 scrPtr mR ⋆ MagAt (scrPtr + 24#64) (some 0) ⋆
                                        _) m7)
                                  refine wp_join_group (fun _ m8 => ∃ viNew : ArbVal,
                                      (ArbCtxPtrs ctx pool st4 (scrPtr + 400#64) (scrCap - 400) ⋆
                                       ArbAt st4 scrPtr vrNew ⋆ ArbAt st4 (scrPtr + 40#64) viNew ⋆
                                       AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
                                       AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
                                         AcbSlot resPtr ⋆
                                       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆
                                         AcbAt st4 zPtr vz ⋆ R) m8)
                                    (fun _ _ m8 ⟨viNew, hm8⟩ => by
                                      have hwP := q_acbAt_pack (by framecalc using hm8 :
                                        (ArbAt st4 scrPtr vrNew ⋆ ArbAt st4 (scrPtr + 40#64) viNew ⋆
                                          _) m8)
                                      wp_unfold;
                                      exact hBack (it + 1#64) m8
                                        (by rw [q_bv64_add1_toNat (by omega)]; omega)
                                        ⟨st4, (vrNew, viNew), hwf4, hExtS4, by
                                          rw [q_bv64_add1_toNat (by omega)]; omega,
                                         by framecalc using hwP⟩)
                                    (fun Jm hJm => ?_)
                                  fbranch hreNz hreZ
                                  · wp_unfold; refine wp_call_spec hArbZero ?_;
                                    dsimp only [vals, Arg.val]
                                    refine ⟨st4, _, hwf4,
                                      q_arbAt_to_slot_sep (by rw [hw00]; framecalc using hm7re :
                                      (ArbAt st4 (w + (0 : BitVec 64) * 80 + 40) vw4.2 ⋆ _) m7),
                                        fun m8 hm8 => ?_⟩
                                    rw [hw00] at hm8; wp_unfold;
                                    exact hJm () m8 ⟨.ball (RatBall.point 0), by
                                      framecalc using hm8⟩
                                  · obtain ⟨mI, rI, _, hw0iu⟩ := q_arbAt_unpack
                                      (by framecalc using hm7re :
                                        (ArbAt st4 (scrPtr + 40#64) vw4.2 ⋆ _) m7)
                                    have hmw24 : scrPtr + (64 : BitVec 64) = scrPtr + 40#64 +
                                      24#64 := by
                                      simp only [BitVec.add_assoc]; rfl
                                    wp_unfold; refine wp_call_spec hMagZero ?_;
                                    dsimp only [vals, Arg.val]
                                    refine ⟨_, (by
                                      rw [hw00, hmw24]
                                      exact magAt_to_slot_sepQ (by framecalc using hw0iu :
                                        (MagAt (scrPtr + 40#64 + 24#64) rI ⋆ _) m7)),
                                      fun m8 hm8 => ?_⟩
                                    rw [hw00, hmw24] at hm8
                                    obtain ⟨viNew, hm8i⟩ :=
                                      pt_newt_zero_im_pack (m8 := m8) (by framecalc using hm8)
                                    wp_unfold; exact hJm () m8 ⟨viNew, by framecalc using hm8i⟩
                              · subst h0; rw [hw3p, hwEq] at hm6; dsimp only; fbranch h0z4 h1nz4
                                · exact hBrk0 m6 st4 hwf4 (PoolState.Extends.trans hExtS3 hExt4)
                                    (pt_newt_brk_m6 hsub1
                                      (PoolState.Extends.trans hExt2
                                        (PoolState.Extends.trans hExt3 hExt4))
                                      hExt1 (m6 := m6) (by framecalc using hm6)
                                      (PoolState.Extends.trans hExt3 hExt4))
                                · exact absurd rfl h1nz4
                      · subst h0; rw [hw2p, hwEq] at hm4; dsimp only; fbranch h0z2 h1nz2
                        · obtain ⟨_, _, _, hm4a⟩ := arbCtxPtrs_to_acbCtx
                            (by framecalc using hm4 : (ArbCtxPtrs ctx pool st2 _ _ ⋆ _) m4)
                          exact hBrk0 m4 st2 hwf2 (PoolState.Extends.trans hExtS1 hExt2)
                            (pt_newt_brk_m4_deriv (fun h => PoolState.Extends.trans hExt1 h)
                              hExt2 (m4 := m4) (by framecalc using hm4a) hsub1)
                        · exact absurd rfl h1nz2
                  · subst h0; rw [hw1p, hwEq] at hm3; dsimp only; fbranch h0z h1nz
                    · have hs0 :=
                        q_acbAt_to_slot_sep (by framecalc using hm3 : (AcbAt st1 scrPtr vwL ⋆ _) m3)
                      have hzp :=
                        sep_mono (P' := AcbAt st1 zPtr vz) (fun _ h => q_acbAt_mono hExt1 h)
                        (by framecalc using hs0 : (AcbAt stS zPtr vz ⋆ _) m3)
                      exact hBrk0 m3 st1 hwf1 (PoolState.Extends.trans hExtS hExt1)
                        (by framecalc using hzp)
                    · exact absurd rfl h1nz)
                (fun Js2 hJs2 => ?_)
              wp_unfold; refine wp_call_spec hKrawczyk ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scrPtr + 400#64, scrCap - 400, stL, P, allocP, dP, vwL, _, hwfL,
                by rw [hw4p, hwEq]; framecalc using hmL,
                fun rcK stK vBox mK _ hwfK hExtK => ⟨fun h1 hUniqK hmK => ?_, fun h0 hmK => ?_⟩⟩
              · subst h1; rw [hw4p, hwEq] at hmK; dsimp only; fbranch hkOk hkBad
                · have hExtLK := PoolState.Extends.trans hExtL hExtK
                  have hmKz := sep_mono (P' := AcbAt stK zPtr vz) (fun _ h => q_acbAt_mono hExtK h)
                    (by framecalc using hmK : (AcbAt stL zPtr vz ⋆ _) mK)
                  wp_unfold; refine wp_call_spec hAcbCon ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scrPtr + 400#64, scrCap - 400, stK, vz, vBox, _, hwfK,
                    by rw [hw4p]; framecalc using hmKz, fun rcC stC mC h01C hwfC hExtC hConC hmC =>
                      ?_⟩
                  rw [hw4p] at hmC; dsimp only; fbranch hcOk hcBad
                  · have hrc1 : rcC = 1#64 := by
                      rcases h01C with h | h; exact absurd h hcOk; exact h
                    have hExtLC := PoolState.Extends.trans hExtLK hExtC
                    wp_unfold; refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
                    dsimp only [vals, Arg.val]
                    refine ⟨stC, vBox, _, hwfC, by rw [hw4p]; framecalc using hmC, fun mF hmF => ?_⟩
                    rw [hw4p] at hmF; wp_unfold
                    exact hJbrk (1#64, it, ()) mF ⟨stC, 400, vBox, Or.inr rfl, hwfC, hExtLC, h400Le,
                      fun _ =>
                        ⟨hConC hrc1, hUniqK, pt_newt_krawczyk_ok_pack (vwL := vwL) hExtC (mF := mF)
                        (by framecalc using hmF)⟩, fun h => by cases h⟩
                  · exact hJs2 () mC ⟨stC, hwfC, PoolState.Extends.trans hExtLK hExtC,
                      pt_newt_krawczyk_fail_pack hExtC (mC := mC) (by framecalc using hmC)⟩
                · exact absurd hkBad (by decide)
              · subst h0; rw [hw4p, hwEq] at hmK; dsimp only; fbranch hkOk hkBad
                · exact absurd hkOk (by decide)
                · have hmKz := sep_mono (P' := AcbAt stK zPtr vz) (fun _ h => q_acbAt_mono hExtK h)
                    (by framecalc using hmK : (AcbAt stL zPtr vz ⋆ _) mK)
                  exact hJs2 () mK ⟨stK, hwfK, PoolState.Extends.trans hExtL hExtK, by
                    framecalc using hmKz⟩
            · exact absurd rfl hcertNz
          · have hs0 := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL scrPtr vwL ⋆ _) mL)
            exact hBrk0 mL stL hwfL hExtL (by framecalc using hs0)
        · wp_unfold
          have hm2ctx := acbCtxPtrs_to_arbCtx (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2
            (by unfold AcbCtxPtrs; framecalc using hm2 :
              (AcbCtxPtrs ctx pool st (scrPtr + 400#64) (scrCap - 400) ⋆ _) m2)
          exact hJ 0#64 m2 ⟨st, vw0, hwf, PoolState.Extends.refl st, Nat.zero_le _, by
            framecalc using hm2ctx⟩
    · rcases hwRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · exact hJ 0#64 m1 ⟨st, 0, (.indet, .indet), Or.inl rfl, hwf, PoolState.Extends.refl st,
          Nat.zero_le _,
          fun h => absurd h (by decide), fun _ => by
            have ha := acbCtxPtrs_to_arbCtx (m := m1) hcap58 hscrPos hscrFit
              (by unfold AcbCtxPtrs; framecalc using hm1 :
                (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m1)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
            framecalc using ha⟩
      · exact absurd hwZ hne

/-! ## 3. Fn 21: `qqbar_refine_enclosure` -/

/-- Strengthened `qqbar_refine_enclosure` spec certifying that for degree `≥ 2` (`3 ≤ P.length`)
failure (`rc = 0`) leaves `z` completely untouched (`AcbAt st' zPtr vz`), needed by
`qqbar_select_sqfree_factor` (L1090). (Batched into `Spec/QqbarFull.lean` post-Checkpoint-4.) -/
@[expose] def qqbarRefineEnclosurePresZSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (acPtr, zPtr, pPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ P ≠ [] ∧ evalZPolyC P z0 = (0, 0) ∧ vz.contains z0 ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr vz ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vz'.contains z0 →
          (∀ w : CComplex, vz'.contains w → evalZPolyC P w = (0, 0) → w = z0) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr vz' ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆
            (if 3 ≤ P.length then AcbAt st' zPtr vz else AcbSlot zPtr) ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')


set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem qqbar_refine_enclosure_pres_z_wp (Γ : Env)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec) (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hPtNewt : Γ.Has "qqbar_point_newton_to_box" qqbarPointNewtonToBoxSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    (hMidPt : Γ.Has "qqbar_set_mid_point" qqbarSetMidPointSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec) (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hAcbInt : Γ.Has "qqbar_acb_intersect" qqbarAcbIntersectFinSpec)
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    (hAcbCon : Γ.Has "qqbar_acb_contains" qqbarAcbContainsSpec) :
    ∀ xs m Q X, qqbarRefineEnclosurePresZSpec xs m Q X →
      Func.wp Γ qqbar_refine_enclosure.body xs m Q X := by
  rintro ⟨ctx, zPtr, pPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, z0, R, hwf, hPne, hroot, hcon, huniq, hm, hQ⟩
  dsimp only [Func.wp, qqbar_refine_enclosure, qqbar_refine_enclosure_body]
  obtain ⟨cPtr, hs, _, hPnorm, _, _, _, _, _, hldLen, _, _⟩ := fmpzPolyAtCap_reads (m := m) (by
    have h1 := withDom_elim (by framecalc using hm : (WithDom _ dP ⋆ _) m)
    framecalc using h1)
  have hRet0 : Q (0#64, ()) m :=
    (hQ 0#64 st (.indet, .indet) m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (by
      by_cases h3 : 3 ≤ P.length
      · simp only [h3, ↓reduceIte]; framecalc using hm
      · simp only [h3, ↓reduceIte]
        have hm' := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt st zPtr vz ⋆ _) m)
        framecalc using hm')
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hdeg0 hdeg1
  · exact hRet0
  · refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz, _, hwf, by framecalc using hm, ?_⟩; dsimp only
    fbranch hzInf hzFin
    · exact hRet0
    · have hvzFin : vz.isFinite = true := by
        cases h : vz.isFinite with | true => rfl | false => simp [h] at hzFin
      fjoin_vars (inv := fun prec' mP => m = mP)
      · rintro rfl
        obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx
          (by framecalc using hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
        let JoinInv := RefineGenInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R
        have hJoinBody := fun okJ mJ (hI : JoinInv okJ mJ) =>
          refine_join_body hcap58 hscrPos hscrFit hQ hI
        obtain ⟨h16Al, h480Al, h48Al⟩ := refine_al_consts
        wp_unfold; refine ⟨pool, arbCtxPtrs_load_pool (by framecalc using hm), scrPtr,
          arbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 scrCap,
          arbCtxPtrs_load_cap (by framecalc using hm), BitVec.ofNat 64 P.length, hldLen, ?_⟩
        fbranch hlin hgen
        · obtain ⟨c0, c1, rfl, hc1Nz, hz0Eq⟩ := refine_lin_prep (by omega) hlin hPnorm hroot
          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scrPtr, scrCap, BiPool.At pool st ⋆ AcbAt st zPtr vz ⋆
            WithDom (FmpzPolyAtCap st pPtr [c0, c1] allocP) dP ⋆ R, hcap58, hscrPos, hscrFit,
            by unfold AcbCtxPtrs at hctxA; framecalc using hctxA, fun rPtr m1 hrRes => ?_⟩
          dsimp only; fjoin_vars (inv := JoinInv)
          · intro hI; wp_unfold; exact hJoinBody _ _ hI
          · fbranch hrNz hrZ
            · rcases hrRes with ⟨h0, _⟩ | ⟨hrEq, _, h16Le, hm1⟩
              · exact absurd h0 hrNz
              · rw [h16Al] at h16Le hm1
                have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
                have hrSlot := sep_mono (P' := BigRat.Slot scrPtr)
                  (fun _ h => q_region16_to_bigRatSlot h)
                  (by framecalc using hm1 : (region scrPtr 16 ⋆ _) m1)
                obtain ⟨c1Ptr, ch0, hldC1, hldE1, hdenC0⟩ :=
                  refine_lin_read0 (by framecalc using hrSlot : (WithDom _ dP ⋆ _) m1)
                wp_unfold; refine ⟨c1Ptr, hldC1, ch0, hldE1, ?_⟩
                have hm1ctx := acbCtxPtrs_to_arbCtx (m := m1) hsub1.1 hsub1.2.1 hsub1.2.2
                  (by unfold AcbCtxPtrs; framecalc using hrSlot :
                    (AcbCtxPtrs ctx pool st (scrPtr + 16#64) (scrCap - 16) ⋆ _) m1)
                refine refine_lin_bineg_wp hBiNeg hsub1 hwf h16Le (c1 := c1) hdenC0
                  (by framecalc using hm1ctx)
                  (fun numH st1 m2 hwf1 hExt1 hDenNeg hm2 => ?_) (fun m2 hOom => by
                    dsimp only; refine wp_join_group (fun xs mS => JoinInv xs.1 mS)
                      (fun _ xs mS hI => by wp_unfold; exact hJ xs.1 mS hI) (fun Js hJs => ?_)
                    fbranch hnumNz hnumZ
                    · exact absurd rfl hnumNz
                    · exact hJs (0#64, ()) m2 hOom)
                dsimp only; refine wp_join_group (fun xs mS => JoinInv xs.1 mS)
                  (fun _ xs mS hI => by wp_unfold; exact hJ xs.1 mS hI) (fun Js hJs => ?_)
                fbranch hnumNz hnumZ; rotate_left 1
                · exact hJs (0#64, ()) m2 (refine_lin_fail_slot hsub1 hwf1 hExt1
                    (PoolState.Extends.refl st1) h16Le (m3 := m2) (by framecalc using hm2))
                obtain ⟨c2Ptr, ch1, hldC2, hldE2, hdenC1⟩ :=
                  refine_lin_read1 (by framecalc using hm2 : (WithDom _ dP ⋆ _) m2)
                wp_unfold; refine ⟨c2Ptr, hldC2, ch1, hldE2, ?_⟩
                refine refine_lin_brnorm_wp hBrNorm hsub1 hwf1 hExt1 h16Le hrEq (c0 :=
                  c0) hDenNeg hdenC1
                  (by framecalc using hm2)
                  (fun st2 m3 hRat hwf2 hExt2 hm3 => ?_) (fun m3 hFail => by
                    dsimp only; fbranch hnrOk hnrBad; · exact absurd hnrOk (by decide)
                    exact hJs (0#64, ()) m3 hFail)
                dsimp only; fbranch hnrOk hnrBad; rotate_left 1; · exact absurd hnrBad (by decide)
                have hm3r :=
                  refine_lin_brnorm_ok_pack hc1Nz hRat (m3 := m3) (by framecalc using hm3)
                wp_unfold; refine refine_lin_setfmpq_wp hAcbSetFmpq hsub1 hwf2 hExt1 hExt2
                  h16Le hrEq hc1Nz hz0Eq (by framecalc using hm3r) (fun ok m4 hInv => by
                    dsimp only; wp_unfold; exact hJs (ok, ()) m4 hInv)
            · rcases hrRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
              · exact hJ 0#64 m1 (refine_fail_alloc0 hcap58 hscrPos hscrFit hwf
                  (by framecalc using hm1))
              · exact absurd hrZ hne
        · have hFail := refine_fail_region (ctx := ctx) (pool := pool) (zPtr := zPtr)
            (pPtr := pPtr) (P := P) (allocP := allocP) (dP := dP) (vz := vz) (z0 := z0) (R := R)
            hcap58 hscrPos hscrFit hwf
          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scrPtr, scrCap, BiPool.At pool st ⋆ AcbAt st zPtr vz ⋆
            WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R, hcap58, hscrPos, hscrFit,
            by unfold AcbCtxPtrs at hctxA; framecalc using hctxA, fun w m1 hwRes => ?_⟩
          dsimp only; wp_unfold
          rcases hwRes with ⟨rfl, hm1⟩ | ⟨hwEq, hwNe, h480Le, hm1⟩
          · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
              by framecalc using hm1, fun mw m2 hmwRes => ?_⟩
            dsimp only; fjoin_vars (inv := JoinInv)
            · intro hI; wp_unfold; exact hJoinBody _ _ hI
            · fbranch h0 hnz; · exact absurd rfl h0
              rcases hmwRes with ⟨_, hm2⟩ | ⟨_, _, h48Le, hm2⟩
              · exact hJ 0#64 m2 (refine_fail_alloc0 hcap58 hscrPos hscrFit hwf
                  (by framecalc using hm2))
              · rw [h48Al] at h48Le hm2
                exact hJ 0#64 m2 (hFail 48 m2 h48Le (by unfold AcbCtxPtrs; framecalc using hm2))
          · rw [h480Al] at h480Le hm1
            have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h480Le
            refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr + 480#64, scrCap - 480, _, hsub1.1, hsub1.2.1, hsub1.2.2,
              by framecalc using hm1, fun mw m2 hmwRes => ?_⟩
            dsimp only; fjoin_vars (inv := JoinInv)
            · intro hI; wp_unfold; exact hJoinBody _ _ hI
            · fbranch hwNz hwZ; rotate_left 1; · exact absurd hwZ hwNe
              fbranch hmwNz hmwZ; rotate_left 1
              · rcases hmwRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
                · exact hJ 0#64 m2 (hFail 480 m2 h480Le (by unfold AcbCtxPtrs; framecalc using hm2))
                · exact absurd hmwZ hne
              rcases hmwRes with ⟨h0, _⟩ | ⟨hmwEq, _, h48Le, hm2⟩
              · exact absurd h0 hmwNz
              rw [h48Al] at h48Le hm2; have h528Le : 528 ≤ scrCap := by omega
              have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h528Le
              rw [show scrPtr + 480#64 + 48#64 = scrPtr + 528#64 by rw [BitVec.add_assoc]; rfl,
                  show scrCap - 480 - 48 = scrCap - 528 by omega] at hm2
              obtain ⟨hw1p, hw2p, hw3p, hw4p, hw5p, hm1p, hm2p, hw00, hw40, hw50, hm20, hm2w0⟩ :=
                refine_ptrs_all hwEq hmwEq h528Le (m2 := m2) (by framecalc using hm2)
              refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
              refine ⟨st, vz, _, hwf, by rw [hwEq]; framecalc using hm2w0, fun m3 hm3 => ?_⟩
              rw [hwEq] at hm3
              refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
              refine ⟨st, vz, _, hwf, by rw [hwEq]; framecalc using hm3, ?_⟩; dsimp only
              let isReal : BitVec 64 := if vz.isReal then 1#64 else 0#64
              have hR0 : isReal ≠ 0#64 → z0.2 = 0 := refine_real_zero_cond hcon
              refine refine_init_bits_wp hMaxBits hwf
                (by have h := hm3; unfold AcbCtxPtrs at h; framecalc using h)
                (fun _ hldLen3 => ?_)
              dsimp only; wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen3, ?_⟩
              fjoin_vars (inv := fun curP0 m0 => m3 = m0)
              · rintro rfl
                let BrkInv := RefineBrkInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R
                let LoopInv := RefineLoopInv ctx pool zPtr pPtr scrPtr scrCap st P allocP dP vz z0 R
                have hm3ctx := acbCtxPtrs_to_arbCtx (m := m3) hsub2.1 hsub2.2.1 hsub2.2.2
                  (by framecalc using hm3 :
                    (AcbCtxPtrs ctx pool st (scrPtr + 528#64) (scrCap - 528) ⋆ _) m3)
                refine wp_join_group (fun xs mB => BrkInv xs.1 mB)
                  (fun _ xs mB ⟨stB, vwB, h01B, hwfB, hExtB, hB1, hB0⟩ => by
                    wp_unfold; refine wp_join_group (fun _ mF => JoinInv xs.1 mF)
                      (fun _ _ mF hI => by wp_unfold; exact hJ xs.1 mF hI) (fun Js hJs => ?_)
                    rcases h01B with h0B | h1B
                    · rw [h0B]; fbranch hnz hz; · exact absurd rfl hnz
                      exact hJs () mB (by
                        rw [h0B]; exact refine_brk0_to_join hwfB hExtB h528Le (mB := mB) (hB0 h0B))
                    · rw [h1B]; fbranch hnz hz; rotate_left 1; · exact absurd hz (by decide)
                      obtain ⟨hcB, huB, hmB⟩ := hB1 h1B; wp_unfold
                      refine refine_brk_set_wp hAcbSet hwfB hExtB h528Le hwEq hcB huB
                        (by framecalc using hmB)
                        (fun mF hJ1 => by wp_unfold; rw [h1B] at hJs; exact hJs () mF hJ1))
                  (fun Jbrk hJbrk => ?_)
                fwhile_vars (μ := fun _ it => 40 - it.toNat) (inv := fun curP it mL =>
                    LoopInv it 1#64 mL)
                · rintro ⟨stL, vw, hwfL, hExtL, _, hitLe, hvwFin, hvwCon, hvwUniq, hmL⟩
                  have h40 : (40 : BitVec 64).toNat = 40 := rfl
                  fbranch hitLt hitGe; rotate_left 1
                  · exact hJbrk (1#64, curP, it, ()) mL ⟨stL, vw, Or.inr rfl, hwfL, hExtL,
                      fun _ => ⟨hvwCon, hvwUniq, hmL⟩, fun h => by cases h⟩
                  rw [h40] at hitLt
                  fbranch hok1 hok0; rotate_left 1; · exact absurd hok0 (by decide)
                  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]; wp_unfold
                  refine refine_deriv_step_wp hDeriv hwfL hExtL hw3p hwEq hmL
                    (fun st1 vw3 m4 hwf1 hExt1 hD3 hm4a => ?_) (fun m4 hFailD => by
                      dsimp only; fbranch hd0 hd1; · exact hJbrk (0#64, curP, it, ()) m4 hFailD
                      exact absurd rfl hd1)
                  dsimp only; fbranch hd0 hd1; · exact absurd hd0 (by decide)
                  have hExtL1 := PoolState.Extends.trans hExtL hExt1
                  wp_unfold; refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
                  refine ⟨st1, vw3, _, hwf1,
                    (by have h := hm4a; unfold AcbCtxPtrs at h; rw [hw3p]; framecalc using h),
                    fun rcZ _ hNoZ => ?_⟩
                  have hm4z := acbCtxPtrs_to_arbCtx (m := m4) hsub2.1 hsub2.2.1 hsub2.2.2
                    (by framecalc using hm4a :
                      (AcbCtxPtrs ctx pool st1 (scrPtr + 528#64) (scrCap - 528) ⋆ _) m4)
                  dsimp only; fbranch hzIn hzOut
                  · have hm4d := q_acbAt_to_slot_sep
                      (by framecalc using hm4z : (AcbAt st1 (scrPtr + 240#64) vw3 ⋆ _) m4)
                    refine wp_join_group (fun xs mC => LoopInv it 1#64 mC)
                      (fun _ xs mC hI => by
                        wp_unfold; obtain ⟨hle, hI'⟩ := refine_curp_back_pack hitLt hI
                        exact hBack xs.1 (it + 1#64) mC hle hI')
                      (fun Jcont hJcont => ?_)
                    wp_unfold; refine refine_pt_newt_step_wp hPtNewt hwf1 hw5p hwEq
                      hvwFin hvwUniq (by framecalc using hm4d)
                      (fun st2 vw5 m5 hwf2 hExt2 hf5 hc5 hu5 hm5 => ?_)
                      (fun st2 m5 hwf2 hExt2 hm5 => by
                        dsimp only; fbranch hn1 hn0; · exact absurd hn1 (by decide)
                        have hExtL2 := PoolState.Extends.trans hExtL1 hExt2
                        wp_unfold; fbranch hltP hgeP
                        · exact hJcont (curP * 2#64, ()) m5 ⟨st2, vw, hwf2, hExtL2, rfl, hitLe,
                            hvwFin, hvwCon, hvwUniq, by framecalc using hm5⟩
                        · exact hJbrk (1#64, curP, it, ()) m5 ⟨st2, vw, Or.inr rfl, hwf2, hExtL2,
                            fun _ => ⟨hvwCon, hvwUniq, by framecalc using hm5⟩,
                            fun h => by cases h⟩)
                    dsimp only; fbranch hn1 hn0; rotate_left 1; · exact absurd hn0 (by decide)
                    have hExtL2 := PoolState.Extends.trans hExtL1 hExt2
                    wp_unfold; refine refine_fallback_iso_set_wp hAcbSet hwf2 hw5p hwEq
                      (m5 := m5) (by framecalc using hm5) (fun m6 hr448 => ?_)
                    refine wp_join_group (fun _ mR => LoopInv it 1#64 mR)
                      (fun _ _ mR hIR => by wp_unfold; exact hJcont (curP, ()) mR hIR)
                      (fun Jre hJre => ?_)
                    fbranch hreNz hreZ
                    · wp_unfold; refine refine_arb_zero_im_wp hArbZero hwf2
                        (basePtr := scrPtr) (by rw [hw00]; rfl)
                        (by framecalc using hr448) (fun m7 hw0p => by
                          wp_unfold; exact hJre () m7
                            (refine_fallback_re0 hwf2 hExtL2 hitLe (hR0 hreNz) hf5 hc5 hu5
                              (by framecalc using hw0p)))
                    · exact hJre () m6 ⟨st2, vw5, hwf2, hExtL2, rfl, hitLe, hf5, hc5, hu5,
                        by framecalc using hr448⟩
                  · have hw3Nz : ¬ vw3.contains (0, 0) := hNoZ hzOut
                    obtain ⟨m0r, r0r, m0i, r0i, hrel0r, hrel0i, hm4u⟩ :=
                      refine_stop_unpack (m4 := m4) (by framecalc using hm4z)
                    obtain ⟨hm1p', hm2p', hm20'⟩ := refine_stop_offs hmwEq
                    wp_unfold; rw [hw00, hmwEq]
                    refine refine_arf_get_mag_wp hArfGetMag hwf1
                      (by framecalc using hm4u) (fun vm0 m5 hm5 => ?_)
                    wp_unfold; rw [hm1p']
                    refine refine_arf_get_mag_wp hArfGetMag hwf1
                      (by framecalc using hm5) (fun vm1 m6 hm6 => ?_)
                    wp_unfold; rw [hm1p']
                    refine refine_mag_max_alias_wp hMagMax
                      (by framecalc using hm6) (fun vm0' m7 hm7 => ?_)
                    wp_unfold; rw [hm2p', hw00, show scrPtr + (64 : BitVec 64) =
                      scrPtr + 40#64 + 24#64 by simp only [BitVec.add_assoc]; rfl]
                    refine refine_mag_max_wp hMagMax
                      (by framecalc using hm7) (fun vm2 m8 hm8 => ?_)
                    obtain ⟨bm, be, r2m, r2e, hlb0, hlb1, hlr20, hlr21, hm8c⟩ :=
                      refine_stop_repack hsub2 hrel0r hrel0i (m8 := m8) (by framecalc using hm8)
                    fjoin_vars (inv := fun baseE mB => m8 = mB)
                    · rintro rfl; wp_unfold
                      have hStop := hJbrk (1#64, curP, it, ()) m8
                        (refine_stop_brk hwf1 hExtL1 hvwCon hvwUniq hm8c)
                      refine ⟨r2m, by rw [hm20']; exact hlr20, ?_⟩; fbranch hst1 hst2; · exact hStop
                      refine ⟨r2e, by rw [hm20']; exact hlr21, ?_⟩; fbranch hst3 hst4; · exact hStop
                      refine refine_midpt_step_wp hMidPt hwf1 hw1p hwEq isReal
                        (by framecalc using hm8c) (fun vw1 m9 hMid hm9 => ?_)
                      wp_unfold
                      refine refine_eval_step_wp hEval hwf1 hExtL1 hw2p hw1p hm9
                        (fun st2 vw2 m10 hwf2 hExt2 hev2 hm10 => ?_) (fun m10 hFailE => by
                          dsimp only; fbranch he20 he21
                          · exact hJbrk (0#64, curP, it, ()) m10 hFailE
                          · exact absurd rfl he21)
                      dsimp only; fbranch he20 he21; · exact absurd he20 (by decide)
                      have hExtL2 := PoolState.Extends.trans hExtL1 hExt2
                      wp_unfold; refine refine_in_div_wp hAcbDiv hsub2 hwf2 hExt2 hw5p hw2p hw3p
                        (m10 := m10) (by framecalc using hm10)
                        (fun st3 vw5a m11 hwf3 hExt3 hDiv hm11 => ?_)
                        (fun stF m11 hwfF hExtF hmF => by
                          dsimp only; fbranch hd30 hd31
                          · exact hJbrk (0#64, curP, it, ()) m11
                              (refine_brk_fail_w124 hwfF (PoolState.Extends.trans hExtL2 hExtF) hmF)
                          · exact absurd rfl hd31)
                      dsimp only; fbranch hd30 hd31; · exact absurd hd30 (by decide)
                      have hExtL3 := PoolState.Extends.trans hExtL2 hExt3
                      wp_unfold; refine refine_in_sub_wp hAcbSub hsub2 hwf3 hExt2 hExt3
                        hw4p hw1p hw5p (m11 := m11) hm11
                        (fun st4 vw4 m12 hwf4 hExt4 hSub hm12 => ?_)
                        (fun stF m12 hwfF hExtF hmF => by
                          dsimp only; fbranch hs40 hs41
                          · exact hJbrk (0#64, curP, it, ()) m12
                              (refine_brk_fail_w124 hwfF (PoolState.Extends.trans hExtL3 hExtF) hmF)
                          · exact absurd rfl hs41)
                      dsimp only; fbranch hs40 hs41; · exact absurd hs40 (by decide)
                      have hExtL4 := PoolState.Extends.trans hExtL3 hExt4
                      let vw4f : AcbVal :=
                        if isReal ≠ 0#64 then (vw4.1, .ball (RatBall.point 0)) else vw4
                      let W4Mem := RefineW4Mem ctx pool zPtr pPtr scrPtr scrCap
                      refine wp_join_group (fun _ m13 => W4Mem st4 P allocP dP vz vw vw4f R m13)
                        (fun _ _ m13 hm13 => by
                          unfold W4Mem RefineW4Mem at hm13; wp_unfold
                          refine refine_in_int_wp hAcbInt hwf4 hw5p hw4p hwEq (m13 := m13) hm13
                            (fun st5 vw5 m14 hwf5 hExt5 hInt hFin5 hm14 => ?_)
                            (fun stF m14 hwfF hExtF hmF => by
                              dsimp only; fbranch hi0 hi1
                              · exact hJbrk (0#64, curP, it, ()) m14
                                  (refine_brk_fail hwfF (PoolState.Extends.trans hExtL4 hExtF) hmF)
                              · exact absurd rfl hi1)
                          dsimp only; fbranch hi0 hi1; · exact absurd hi0 (by decide)
                          have hExtL5 := PoolState.Extends.trans hExtL4 hExt5
                          let vw5f : AcbVal :=
                            if isReal ≠ 0#64 then (vw5.1, .ball (RatBall.point 0)) else vw5
                          obtain ⟨h5fFin, h5fCon⟩ := refine_newton_step_contains hvwFin hvwCon hroot
                            hR0 hMid hev2 hD3 hw3Nz hDiv hSub hInt hFin5
                          let W5Mem := RefineW5Mem ctx pool zPtr pPtr scrPtr scrCap
                          let W5Ok := RefineW5OkInv ctx pool zPtr pPtr scrPtr scrCap st5 P allocP dP
                            vz vw vw5f z0 R
                          refine wp_join_group (fun _ m15 => W5Mem st5 P allocP dP vz vw vw5f R m15)
                            (fun _ _ m15 hm15 => by
                              fjoin_vars (inv := fun shrunk mSh => m15 = mSh)
                              · rintro rfl
                                fjoin_vars (inv := W5Ok)
                                · rintro ⟨stW, hwfW, hExtW, hOkUniq, hmW⟩
                                  have hExtLW := PoolState.Extends.trans hExtL5 hExtW
                                  fjoin_vars (inv := fun curP1 mU => LoopInv it 1#64 mU)
                                  · intro hInvU
                                    fjoin_vars (inv := fun curP2 mU2 => mU = mU2)
                                    · rintro rfl; wp_unfold
                                      obtain ⟨hle, hI'⟩ := refine_curp_back_pack hitLt hInvU
                                      exact hBack curP2 (it + 1#64) mU hle hI'
                                    · wp_unfold; fbranch hcp1 hcp2
                                      · refine wp_join_group (fun _ mF => mU = mF)
                                          (fun _ xs mF hEq => by
                                            subst hEq; wp_unfold; exact hJ xs.1 mU rfl)
                                          (fun Js hJs => ?_)
                                        fbranch hcp3 hcp4 <;> exact hJs _ mU rfl
                                      · exact hJ _ mU rfl
                                  · fbranch hw5ok1 hw5ok0
                                    · wp_unfold
                                      refine refine_w5_set_loop_wp hAcbSet hwfW hExtLW hitLe
                                        hw5p hwEq h5fFin h5fCon (hOkUniq hw5ok1) hmW
                                        (fun m16 hI => by wp_unfold; exact hJ curP m16 hI)
                                    · have hw5d := refine_w5_drop_w3 hmW
                                      refine wp_join_group (fun xs mR => LoopInv it 1#64 mR)
                                        (fun _ xs mR hIR => by wp_unfold; exact hJ xs.1 mR hIR)
                                        (fun JsP hJsP => ?_)
                                      wp_unfold; refine refine_pt_newt_step_wp hPtNewt hwfW
                                        hw5p hwEq hvwFin hvwUniq hw5d
                                        (fun stN vwN m16 hwfN hExtN hfN hcN huN hm16 => ?_)
                                        (fun stN m16 hwfN hExtN hm16 => by
                                          dsimp only; fbranch hn1 hn0
                                          · exact absurd hn1 (by decide)
                                          have hExtLN := PoolState.Extends.trans hExtLW hExtN
                                          refine wp_join_group (fun _ mF => m16 = mF)
                                            (fun _ xs mF hEq => by
                                              subst hEq; wp_unfold
                                              exact hJsP (xs.1, ()) m16 ⟨stN, vw, hwfN, hExtLN, rfl,
                                                hitLe, hvwFin, hvwCon, hvwUniq,
                                                by framecalc using hm16⟩)
                                            (fun JsC hJsC => ?_)
                                          fbranch hltP hgeP <;> exact hJsC _ m16 rfl)
                                      dsimp only; fbranch hn1 hn0; rotate_left 1
                                      · exact absurd hn0 (by decide)
                                      have hExtLN := PoolState.Extends.trans hExtLW hExtN
                                      wp_unfold
                                      refine refine_fallback_iso_set_wp hAcbSet hwfN hw5p hwEq
                                        (m5 := m16) (by framecalc using hm16) (fun m17 hr448 => ?_)
                                      refine wp_join_group (fun _ mR => LoopInv it 1#64 mR)
                                        (fun _ _ mR hIR => by
                                          wp_unfold; exact hJsP (curP, ()) mR hIR)
                                        (fun Jre hJre => ?_)
                                      fbranch hreNz hreZ
                                      · wp_unfold; refine refine_arb_zero_im_wp hArbZero hwfN
                                          (basePtr := scrPtr) (by rw [hw00]; rfl)
                                          (by framecalc using hr448) (fun m18 hw0p => by
                                            wp_unfold; exact hJre () m18
                                              (refine_fallback_re0 hwfN hExtLN hitLe
                                                (hR0 hreNz) hfN hcN huN
                                                (by framecalc using hw0p)))
                                      · exact hJre () m17 ⟨stN, vwN, hwfN, hExtLN, rfl, hitLe,
                                          hfN, hcN, huN, by framecalc using hr448⟩
                                · fbranch hshNz hshZ; rotate_left 1
                                  · exact hJ 0#64 m15 ⟨st5, hwf5, PoolState.Extends.refl st5,
                                      fun h => absurd rfl h, hm15⟩
                                  refine wp_join_group (fun xs mW => W5Ok xs.1 mW)
                                    (fun _ xs mW hI => by wp_unfold; exact hJ xs.1 mW hI)
                                    (fun JsW hJsW => ?_)
                                  wp_unfold; refine refine_w5ok_con_wp hAcbCon hwf5 hw5p hwEq
                                    hvwUniq hm15
                                    (fun mC hW => by
                                      dsimp only; fbranch hc1 hc0
                                      · exact hJsW (1#64, ()) mC hW
                                      · exact absurd hc0 (by decide))
                                    (fun stC mC hwfC hExtC hmCp => ?_)
                                  dsimp only; fbranch hc1 hc0; · exact absurd rfl hc1
                                  wp_unfold; refine refine_w5ok_deriv_wp hDeriv hwfC hExtC hw3p hw5p
                                    hmCp (fun stD vw3' mD hwfD hExt5D hD3' hmDa => ?_)
                                    (fun mD hW => by
                                      dsimp only; fbranch hd21 hd20
                                      · exact absurd hd21 (by decide)
                                      · exact hJsW (0#64, ()) mD hW)
                                  dsimp only; fbranch hd21 hd20; rotate_left 1
                                  · exact absurd hd20 (by decide)
                                  wp_unfold; refine refine_w5ok_con0_wp hAcbCon0 hwfD hExt5D hw3p
                                    hD3' h5fCon hroot (by framecalc using hmDa) (fun rcZ2 hW => by
                                      dsimp only; fbranch hnz2 hz2
                                      · rw [show (if rcZ2 = 0#64 then (1#64 : BitVec 64)
                                          else 0#64) = 1#64 by simp [hnz2]] at hW
                                        exact hJsW (1#64, ()) mD hW
                                      · rw [show (if rcZ2 = 0#64 then (1#64 : BitVec 64)
                                          else 0#64) = 0#64 by
                                            simp [show rcZ2 ≠ 0#64 from hz2]] at hW
                                        exact hJsW (0#64, ()) mD hW)
                              · obtain ⟨hs5o, hs0o⟩ := refine_shrunk_offs1 hwEq; wp_unfold
                                refine refine_shrunk_cmp0_wp hMagCmp (by rw [hw50]; rfl)
                                  (by rw [hw00]; rfl)
                                  hm15 (fun _ => by
                                    dsimp only; fbranch hsh1 hsh2; · exact hJ 1#64 m15 rfl
                                    wp_unfold; refine refine_shrunk_cmp1_wp hMagCmp hs5o hs0o
                                      hm15 (fun _ => by
                                        dsimp only; fbranch hsh3 hsh4 <;> exact hJ _ m15 rfl)))
                            (fun J5i hJ5i => ?_)
                          fbranch hreNz hreZ
                          · wp_unfold; refine refine_arb_zero_im_wp hArbZero hwf5
                              (basePtr := scrPtr + 400#64) (by rw [hw50]; rfl)
                              (by framecalc using hm14) (fun m15 hw5P => by
                                wp_unfold; exact hJ5i () m15
                                  (refine_w5f_pack_nz hreNz (by framecalc using hw5P)))
                          · exact hJ5i () m14 (refine_w5f_pack_z hreZ (by framecalc using hm14)))
                        (fun J4i hJ4i => ?_)
                      fbranch hreNz hreZ
                      · wp_unfold; refine refine_arb_zero_im_wp hArbZero hwf4
                          (basePtr := scrPtr + 320#64) (by rw [hw40]; rfl)
                          (by framecalc using hm12) (fun m13 hw4P => by
                            wp_unfold; exact hJ4i () m13
                              (refine_w4f_pack_nz hreNz (by framecalc using hw4P)))
                      · exact hJ4i () m12 (refine_w4f_pack_z hreZ (by framecalc using hm12))
                    refine wp_join_group (fun _ mF => m8 = mF)
                      (fun _ _ mF hEq => by subst hEq; wp_unfold; exact hJ _ m8 rfl)
                      (fun Jb0 hJb0 => ?_)
                    wp_unfold; refine ⟨bm, hlb0, ?_⟩
                    fbranch hbm1 hbm2; rotate_left 1; · exact hJb0 () m8 rfl
                    refine ⟨be, hlb1, ?_⟩
                    fbranch hbe1 hbe2; · refine ⟨be, hlb1, hJ be m8 rfl⟩
                    exact hJb0 () m8 rfl
                · wp_unfold; exact hJ curP0 0#64 m3 ⟨st, vz, hwf, PoolState.Extends.refl st, rfl,
                    Nat.zero_le _, hvzFin, hcon, huniq, by framecalc using hm3ctx⟩
              · wp_unfold; fbranch hlt64 hge64 <;> exact hJ _ m3 rfl
      · fbranch hlt32 hge32 <;> exact hJ _ m rfl

theorem qqbar_refine_enclosure_fin_wp (Γ : Env)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hPtNewt : Γ.Has "qqbar_point_newton_to_box" qqbarPointNewtonToBoxSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagMax : Γ.Has "mag_max" magMaxSpec)
    (hMidPt : Γ.Has "qqbar_set_mid_point" qqbarSetMidPointSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hAcbInt : Γ.Has "qqbar_acb_intersect" qqbarAcbIntersectFinSpec)
    (hMagCmp : Γ.Has "mag_cmp" magCmpSpec)
    (hAcbCon : Γ.Has "qqbar_acb_contains" qqbarAcbContainsSpec) :
    ∀ xs m Q X, qqbarRefineEnclosureFullSpec xs m Q X →
      Func.wp Γ qqbar_refine_enclosure.body xs m Q X := by
  rintro ⟨ctx, zPtr, pPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, z0, R, hwf, hPne, hroot, hcon, huniq, hm, hQ⟩
  refine qqbar_refine_enclosure_pres_z_wp Γ hAcbFin hScrAlloc hBiNeg hBrNorm hAcbSetFmpq hAcbSet
    hAcbReal hMaxBits hClamp hDeriv hAcbCon0 hPtNewt hArbZero hArfGetMag hMagMax hMidPt hEval
    hAcbDiv hAcbSub hAcbInt hMagCmp hAcbCon (ctx, zPtr, pPtr, prec, ()) m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, z0, R, hwf, hPne, hroot, hcon, huniq, hm,
      fun rc st' vz' m' h01 hwf' hExt' =>
        ⟨(hQ rc st' vz' m' h01 hwf' hExt').1, fun h0 hm' =>
          (hQ rc st' vz' m' h01 hwf' hExt').2 h0 (by
            by_cases h3 : 3 ≤ P.length
            · simp only [h3, ↓reduceIte] at hm'
              have hz := q_acbAt_to_slot_sep (by framecalc using hm' : (AcbAt st' zPtr vz ⋆ _) m')
              framecalc using hz
            · simp only [h3, ↓reduceIte] at hm'; exact hm')⟩⟩

end

end LeanQbe.T.Examples.Flint.Proofs
