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
import LeanQbe.T.Examples.Flint.Proofs.QqbarEvalBody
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

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 2 Eval & Krawczyk (`15`–`19`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `15`–`19` of `Flint/Src/Qqbar.lean`:
* Horner evaluation: `qqbar_eval_poly_core`, `qqbar_eval_poly_acb`, `qqbar_eval_poly_deriv_acb`
* Precision hint: `qqbar_poly_max_bits`
* Banach-certified Krawczyk existence+uniqueness: `qqbar_krawczyk_cert`.
(Functions `20`–`21`, `qqbar_point_newton_to_box` and `qqbar_refine_enclosure`, live in
`Proofs/QqbarRefine.lean`.)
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

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem le_add_of_le_sub {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c - a) : a + b ≤ c := by
  have := Nat.add_le_add_left h2 a; rwa [Nat.add_sub_cancel' h1] at this

private theorem q_krawczyk_ptrs {w mw p : BitVec 64} (hw : w = p) (hmw : mw = p + 800#64) :
    w + 1#64 * 80 = p + 80#64 ∧ w + 2#64 * 80 = p + 160#64 ∧ w + 3#64 * 80 = p + 240#64 ∧
    w + 4#64 * 80 = p + 320#64 ∧ w + 5#64 * 80 = p + 400#64 ∧ w + 6#64 * 80 = p + 480#64 ∧
    w + 7#64 * 80 = p + 560#64 ∧ w + 8#64 * 80 = p + 640#64 ∧ w + 9#64 * 80 = p + 720#64 ∧
    mw + 1#64 * 16 = p + 816#64 ∧ mw + 2#64 * 16 = p + 832#64 := by
  subst hw; subst hmw
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl⟩

public section


theorem qqbar_eval_poly_core_wp (Γ : Env)
    (hAcbZero : Γ.Has "acb_zero" acbZeroFullSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hBiFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hArbSetFmpz : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hArbAdd : Γ.Has "arb_add" arbAddFullSpec) :
    ∀ xs m Q X, qqbarEvalPolyCoreSpec xs m Q X → Func.wp Γ qqbar_eval_poly_core.body xs m Q X := by
  rintro ⟨ctx, resPtr, pPtr, zPtr, prec, isDeriv, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, hisD, hm, hQ⟩
  let isD : Bool := isDeriv != 0#64
  have hReadsP := fmpzPolyAtCap_reads (m := m)
    (withDom_elim (fperm% hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m))
  obtain ⟨cPtr, hs, _, hPnorm, hhsLen, hlenLe, hltAlloc, hdenP, hldC, hldLen, _, hldElem⟩ := hReadsP
  have hP58 : P.length < 2 ^ 58 := Nat.lt_of_le_of_lt hlenLe hltAlloc
  have hP64 : P.length < 2 ^ 64 := Nat.lt_trans hP58 (by decide)
  dsimp only [Func.wp, qqbar_eval_poly_core, qqbar_eval_poly_core_body]
  fsteps_straight; refine wp_ld hldLen ?_
  fbranch hshort hlong
  · refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx pool st scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R,
      hwf, fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only; fsteps_straight
    refine (hQ 1#64 st (.ball (RatBall.point 0), .ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
      (PoolState.Extends.refl st)).1 rfl (fun w _ => ?_) (fperm% hm1)
    rw [evalZPolyC_eq_evalZPolyComplex]
    rcases hisD with rfl | rfl
    · have hlen0 : P.length = 0 := by
        rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt hP64] at hshort; exact Nat.eq_zero_of_le_zero hshort
      rw [List.eq_nil_of_length_eq_zero hlen0]; exact AcbVal.contains_point 0
    · have hlen1 : P.length ≤ 1 := by
        rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hP64] at hshort; exact hshort
      cases P with
      | nil => exact AcbVal.contains_point 0
      | cons _ cs =>
        cases cs with
        | nil => exact AcbVal.contains_point 0
        | cons _ _ => simp at hlen1
  · refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz, ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R, hwf, fperm% hm, ?_⟩
    dsimp only; fbranch hzInf hzFin
    · refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbCtxPtrs ctx pool st scrPtr scrCap ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R, hwf,
        by fperm hm, fun m1 hm1 => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
            (fun _ _ => ⟨trivial, trivial⟩) (fperm% hm1)⟩
    · obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ :=
        arbCtxPtrs_to_acbCtx (fperm% hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
      have hldScr := arbCtxPtrs_load_scr
        (fperm% hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
      have hldCap := arbCtxPtrs_load_cap
        (fperm% hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
      have hlenGt : (if isD then 1 else 0) < P.length := by
        have h := hlong; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP64] at h
        rcases hisD with rfl | rfl <;> simpa [isD] using h
      let JoinInv : BitVec 64 → Mem 64 → Prop :=
        EvalJoinInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isDeriv R
      have hJoinBody : ∀ (okJ : BitVec 64) (mJ : Mem 64), JoinInv okJ mJ →
          storeOk mJ i64 (ctx + 8#64) ∧
          storeOk (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
          Q (okJ, ()) (storeMem (storeMem mJ i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
            (BitVec.ofNat 64 scrCap)) :=
        fun _ _ hInv => eval_join_body hcap58 hscrPos hscrFit hQ hInv
      obtain ⟨h160Al, h40Al⟩ := eval_al_consts
      fsteps_straight; refine wp_ld hldScr ?_; fsteps_straight; refine wp_ld hldCap ?_
      fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨pool, scrPtr, scrCap,
        BiPool.At pool st ⋆ AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
        AcbAt st zPtr vz ⋆ R, hcap58, hscrPos, hscrFit,
        fperm% [AcbCtxPtrs] hctxA, fun w m1 hwRes => ?_⟩
      dsimp only
      rcases hwRes with ⟨rfl, hm1⟩ | ⟨hwEq, hwNe, h160Le, hm1⟩
      · fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
          by fperm hm1, fun ct m2 hctRes => ?_⟩
        dsimp only
        fjoin_vars (inv := JoinInv)
        · intro hInv; have hb := hJoinBody _ _ hInv; fsteps_straight
          refine ⟨hb.1, ?_⟩; fsteps_straight; exact ⟨hb.2.1, hb.2.2⟩
        · fbranch h0 hnz
          · exact absurd rfl h0
          · exact hJ 0#64 m2 (eval_oom0_pack ct hcap58 hscrPos hscrFit hwf h40Al hctRes
              (fun _ h => fperm% h))
      · rw [h160Al] at h160Le hm1
        have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h160Le
        fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, scrPtr + 160#64, scrCap - 160, _, hsub1.1, hsub1.2.1, hsub1.2.2,
          by fperm hm1, fun ct m2 hctRes => ?_⟩
        dsimp only
        fjoin_vars (inv := JoinInv)
        · intro hInv; have hb := hJoinBody _ _ hInv; fsteps_straight
          refine ⟨hb.1, ?_⟩; fsteps_straight; exact ⟨hb.2.1, hb.2.2⟩
        · fbranch hWNz hWZ; rotate_left 1
          · exact absurd hWZ hwNe
          fbranch hCtNz hCtZ; rotate_left 1
          · rcases hctRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
            · have ha := acbCtxPtrs_to_arbCtx (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2
                (fperm% [AcbCtxPtrs] hm2 :
                  (AcbCtxPtrs ctx pool st (scrPtr + 160#64) (scrCap - 160) ⋆ _) m2)
              exact hJ 0#64 m2 ⟨st, 160, (.indet, .indet), Or.inl rfl, hwf,
                PoolState.Extends.refl st, h160Le, fun h => absurd h (by decide),
                fun _ => fperm% ha⟩
            · exact absurd hCtZ hne
          rcases hctRes with ⟨hct0, _⟩ | ⟨hctEq, _, h40Le, hm2⟩
          · exact absurd hct0 hCtNz
          rw [h40Al] at h40Le hm2
          have h200Le : 200 ≤ scrCap := le_add_of_le_sub h160Le h40Le
          have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h200Le
          have hctEq' : ct = scrPtr + 160#64 := by rw [hctEq]
          rw [show scrPtr + 160#64 + 40#64 = scrPtr + 200#64 by rw [BitVec.add_assoc]; rfl,
            Nat.sub_sub scrCap 160 40] at hm2
          have hctS := hm2
          fsep_apply [region_to_acbSlotsAtQ 2 scrPtr, q_region40_to_arbSlot] at hctS
          simp only [acbSlotsAt] at hctS
          have hw1p : w + 1#64 * 80 = scrPtr + 80#64 := by rw [hwEq]; rfl
          have hldPool : loadVal m2 i64 ctx = some pool :=
            loadVal_cell64 (fperm% hctS : (cell64 ctx pool ⋆ _) m2)
          fsteps_straight; refine wp_ld hldPool ?_; fsteps_straight; dsimp only
          refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
          refine ⟨st, vz, _, hwf, by rw [hw1p]; fperm hctS, fun m3 hm3 => ?_⟩
          rw [hw1p] at hm3
          have hReads3 := fmpzPolyAtCap_reads (m := m3)
            (withDom_elim (fperm% hm3 : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m3))
          obtain ⟨cPtr3, hs3, _, _, hhs3L, _, _, hden3, hldC3, _, _, hldE3⟩ := hReads3
          have hPPos : 0 < P.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlenGt
          have hPm1 : P.length - 1 < P.length := Nat.sub_lt hPPos (by decide)
          have hPm1Hs : P.length - 1 < hs3.length := hhs3L.symm ▸ hPm1
          obtain ⟨hdegBv, hdeg8⟩ := eval_deg_consts hPPos hP58
          have hcTopLoad : loadVal m3 i64 (cPtr3 + (BitVec.ofNat 64 P.length - 1#64) * 8) =
              some (hs3[P.length - 1]'hPm1Hs) := by
            rw [hdeg8]; exact hldE3 _ hPm1Hs
          have hcTopDen :
            BigInt.Denotes st (hs3[P.length - 1]'hPm1Hs) (P.getD (P.length - 1) 0) := by
            rw [list_getD_lt hPm1]; exact BigIntListDenotes.getElem hden3 _ hPm1Hs hPm1
          fsteps_straight; refine wp_ld hldC3 ?_; fsteps_straight; dsimp only
          refine wp_ld hcTopLoad ?_
          let topVal : Int := if isD then P.getD (P.length - 1) 0 * ((P.length - 1 : Nat) : Int)
            else P.getD (P.length - 1) 0
          let TopInv : BitVec 64 → Mem 64 → Prop := fun ctop mC =>
            ∃ stC : PoolState, stC.Wf ∧ st.Extends stC ∧
              (ctop ≠ 0#64 → BigInt.Denotes stC ctop topVal) ∧
              (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆ AcbSlot scrPtr ⋆
               AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
               WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R) mC
          fjoin_vars (inv := fun ctop mC => TopInv ctop mC); rotate_left 1
          · fbranch hdNz hdZ; rotate_left 1
            · have hisD0 : isD = false := by
                rcases hisD with rfl | rfl; rfl; exact absurd hdZ (by decide)
              exact hJ (hs3[P.length - 1]'hPm1Hs) m3 ⟨st, hwf, PoolState.Extends.refl st,
                fun _ => by simp only [topVal, hisD0]; exact hcTopDen,
                fperm% [AcbCtxPtrs] hm3⟩
            have hisD1 : isD = true := by rcases hisD with rfl | rfl; exact absurd rfl hdNz; rfl
            refine wp_call_spec hBiFromI64 ?_; dsimp only [vals, Arg.val]
            refine ⟨st, _, hwf, fperm% hm3, fun dh stD mD hwfD hExtD hDh hmD => ?_⟩
            dsimp only
            fjoin_vars (inv := fun ctop mC => TopInv ctop mC)
            · intro hInv; fsteps_straight; exact hJ _ _ hInv
            · fbranch hdh0 hdhNz
              · obtain ⟨_, hmDc⟩ := eval_ctop_mono_pack (PoolState.Extends.refl st) hExtD (mP := mD)
                  (fperm% [AcbCtxPtrs] hmD)
                exact hJ 0#64 mD ⟨stD, hwfD, hExtD, fun h => absurd rfl h,
                  fperm% hmDc⟩
              rcases hDh with h0 | hDenDh
              · exact absurd h0 hdhNz
              refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
              refine ⟨stD, P.getD (P.length - 1) 0, (BitVec.ofNat 64 P.length - 1#64).toInt, _,
                hwfD,
                BigInt.Denotes.mono hExtD hcTopDen, hDenDh, fperm% hmD,
                fun prod stP mP hwfP hExtP hProd hmP => ?_⟩
              dsimp only
              obtain ⟨hExtSP, hmPc⟩ := eval_ctop_mono_pack hExtD hExtP (mP := mP)
                (fperm% [AcbCtxPtrs] hmP)
              have hPm1Lt63 : P.length - 1 < 2 ^ 63 :=
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hP58 (by decide))
              have hPm1Lt64 : P.length - 1 < 2 ^ 64 := Nat.lt_trans hPm1Lt63 (by decide)
              have hdegInt : (BitVec.ofNat 64 P.length - 1#64).toInt =
                ((P.length - 1 : Nat) : Int) := by
                rw [hdegBv, q_bv64_toInt_of_lt_2_63
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPm1Lt64]; exact hPm1Lt63),
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPm1Lt64]
              exact hJ prod mP ⟨stP, hwfP, hExtSP, fun hne => by
                rcases hProd with h0 | hDenP
                · exact absurd h0 hne
                · simp only [topVal, hisD1, ↓reduceIte]; rwa [← hdegInt],
                fperm% hmPc⟩
          rintro ⟨stC, hwfC, hExtC, hDenTop, hmC⟩
          fjoin_vars (inv := fun ok0 mO =>
            (ok0 = 0#64 ∨ ok0 = 1#64) ∧
            (ok0 = 1#64 → (ArbAt stC scrPtr (.ball (RatBall.point (topVal : Rat))) ⋆
              AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆ ArbSlot (scrPtr + 40#64) ⋆
              AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
              WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R) mO) ∧
            (ok0 = 0#64 → (ArbSlot scrPtr ⋆
              AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆ ArbSlot (scrPtr + 40#64) ⋆
              AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
              WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R) mO));
              rotate_left 1
          · have hw0u := q_acbSlot_unpack (fperm% hmC : (AcbSlot scrPtr ⋆ _) mC)
            fbranch hctop0 hctopNz
            · exact hJ 0#64 mC ⟨Or.inl rfl, fun h => absurd h (by decide),
                fun _ => fperm% hw0u⟩
            · fsteps_straight; refine wp_call_spec hArbSetFmpz ?_
              dsimp only [vals, Arg.val]
              refine ⟨stC, topVal, _, hwfC, hDenTop hctopNz,
                by rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero]
                   fperm hw0u, fun mO hmO => ?_⟩
              rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero] at hmO
              dsimp only; exact hJ 1#64 mO ⟨Or.inr rfl, fun _ => fperm% hmO,
                fun h => absurd h (by decide)⟩
          rintro ⟨hok01, hO1, hO0⟩
          fsteps_straight; refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
          refine ⟨stC, if ok0 = 1#64 then
              (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆
               ArbAt stC scrPtr (.ball (RatBall.point (topVal : Rat))) ⋆
               AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
               WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆ R)
            else
              (AcbCtxPtrs ctx pool stC (scrPtr + 200#64) (scrCap - 200) ⋆
               ArbSlot scrPtr ⋆ AcbAt stC (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆
               AcbSlot resPtr ⋆ WithDom (FmpzPolyAtCap stC pPtr P allocP) dP ⋆ AcbAt stC zPtr vz ⋆
                 R),
            hwfC, by
              rcases hok01 with rfl | rfl
              · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; rw [hwEq]
                have h0' := hO0 rfl; fperm! h0'
              · simp only [↓reduceIte]; rw [hwEq]; have h1' := hO1 rfl; fperm! h1',
            fun m4 hm4 => ?_⟩
          rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero] at hm4
          have hInitLoop := eval_init_w0_pack hsub2 hwfC hExtC hok01 hP64 hlenGt hdegBv hisD
            rfl rfl hm4
          have hOuterJ := hJ
          fwhile_vars (μ := fun _ i => i.toNat)
            (inv := fun okL i mL =>
              EvalLoopInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isDeriv isD R i
                okL mL)
          · rintro ⟨stL, vw0, hwfL, hExtL, hokL01, hiGe, hiLe, hL1, hL0⟩
            refine wp_join_group
              (fun _ mE =>
                EvalPostInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isDeriv R okL
                  mE)
              (fun _ _ mE hPL => ?_) (fun Jex hJex => ?_)
            · refine wp_join_group (fun _ mF => JoinInv okL mF)
                (fun _ _ mF hJF => ?_) (fun Jif hJif => ?_)
              · fsteps_straight; exact hOuterJ okL mF hJF
              · rcases hPL with ⟨stE, vwE, h01E, hwfE, hExtE, hE1, hE0⟩
                rcases h01E with rfl | rfl
                · fbranch hnzE hzE
                  · exact absurd rfl hnzE
                  · have hmE := hE0 rfl
                    have ha := q_acbAt_to_slot_sep
                      (fperm% hmE : (AcbAt stE (scrPtr + 80#64) vz ⋆ _) mE)
                    have hreg := eval_collapse200 (p := scrPtr) (m := mE) (fperm% ha)
                    exact hJif () mE ⟨stE, 200, (.indet, .indet), Or.inl rfl, hwfE, hExtE,
                      h200Le, fun h => absurd h (by decide), fun _ => fperm% hreg⟩
                · fbranch hnzE hzE
                  · obtain ⟨hevE, hmE⟩ := hE1 rfl
                    refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_;
                    dsimp only [vals, Arg.val]
                    refine ⟨stE, vwE, _, hwfE, by rw [hwEq]; fperm hmE, fun mF hmF => ?_⟩
                    rw [hwEq] at hmF; fsteps_straight
                    fsep_apply [q_acbAt_to_slot_sep (p := scrPtr),
                      q_acbAt_to_slot_sep (p := scrPtr + 80#64),
                      eval_collapse200 (p := scrPtr)] at hmF
                    exact hJif () mF ⟨stE, 200, vwE, Or.inr rfl, hwfE, hExtE, h200Le,
                      fun _ => ⟨hevE, fperm% hmF⟩, fun h => absurd h (by decide)⟩
                  · exact absurd hzE (by decide)
            · fbranch hcont hexit; rotate_left 1
              · rcases hokL01 with rfl | rfl
                · exact hJex () mL ⟨stL, (.indet, .indet), Or.inl rfl, hwfL, hExtL,
                    fun h => absurd h (by decide), hL0⟩
                · obtain ⟨hInv1, hmL⟩ := hL1 rfl
                  have hiEq : i.toNat = isDeriv.toNat := Nat.le_antisymm hexit hiGe
                  exact hJex () mL ⟨stL, vw0, Or.inr rfl, hwfL, hExtL, fun _ => ⟨fun u hu => by
                    have hcu := hInv1 u hu; rw [hiEq] at hcu; rw [evalZPolyC_eq_evalZPolyComplex]
                    rcases hisD with rfl | rfl
                    · simpa [isD, hornerSuffix_zero_false] using hcu
                    · simpa [isD, hornerSuffix_one_true] using hcu, hmL⟩,
                    fun h => absurd h (by decide)⟩
              fbranch hokNz hokZ; rotate_left 1
              · rcases hokL01 with rfl | h1
                · exact hJex () mL ⟨stL, (.indet, .indet), Or.inl rfl, hwfL, hExtL,
                    fun h => absurd h (by decide), hL0⟩
                · exact absurd (h1.symm.trans hokZ) (by decide)
              have hiPos : 0 < i.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hcont
              have hiSub : (i - 1#64).toNat = i.toNat - 1 :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiPos)
              have hiLtP : i.toNat < P.length := Nat.lt_of_le_of_lt hiLe hPm1
              have hStepInv : ∀ okS mS,
                  EvalStepInv ctx pool resPtr pPtr zPtr scrPtr scrCap st P allocP dP vz isD R
                    (i.toNat - 1) okS mS →
                  J (okS, i - 1#64, ()) mS := fun okS mS hS => by
                rcases hS with ⟨stS, vwS, hwfS, hExtS, hokS01, hS1, hS0⟩
                exact hBack okS (i - 1#64) mS (by rw [hiSub]; exact Nat.sub_lt hiPos (by decide))
                  ⟨stS, vwS, hwfS, hExtS, hokS01,
                    by rw [hiSub]; exact Nat.le_sub_one_of_lt hcont,
                    by rw [hiSub]; exact Nat.le_trans (Nat.sub_le _ 1) hiLe,
                    by rw [hiSub]; exact hS1, hS0⟩
              obtain ⟨hInv1, hmL⟩ :=
                hL1 (by rcases hokL01 with h | h; exact absurd h hokNz; exact h)
              obtain ⟨_, _, _, hmLa⟩ := arbCtxPtrs_to_acbCtx
                (fperm% hmL : (ArbCtxPtrs ctx pool stL _ _ ⋆ _) mL)
              fsteps_straight; dsimp only
              refine wp_call_spec ((hAcbMul.of_le Spec.le_or_right).of_le Spec.le_or_left) ?_
              dsimp only [vals, Arg.val]
              refine ⟨pool, scrPtr + 200#64, scrCap - 200, stL, vw0, vz, _, rfl, hwfL,
                hsub2.1, hsub2.2.1, hsub2.2.2, by rw [hw1p, hwEq]; fperm hmLa,
                fun okM stM vwM mM _ hwfM hExtM => ⟨fun h1 hMul hmM => ?_, fun h0 hmM => ?_⟩⟩
              · subst h1; rw [hw1p, hwEq] at hmM
                obtain ⟨hExtLM, cPtrM, cValH, hPM58, hldCM, hciLoad, hciDen, hmMctx⟩ :=
                  eval_step_reads_ci hsub2 hExtL hExtM hiPos hiLe (mM :=
                    mM) (fperm% hmM)
                fsteps_straight; refine wp_ld hldCM ?_; fsteps_straight; dsimp only
                refine wp_ld hciLoad ?_
                refine wp_join_group (fun xs mS =>
                  EvalStepInv ctx pool resPtr pPtr zPtr scrPtr scrCap
                    st P allocP dP vz isD R (i.toNat - 1) xs.1 mS)
                  (fun _ xs mS hI => by fsteps_straight; exact hStepInv xs.1 mS hI)
                  (fun Jst hJst => ?_)
                fbranch hokC hfailC; rotate_left 1
                · exact absurd hfailC (by decide)
                fbranch hciNz hciZ; rotate_left 1
                · have hc0 : P.getD (i.toNat - 1) 0 = 0 := by
                    rw [hciZ] at hciDen; exact q_eval_denotes_zero_eq hciDen
                  exact hJst (1#64, cValH, ()) mM ⟨stM, vwM, hwfM, hExtLM, Or.inr rfl,
                    fun _ => ⟨eval_step_zero_sound hiPos hiLtP hc0 hInv1
                        (fun a b ha hb _ => hMul a b ha hb trivial),
                      fperm% hmMctx⟩, fun h => by cases h⟩
                let cVal : Int := if isD then P.getD (i.toNat - 1) 0 * ((i.toNat - 1 : Nat) : Int)
                  else P.getD (i.toNat - 1) 0
                let CiInv : BitVec 64 → Mem 64 → Prop := fun ciH2 mCi2 => ∃ stCi : PoolState,
                  stCi.Wf ∧ stM.Extends stCi ∧ (ciH2 ≠ 0#64 → BigInt.Denotes stCi ciH2 cVal) ∧
                  (ArbCtxPtrs ctx pool stCi (scrPtr + 200#64) (scrCap - 200) ⋆
                    AcbAt stCi scrPtr vwM ⋆
                   AcbAt stCi (scrPtr + 80#64) vz ⋆ ArbSlot (scrPtr + 160#64) ⋆ AcbSlot resPtr ⋆
                   WithDom (FmpzPolyAtCap stCi pPtr P allocP) dP ⋆ AcbAt stCi zPtr vz ⋆ R) mCi2
                fjoin_vars (inv := fun ciH2 mCi2 => CiInv ciH2 mCi2); rotate_left 1
                · fbranch hdNz hdZ; rotate_left 1
                  · have hisD0 : isD = false := by
                      rcases hisD with rfl | rfl; rfl; exact absurd hdZ (by decide)
                    exact hJ cValH mM ⟨stM, hwfM, PoolState.Extends.refl stM,
                      fun _ => by simp only [cVal, hisD0]; exact hciDen, hmMctx⟩
                  have hisD1 : isD = true := by
                    rcases hisD with rfl | rfl; exact absurd rfl hdNz; rfl
                  obtain ⟨_, _, _, hmMa'⟩ := arbCtxPtrs_to_acbCtx
                    (fperm% hmMctx : (ArbCtxPtrs ctx pool stM _ _ ⋆ _) mM)
                  refine wp_call_spec hBiFromI64 ?_; dsimp only [vals, Arg.val]
                  refine ⟨stM, _, hwfM, by unfold AcbCtxPtrs at hmMa'; fperm hmMa',
                    fun ih stI mI hwfI hExtI hIh hmI => ?_⟩
                  dsimp only
                  fjoin_vars (inv := fun ciH2 mCi2 => CiInv ciH2 mCi2)
                  · intro hInv; fsteps_straight; exact hJ _ _ hInv
                  · fbranch hih0 hihNz
                    · obtain ⟨_, hmIctx⟩ :=
                        eval_ci_mono_pack hsub2 (PoolState.Extends.refl stM) hExtI
                        (mP := mI) (fperm% [AcbCtxPtrs] hmI)
                      exact hJ 0#64 mI ⟨stI, hwfI, hExtI, fun h => absurd rfl h, hmIctx⟩
                    rcases hIh with h0 | hDenIh
                    · exact absurd h0 hihNz
                    refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
                    refine ⟨stI, P.getD (i.toNat - 1) 0, (i - 1#64).toInt, _, hwfI,
                      BigInt.Denotes.mono hExtI hciDen, hDenIh, fperm% hmI,
                      fun prod stP mP hwfP hExtP hProd hmP => ?_⟩
                    dsimp only
                    obtain ⟨hExtMP, hmPctx⟩ := eval_ci_mono_pack hsub2 hExtI hExtP (mP := mP)
                      (fperm% [AcbCtxPtrs] hmP)
                    have hiInt : (i - 1#64).toInt = ((i.toNat - 1 : Nat) : Int) := by
                      rw [q_bv64_toInt_of_lt_2_63 (by
                        rw [hiSub]; exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLtP)
                          (Nat.lt_trans hP58 (by decide))), hiSub]
                    exact hJ prod mP ⟨stP, hwfP, hExtMP, fun hne => by
                      rcases hProd with h0 | hDenP
                      · exact absurd h0 hne
                      · simp only [cVal, hisD1, ↓reduceIte]; rwa [← hiInt], hmPctx⟩
                rintro ⟨stCi, hwfCi, hExtMCi, hCiDen, hmCi⟩
                have hExtSCi := PoolState.Extends.trans hExtLM hExtMCi
                refine wp_join_group
                  (fun v mF => EvalStepInv ctx pool resPtr pPtr zPtr scrPtr scrCap
                    st P allocP dP vz isD R (i.toNat - 1) v.1 mF)
                  (fun _ v mF hI => by
                    fsteps_straight; exact hJst (v.1, ciH2, ()) mF hI) (fun Jf hJf => ?_)
                fbranch hciBi0 hciBiNz
                · have hd :=
                    q_acbAt_to_slot_sep (fperm% hmCi : (AcbAt stCi scrPtr vwM ⋆ _) mCi2)
                  exact hJf (0#64, ()) mCi2 ⟨stCi, (.indet, .indet), hwfCi, hExtSCi, Or.inl rfl,
                    fun h => absurd h (by decide), fun _ => fperm% hd⟩
                · refine wp_call_spec hArbSetFmpz ?_; dsimp only [vals, Arg.val]
                  refine ⟨stCi, cVal, _, hwfCi, hCiDen hciBiNz, by
                    rw [hctEq']; fperm hmCi,
                    fun mCt hmCt => ?_⟩
                  rw [hctEq'] at hmCt; dsimp only; fbranch hsf0 hsf1
                  · exact absurd hsf0 (by decide)
                  · have hw0u :=
                      q_acbAt_unpack (fperm% hmCt : (AcbAt stCi scrPtr vwM ⋆ _) mCt)
                    have hw00 : w + (0 : BitVec 64) * 80 = scrPtr := by
                      rw [hwEq, show (0 : BitVec 64) * 80 = 0#64 by decide, BitVec.add_zero]
                    have hneWct : scrPtr ≠ scrPtr + 160#64 := fun h => by
                      have h1 := congrArg (· - scrPtr) h
                      rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at h1;
                      exact absurd h1 (by decide)
                    fsteps_straight; refine wp_call_spec hArbAdd ?_
                    dsimp only [vals, Arg.val]
                    refine ⟨pool, scrPtr + 200#64, stCi, scrCap - 200, vwM.1,
                      .ball (RatBall.point (cVal : Rat)), _, hwfCi,
                      by rw [hw00, hctEq']; unfold ArbBinPre; simp only [hneWct,
                        ↓reduceIte]; fperm hw0u,
                      fun rcA stA vrA mA _ hwfA hExtA =>
                        ⟨fun h1 hAdd _ hmA => ?_, fun h0 hmA => ?_⟩⟩
                    · subst h1; unfold ArbBinRest at hmA; rw [hw00, hctEq'] at hmA
                      simp only [hneWct, ↓reduceIte] at hmA; dsimp only; fbranch ha0 ha1
                      · exact absurd ha0 (by decide)
                      · exact hJf (1#64,
                          ()) mA (eval_step_add_pack hwfA hExtSCi hExtA hiPos hiLtP rfl hInv1
                          (fun a b ha hb _ => hMul a b ha hb trivial) (fun x y hx hy _ =>
                            hAdd x y hx hy trivial)
                          (mA := mA) (fperm% hmA))
                    · subst h0; unfold ArbBinRest at hmA; rw [hw00, hctEq'] at hmA
                      simp only [hneWct, ↓reduceIte] at hmA; dsimp only; fbranch ha0 ha1
                      · exact hJf (0#64, ()) mA (eval_step_fail_pack hwfA hExtSCi hExtA (mA :=
                          mA) (fperm% hmA))
                      · exact absurd rfl ha1
              · subst h0; rw [hw1p, hwEq] at hmM
                obtain ⟨hExtLM, cPtrM, cValH, hldCM, hciLoad, hmMctx⟩ :=
                  eval_step_reads_ci_fail hsub2 hExtL hExtM hiPos hiLe (mM :=
                    mM) (fperm% hmM)
                fsteps_straight; refine wp_ld hldCM ?_; fsteps_straight; dsimp only
                refine wp_ld hciLoad ?_; refine wp_join_group (fun xs mS =>
                  EvalStepInv ctx pool resPtr pPtr zPtr scrPtr scrCap
                    st P allocP dP vz isD R (i.toNat - 1) xs.1 mS)
                  (fun _ xs mS hI => by fsteps_straight; exact hStepInv xs.1 mS hI)
                  (fun Jst hJst => ?_)
                fbranch hokC hfailC
                · exact absurd hokC (by decide)
                · exact hJst (0#64, cValH, ()) mM ⟨stM, (.indet, .indet), hwfM, hExtLM, Or.inl rfl,
                    fun h => absurd (show (0#64 : BitVec 64) = 1#64 from h) (by decide),
                    fun _ => fperm% hmMctx⟩
          · fsteps_straight; exact hJ ok0 (BitVec.ofNat 64 P.length - 1#64) m4 hInitLoop

theorem qqbar_eval_poly_acb_wp (Γ : Env)
    (hCore : Γ.Has "qqbar_eval_poly_core" qqbarEvalPolyCoreSpec) :
    ∀ xs m Q X, qqbarEvalPolyAcbFullSpec xs m Q X →
      Func.wp Γ qqbar_eval_poly_acb.body xs m Q X := by
  rintro ⟨ac, res, p, z, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_eval_poly_acb, qqbar_eval_poly_acb_body]
  refine wp_call_spec hCore ?_; dsimp only [vals, Arg.val]
  exact ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, Or.inl rfl, hm,
    fun rc st' vres m' h01 hwf' hExt' =>
      ⟨fun h1 hev hm' => (hQ rc st' vres m' h01 hwf' hExt').1 h1 (by simpa using hev) hm',
       fun h0 hm' => (hQ rc st' vres m' h01 hwf' hExt').2 h0 hm'⟩⟩

theorem qqbar_eval_poly_deriv_acb_wp (Γ : Env)
    (hCore : Γ.Has "qqbar_eval_poly_core" qqbarEvalPolyCoreSpec) :
    ∀ xs m Q X, qqbarEvalPolyDerivAcbFullSpec xs m Q X →
      Func.wp Γ qqbar_eval_poly_deriv_acb.body xs m Q X := by
  rintro ⟨ac, res, p, z, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_eval_poly_deriv_acb, qqbar_eval_poly_deriv_acb_body]
  refine wp_call_spec hCore ?_; dsimp only [vals, Arg.val]
  exact ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vz, R, hwf, Or.inr rfl, hm,
    fun rc st' vres m' h01 hwf' hExt' =>
      ⟨fun h1 hev hm' => (hQ rc st' vres m' h01 hwf' hExt').1 h1 (by simpa using hev) hm',
       fun h0 hm' => (hQ rc st' vres m' h01 hwf' hExt').2 h0 hm'⟩⟩

theorem qqbar_poly_max_bits_wp (Γ : Env)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec) :
    ∀ xs m Q X, qqbarPolyMaxBitsSpec xs m Q X → Func.wp Γ qqbar_poly_max_bits.body xs m Q X := by
  rintro ⟨pool, pPtr, ⟨⟩⟩ m Q X ⟨st, P, allocP, dP, R, hwf, hm, hQ⟩
  have hReads := fmpzPolyAtCap_reads (m := m)
    (withDom_elim (fperm% hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m))
  obtain ⟨cPtr, hs, _, _, hhsLen, hlenLe, hltAlloc, hden, hldC, hldLen, _, hldE⟩ := hReads
  have hP58 : P.length < 2 ^ 58 := Nat.lt_of_le_of_lt hlenLe hltAlloc
  have hP64 : P.length < 2 ^ 64 := Nat.lt_trans hP58 (by decide)
  dsimp only [Func.wp, qqbar_poly_max_bits, qqbar_poly_max_bits_body]
  fwhile_vars (μ := fun _ i => P.length - i.toNat)
    (inv := fun _mx i m0 => m = m0 ∧ i.toNat ≤ P.length)
  · rintro ⟨rfl, hiLe⟩
    fsteps_straight; refine wp_ld hldLen ?_
    fbranch hilt hige
    · have hiNat : i.toNat < P.length := by
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP64] at hilt
      have hiHs : i.toNat < hs.length := hhsLen.symm ▸ hiNat
      have hi58 : i.toNat < 2 ^ 58 := Nat.lt_trans hiNat hP58
      have hi8Lt : 8 * i.toNat < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi58 (by decide)) (by decide)
      have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mul_comm i.toNat 8, Nat.mod_eq_of_lt hi8Lt]
      have hElem : loadVal m i64 (cPtr + i * 8) = some (hs[i.toNat]'hiHs) := by
        rw [hi8]; exact hldE i.toNat hiHs
      have hDenI : BigInt.Denotes st (hs[i.toNat]'hiHs) (P[i.toNat]'hiNat) :=
        BigIntListDenotes.getElem hden i.toNat hiHs hiNat
      fsteps_straight; refine wp_ld hldC ?_; fsteps_straight; dsimp only
      refine wp_ld hElem ?_
      refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
      refine ⟨st, P[i.toNat]'hiNat, WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R, hwf, hDenI,
        by fperm hm, ?_⟩
      dsimp only
      fjoin_vars (inv := fun _mx1 m1 => m = m1)
      · rintro rfl; fsteps_straight
        have hiAdd : (i + 1#64).toNat = i.toNat + 1 :=
          q_bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hi58) (by decide))
        exact hBack _ (i + 1#64) m
          (by rw [hiAdd]; exact Nat.sub_lt_sub_left hiNat (Nat.lt_succ_self _))
          ⟨rfl, by rw [hiAdd]; exact hiNat⟩
      · fbranch hgt hle
        · exact hJ _ m rfl
        · exact hJ _ m rfl
    · exact hQ _
  · fsteps_straight; exact hJ 0#64 0#64 m ⟨rfl, Nat.zero_le _⟩

/-! ## 19–21. `qqbar_krawczyk_cert`, `qqbar_point_newton_to_box`, & `qqbar_refine_enclosure` -/


theorem qqbar_krawczyk_cert_wp (Γ : Env)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hMidPt : Γ.Has "qqbar_set_mid_point" qqbarSetMidPointSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbDiv : Γ.Has "acb_div" acbDivFullSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    (hMagSet2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec) (hAcbSub : Γ.Has "acb_sub" acbSubFullSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec) (hAcbAdd : Γ.Has "acb_add" acbAddFullSpec)
    (hAcbCon : Γ.Has "qqbar_acb_contains" qqbarAcbContainsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) :
    ∀ xs m Q X, qqbarKrawczykCertSpec xs m Q X →
      Func.wp Γ qqbar_krawczyk_cert.body xs m Q X := by
  rintro ⟨ctx, boxPtr, pPtr, ptPtr, prec, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vPt, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_krawczyk_cert, qqbar_krawczyk_cert_body]
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vPt, _, hwf, fperm% hm, ?_⟩; dsimp only; fbranch hinf hfin
  · exact (hQ 0#64 st (.indet, .indet) m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  · obtain ⟨_, _, _, hPnorm, _, hlenLe, hlt, _, _, hldLen, _, _⟩ := fmpzPolyAtCap_reads (m := m)
      (withDom_elim (fperm% hm : (WithDom _ dP ⋆ _) m))
    fsteps_straight; refine wp_ld hldLen ?_; fbranch hdeg0 hdeg1
    · exact (hQ 0#64 st (.indet, .indet) m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
    · have hP64 : P.length < 2 ^ 64 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt hlenLe hlt) (by decide)
      have hPlen2 : 2 ≤ P.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP64] at hdeg1; exact hdeg1
      rcases hvPt : vPt with ⟨vPtR, vPtI⟩
      rcases vPtR with bPtR | _; rotate_left 1;
      · simp [hvPt, AcbVal.isFinite, ArbVal.isFinite] at hfin
      rcases vPtI with bPtI | _; rotate_left 1;
      · simp [hvPt, AcbVal.isFinite, ArbVal.isFinite] at hfin
      rw [hvPt] at hm
      obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx
        (fperm% hm : (ArbCtxPtrs ctx pool st scrPtr scrCap ⋆ _) m)
      let JoinInv :=
        KrawczykJoinInv ctx pool boxPtr pPtr ptPtr scrPtr scrCap st P allocP dP bPtR bPtI R
      have hJoinBody := fun certJ mJ (hInv : JoinInv certJ mJ) =>
        krawczyk_join_body hcap58 hscrPos hscrFit hvPt hQ hInv
      obtain ⟨h800Al, h48Al⟩ := krawczyk_al_consts
      fsteps_straight; refine wp_ld (arbCtxPtrs_load_scr (fperm% hm)) ?_; fsteps_straight
      refine wp_ld (arbCtxPtrs_load_cap (fperm% hm)) ?_; fsteps_straight
      refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨pool, scrPtr, scrCap, BiPool.At pool st ⋆ AcbSlot boxPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st ptPtr (.ball bPtR, .ball bPtI) ⋆ R,
        hcap58, hscrPos, hscrFit, fperm% [AcbCtxPtrs] hctxA, fun w m1 hwRes => ?_⟩
      dsimp only; fsteps_straight
      rcases hwRes with ⟨rfl, hm1⟩ | ⟨hwEq, hwNe, h800Le, hm1⟩
      · fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
          by fperm hm1, fun mw m2 hmwRes => ?_⟩
        dsimp only; fjoin_vars (inv := JoinInv)
        · intro hI; have hb := hJoinBody _ _ hI; fsteps_straight
          refine ⟨hb.1, ?_⟩; fsteps_straight; exact ⟨hb.2.1, hb.2.2⟩
        · fbranch h0 hnz
          · exact absurd rfl h0
          · exact hJ 0#64 m2 (krawczyk_oom0_pack mw hcap58 hscrPos hscrFit hwf h48Al hmwRes
              (fun _ h => fperm% h))
      · rw [h800Al] at h800Le hm1; have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h800Le
        fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, scrPtr + 800#64, scrCap - 800, _, hsub1.1, hsub1.2.1, hsub1.2.2,
          by fperm hm1, fun mw m2 hmwRes => ?_⟩
        dsimp only; fjoin_vars (inv := JoinInv)
        · intro hI; have hb := hJoinBody _ _ hI; fsteps_straight
          refine ⟨hb.1, ?_⟩; fsteps_straight; exact ⟨hb.2.1, hb.2.2⟩
        · fbranch hwNz hwZ; rotate_left 1
          · exact absurd hwZ hwNe
          fbranch hmwNz hmwZ; rotate_left 1
          · rcases hmwRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
            · exact hJ 0#64 m2 (krawczyk_s1_alloc2_fail hsub1 hwf h800Le
                (fperm% [AcbCtxPtrs] hm2))
            · exact absurd hmwZ hne
          rcases hmwRes with ⟨hmw0, _⟩ | ⟨hmwEq, _, h48Le, hm2⟩
          · exact absurd hmw0 hmwNz
          rw [h48Al] at h48Le hm2; have h848Le : 848 ≤ scrCap := le_add_of_le_sub h800Le h48Le
          have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h848Le
          rw [show scrPtr + 800#64 + 48#64 = scrPtr + 848#64 by rw [BitVec.add_assoc]; rfl,
            Nat.sub_sub scrCap 800 48] at hm2
          have hm2s1 := krawczyk_split_s1 (p := scrPtr) (m := m2) (krawczyk_merge848 (p := scrPtr)
            (fperm% hm2 : (region scrPtr 800 ⋆ region (scrPtr + 800#64) 48 ⋆ _) m2))
          obtain ⟨hw1p, hw2p, hw3p, hw4p, hw5p, hw6p, hw7p, hw8p, hw9p, hm1p, hm2p⟩ :=
            q_krawczyk_ptrs hwEq hmwEq
          fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm2s1)) ?_
          refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (.ball bPtR, .ball bPtI), _, hwf, fperm% hm2s1, ?_⟩; dsimp only
          refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
          refine ⟨st, P, allocP, dP, _, hwf, fperm% hm2s1, fun _ => ?_⟩
          dsimp only; fsteps_straight
          obtain ⟨_, _, _, _, _, _, _, _, _, hldLen2, _, _⟩ := fmpzPolyAtCap_reads (m := m2)
            (withDom_elim (fperm% hm2s1 : (WithDom _ dP ⋆ _) m2))
          refine wp_ld hldLen2 ?_; fsteps_straight
          refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
          refine wp_call_spec hMidPt ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (.ball bPtR, .ball bPtI), _, hwf, by rw [hwEq]; fperm hm2s1,
            fun vw0 m3 hMid hm3 => ?_⟩
          rw [hwEq] at hm3; let isR : Bool := decide (bPtI.mid = 0 ∧ bPtI.rad = 0)
          let mIm : Rat := if isR then 0 else bPtI.mid
          have hv0Eq : vw0 = (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) := by
            have hMid' := hMid bPtR bPtI rfl
            by_cases hR : bPtI.mid = 0 ∧ bPtI.rad = 0 <;>
              simp [AcbVal.isReal, ArbVal.isExactZero, hR, isR, mIm] at hMid' ⊢ <;> exact hMid'
          rw [hv0Eq] at hm3
          have hm3ctx := acbCtxPtrs_to_arbCtx (m := m3) hsub2.1 hsub2.2.1 hsub2.2.2
            (fperm% [AcbCtxPtrs] hm3 :
              (AcbCtxPtrs ctx pool st (scrPtr + 848#64) (scrCap - 848) ⋆ _) m3)
          refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
            (fun _ xs mJ hI => by fsteps_straight; exact hJ xs.1 mJ hI) (fun J1 hJ1 => ?_)
          fsteps_straight; refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scrPtr + 848#64, scrCap - 848, st, P, allocP, dP,
            (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)), _, hwf,
            by rw [hw1p, hwEq]; fperm hm3ctx,
            fun rc1 st1 vw1 m4 _ hwf1 hExt1 => ⟨fun h1 hEval1 hm4 => ?_, fun h0 hm4 => ?_⟩⟩
          · subst h1; rw [hw1p, hwEq] at hm4; dsimp only; fbranch hb1 hk1; rotate_left 1;
            · exact absurd hk1 (by decide)
            fsteps_straight; refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scrPtr + 848#64, scrCap - 848, st1, P, allocP, dP,
              (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)), _, hwf1,
              by rw [hw2p, hwEq]; fperm hm4,
              fun rc2 st2 vw2 m5 _ hwf2 hExt2 => ⟨fun h1 hDeriv2 hm5 => ?_, fun h0 hm5 => ?_⟩⟩
            · subst h1; rw [hw2p, hwEq] at hm5; dsimp only; fbranch hb2 hk2; rotate_left 1;
              · exact absurd hk2 (by decide)
              have hExt12 := PoolState.Extends.trans hExt1 hExt2
              obtain ⟨_, _, _, hm5a⟩ :=
                arbCtxPtrs_to_acbCtx (fperm% hm5 : (ArbCtxPtrs ctx pool st2 _ _ ⋆ _) m5)
              fsteps_straight; refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, vw2, _, hwf2, by
                unfold AcbCtxPtrs at hm5a; rw [hw2p]; fperm hm5a,
                fun rcZ _ hNoZ => ?_⟩
              dsimp only; fbranch hnz2 hz2; rotate_left 1
              · fsep_apply [q_acbAt_to_slot_sep (p := scrPtr),
                  q_acbAt_to_slot_sep (p := scrPtr + 80#64),
                  q_acbAt_to_slot_sep (p := scrPtr + 160#64),
                  q_acbAt_mono hExt12 (p := ptPtr)] at hm5
                exact hJ1 (0#64, ()) m5 (krawczyk_s1_fail_collapse hwf2 hExt12 h848Le (fperm% hm5))
              have hw2_nz : ¬ vw2.contains (0, 0) := hNoZ hnz2
              fsep_apply [q_acbAt_mono hExt2 (p := scrPtr + 80#64)] at hm5a
              fsteps_straight; refine wp_call_spec (hAcbDiv.of_le Spec.le_or_left) ?_;
              dsimp only [vals, Arg.val]
              refine ⟨pool, scrPtr + 848#64, scrCap - 848, st2, vw1, vw2, _, hwf2,
                hsub2.1, hsub2.2.1, hsub2.2.2, by rw [hw3p, hw1p, hw2p]; fperm hm5a,
                fun rc3 st3 vw3 m6 _ hwf3 hExt3 => ⟨fun h1 hDiv3 hm6 => ?_, fun h0 hm6 => ?_⟩⟩
              · subst h1; rw [hw3p, hw1p, hw2p] at hm6; dsimp only; fbranch hb3 hk3; rotate_left 1;
                · exact absurd hk3 (by decide)
                have hExt13 := PoolState.Extends.trans hExt12 hExt3
                fsteps_straight; refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, vw3, _, hwf3, by rw [hw3p]; fperm hm6, ?_⟩
                dsimp only; fbranch hinf3 hfin3; rotate_left 1
                · exact hJ1 (0#64, ()) m6
                    (krawczyk_s1_fin3_fail hsub2 hwf3 hExt13 hExt3 h848Le (fperm% hm6))
                obtain ⟨m3r, r3r, m3i, r3i, h3r, h3i, hm6u⟩ :=
                  krawczyk_stage2_unpack hExt3 (m6 := m6) (by
                  have ha := acbCtxPtrs_to_arbCtx (m := m6) hsub2.1 hsub2.2.1 hsub2.2.2
                    (fperm% hm6 : (AcbCtxPtrs ctx pool st3 _ _ ⋆ _) m6)
                  fperm ha)
                obtain ⟨hw00, hw30, hw40, hw50, hw90⟩ := krawczyk_s2_offs hwEq
                obtain ⟨_, _, _, hm6uA⟩ := arbCtxPtrs_to_acbCtx
                  (fperm% hm6u : (ArbCtxPtrs ctx pool st3 _ _ ⋆ _) m6)
                rw [hmwEq] at hm1p hm2p
                unfold AcbCtxPtrs at hm6uA; fsteps_straight; dsimp only; rw [hw30]; try rw [hmwEq]
                refine krawczyk_arf_get_mag_wp hArfGetMag hwf3 (fperm% hm6uA)
                  (fun v0 m7 hm7 => ?_)
                fsteps_straight; dsimp only; rw [hw30]
                refine krawczyk_mag_add_wp hMagAdd (fperm% hm7) (fun v1 m8 _ hm8 => ?_)
                fsteps_straight; dsimp only; rw [hm1p, hw30]
                refine krawczyk_arf_get_mag_wp hArfGetMag hwf3 (fperm% hm8)
                  (fun v2 m9 hm9 => ?_)
                fsteps_straight; dsimp only; rw [hw30]
                refine krawczyk_mag_add_wp hMagAdd (fperm!% hm9) (fun v3 m10 _ hm10 => ?_)
                fsteps_straight; dsimp only; try rw [hmwEq]
                refine krawczyk_mag_add_wp hMagAdd (fperm!% hm10) (fun v4 m11 _ hm11 => ?_)
                fsteps_straight; dsimp only;
                refine krawczyk_mag_mul2_wp hMagMul2 (m :=
                  m11) (fperm% hm11) (fun v5 m12 hm12 => ?_)
                fsteps_straight; dsimp only; rw [hm2p]; refine wp_call_spec hMagSet2Exp ?_
                dsimp only [vals, Arg.val]
                refine ⟨_, fperm% hm12, fun vEps m13 hvEps _ hm13 => ?_⟩
                dsimp only; fsteps_straight; dsimp only; rw [hm2p]
                refine krawczyk_mag_add_pos_wp hMagAdd hvEps (m :=
                  m13) (fperm% hm13) (fun rOpt m14 hrPos hm14 => ?_)
                have hm14r := krawczyk_stage2_repack h3r h3i (m14 := m14) (by
                  have hc := acbCtxPtrs_to_arbCtx (m := m14) hsub2.1 hsub2.2.1 hsub2.2.2
                    (fperm% [AcbCtxPtrs] hm14)
                  fperm! hc)
                have hne40 : scrPtr + 320#64 ≠ scrPtr := fun h => absurd (congrArg (· - scrPtr) h)
                  (by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self]; decide)
                fsteps_straight; refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, .finite bPtR.mid, _, hwf3, by
                  rw [hw40, hw00]; unfold ArfUnaryPre; simp only [hne40, ↓reduceIte];
                  fperm hm14r,
                  fun m15 hm15 => ?_⟩
                unfold ArfUnaryRest at hm15; rw [hw40, hw00] at hm15;
                simp only [hne40, ↓reduceIte] at hm15
                fsteps_straight; dsimp only; rw [hw40]; try rw [hmwEq]
                refine krawczyk_mag_set_wp hMagSet (fperm% hm15) (fun m16 hm16 => ?_)
                fsteps_straight; refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, _, hwf3, by rw [hw50]; fperm hm16, fun m17 hm17 => ?_⟩
                rw [hw50] at hm17; fsteps_straight; dsimp only; rw [hw50]; try rw [hmwEq]
                refine krawczyk_mag_set_wp hMagSet (fperm% hm17) (fun m18 hm18 => ?_)
                obtain ⟨v4r, v5r, hv4r, hv5r, hm18p5⟩ :=
                  krawczyk_s2_real_fin_pack hrPos (m18 := m18) (fperm% hm18)
                refine wp_join_group (fun _ m22 => ∃ (v4i v5i : ArbVal),
                    ((rOpt = none → v4i = (if isR then .ball (RatBall.point 0) else .indet) ∧
                        v5i = (if isR then .ball (RatBall.point 0) else .indet)) ∧
                     (∀ r : Rat, rOpt = some r → ∃ h0 : 0 ≤ r,
                        v4i = (if isR then .ball (RatBall.point 0) else .ball ⟨mIm, r, h0⟩) ∧
                        v5i = (if isR then .ball (RatBall.point 0) else .ball ⟨0, r, h0⟩))) ∧
                    (ArbCtxPtrs ctx pool st3 (scrPtr + 848#64) (scrCap - 848) ⋆ AcbAt st3 scrPtr
                      (.ball (RatBall.point bPtR.mid), .ball (RatBall.point mIm)) ⋆
                        AcbSlot (scrPtr + 80#64) ⋆
                     AcbAt st3 (scrPtr + 160#64) vw2 ⋆ AcbAt st3 (scrPtr + 240#64) vw3 ⋆
                     AcbAt st3 (scrPtr + 320#64) (v4r, v4i) ⋆ AcbAt st3 (scrPtr + 400#64) (v5r,
                       v5i) ⋆
                     region (scrPtr + 480#64) 320 ⋆ region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
                     WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ AcbAt st3 ptPtr (.ball bPtR,
                       .ball bPtI) ⋆ R) m22)
                  (fun _ _ m22 ⟨v4i, v5i, hv45i, hm22f⟩ => by
                    have hm22k := krawczyk_split_s3 (p := scrPtr) (m := m22)
                      (fperm% hm22f : (region (scrPtr + 480#64) 320 ⋆ _) m22)
                    fsteps_straight; refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
                    refine ⟨st3, _, hwf3, by rw [hw8p]; fperm hm22k, fun m23 hm23 => ?_⟩
                    rw [hw8p] at hm23
                    refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
                      (fun _ xs mJ hI => by fsteps_straight; exact hJ1 xs mJ hI) (fun J2 hJ2 => ?_)
                    fsteps_straight; dsimp only;
                    refine krawczyk_s3_deriv_wp hDeriv hExt13 hwf3 h848Le hw6p hw4p
                      (fperm% hm23)
                      (fun st4 vw6 m24 hwf4 hExt4 hD6 hm24 => ?_) (fun m24 hF => by
                        dsimp only; fbranch hb6 hk6; (· exact absurd hb6 (by decide));
                        exact hJ2 _ m24 hF)
                    dsimp only; fbranch hb6 hk6; rotate_left 1; · exact absurd hk6 (by decide)
                    have hExt14 := PoolState.Extends.trans hExt13 hExt4
                    obtain ⟨_, _, _, hm24a⟩ := arbCtxPtrs_to_acbCtx
                      (fperm% hm24 : (ArbCtxPtrs ctx pool st4 _ _ ⋆ _) m24)
                    fsteps_straight; refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
                    refine ⟨st4, vw6, _, hwf4, by
                      unfold AcbCtxPtrs at hm24a; rw [hw6p]; fperm hm24a,
                      fun rcZ6 _ hNoZ6 => ?_⟩
                    dsimp only; fbranch hnz6 hz6; rotate_left 1
                    · exact hJ2 (0#64, ()) m24 (krawczyk_s3_con0_fail hwf4 hExt14 hExt4 h848Le hm24)
                    have hw6_nz : ¬ vw6.contains (0, 0) := hNoZ6 hnz6
                    fsteps_straight; dsimp only
                    refine krawczyk_s3_div_wp hAcbDiv hsub2 hExt14 hExt4 hwf4 h848Le
                      hw7p hw6p hw2p (fperm% hm24a)
                      (fun st5 vw7a m25 hwf5 hExt5 hDiv7 hm25 => ?_) (fun m25 hF => by
                        dsimp only; fbranch hb7a hk7a; (· exact absurd hb7a (by decide));
                        exact hJ2 _ m25 hF)
                    dsimp only; fbranch hb7a hk7a; rotate_left 1; · exact absurd hk7a (by decide)
                    have hExt45 := PoolState.Extends.trans hExt4 hExt5
                    fsteps_straight; dsimp only;
                    refine krawczyk_s3_sub1_wp hAcbSub hsub2 hExt14 hExt4 hExt5 hwf5 h848Le
                      hw7p hw8p (fperm% hm25) (fun st6 vw7b m26 hwf6 hExt6 hSub7 hm26 =>
                        ?_)
                      (fun m26 hF => by
                        dsimp only; fbranch hb7b hk7b; (· exact absurd hb7b (by decide));
                        exact hJ2 _ m26 hF)
                    dsimp only; fbranch hb7b hk7b; rotate_left 1; · exact absurd hk7b (by decide)
                    have hExt46 := PoolState.Extends.trans hExt45 hExt6
                    fsteps_straight; dsimp only
                    refine krawczyk_s3_mul_wp hAcbMul hsub2 hExt14 hExt4 hExt5 hExt6 hwf6
                      h848Le hw7p hw5p (fperm% hm26)
                      (fun st7 vw7c m27 hwf7 hExt7 hMul7 hm27 => ?_) (fun m27 hF => by
                        dsimp only; fbranch hb7c hk7c; (· exact absurd hb7c (by decide));
                        exact hJ2 _ m27 hF)
                    dsimp only; fbranch hb7c hk7c; rotate_left 1; · exact absurd hk7c (by decide)
                    have hExt47 := PoolState.Extends.trans hExt46 hExt7
                    fsteps_straight; dsimp only;
                    refine krawczyk_s3_sub2_wp hAcbSub hsub2 hExt14 hExt4 hExt5 hExt6 hExt7 hwf7
                      h848Le hw8p hw3p hwEq (fperm% hm27)
                      (fun st8 vw8 m28 hwf8 hExt8 hSub8 hm28 => ?_) (fun m28 hF => by
                        dsimp only; fbranch hb8 hk8; (· exact absurd hb8 (by decide));
                        exact hJ2 _ m28 hF)
                    dsimp only; fbranch hb8 hk8; rotate_left 1; · exact absurd hk8 (by decide)
                    have hExt48 := PoolState.Extends.trans hExt47 hExt8
                    have hExt48' := PoolState.Extends.trans hExt5
                      (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7 hExt8))
                    fsteps_straight; dsimp only
                    refine krawczyk_s3_add_wp hAcbAdd hsub2 hExt14 hExt4 hExt48' hExt8
                      hwf8 h848Le hw9p hw8p hw7p (fperm% hm28)
                      (fun st9 vw9 m29 hwf9 hExt9 hAdd9 hm29 => ?_) (fun m29 hF => by
                        dsimp only; fbranch hb9 hk9; (· exact absurd hb9 (by decide));
                        exact hJ2 _ m29 hF)
                    dsimp only; fbranch hb9 hk9; rotate_left 1; · exact absurd hk9 (by decide)
                    have hExt19 :=
                      PoolState.Extends.trans hExt13 (PoolState.Extends.trans hExt48 hExt9)
                    refine wp_join_group (fun _ m30 => ∃ vw9f : AcbVal,
                        (∀ a b : CComplex,
                          vw8.contains a → vw7c.contains b → vw9f.contains (CComplex.cAdd a b) ∨
                          (isR = true ∧ vw9f.1.contains (CComplex.cAdd a b).1 ∧ vw9f.2 =
                            .ball (RatBall.point 0))) ∧
                        (ArbCtxPtrs ctx pool st9 (scrPtr + 848#64) (scrCap - 848) ⋆ AcbSlot scrPtr ⋆
                         AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
                           AcbSlot (scrPtr + 240#64) ⋆
                         AcbAt st9 (scrPtr + 320#64) (v4r, v4i) ⋆ AcbSlot (scrPtr + 400#64) ⋆
                           AcbSlot (scrPtr + 480#64) ⋆
                         AcbSlot (scrPtr + 560#64) ⋆ AcbSlot (scrPtr + 640#64) ⋆
                           AcbAt st9 (scrPtr + 720#64) vw9f ⋆
                         region (scrPtr + 800#64) 48 ⋆ AcbSlot boxPtr ⋆
                           WithDom (FmpzPolyAtCap st9 pPtr P allocP) dP ⋆
                         AcbAt st9 ptPtr (.ball bPtR, .ball bPtI) ⋆ R) m30)
                      (fun _ _ m30 ⟨vw9f, hw9f, hm30⟩ => by
                        refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
                          (fun _ xs mJ hI => by fsteps_straight; exact hJ2 xs mJ hI)
                          (fun J3 hJ3 => ?_)
                        fsteps_straight; refine wp_call_spec hAcbCon ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨pool, scrPtr + 848#64, scrCap - 848, st9, (v4r, v4i), vw9f, _, hwf9,
                          by rw [hw4p, hw9p]; fperm hm30,
                          fun rcC st10 m31 h01C hwf10 hExt10 hConC hm31 => ?_⟩
                        rw [hw4p, hw9p] at hm31; dsimp only; fbranch hcOk hcBad; rotate_left 1
                        · exact hJ3 (0#64, ()) m31
                            (krawczyk_s3_finish_bad hwf10 hExt19 hExt10 h848Le
                              (fperm% hm31))
                        have hrc1 : rcC = 1#64 := by
                          rcases h01C with h | h; exact absurd h hcOk; exact h
                        fsteps_straight
                        refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨st10, vw9f, _, hwf10, by
                          rw [hw9p]; fperm hm31, fun m32 hm32 => ?_⟩
                        rw [hw9p] at hm32; fsteps_straight
                        exact hJ3 (1#64, ()) m32 (krawczyk_s3_finish_ok hwf10 hExt19 hExt10 h848Le
                          (krawczyk_cert_finish_wrap hPnorm hPlen2 hrPos (fun hR => by
                            simp [mIm, hR])
                            hEval1 hDeriv2 hw2_nz (fun u v hu hv hnz _ => hDiv3 u v hu hv hnz)
                            hv4r hv5r hv45i hD6 hw6_nz hDiv7 hSub7 hMul7 hSub8 hw9f (hConC hrc1))
                          (by have h := q_acbAt_to_slot_sep (fperm% hm32 :
                                (AcbAt st10 (scrPtr + 720#64) vw9f ⋆ _) m32); fperm h)))
                      (fun J9 hJ9 => ?_)
                    fbranch hreNz hreZ; rotate_left 1
                    · exact hJ9 () m29 ⟨vw9, fun a b ha hb => Or.inl (hAdd9 a b ha hb), fperm% hm29⟩
                    · have hisR1 : isR = true := by
                        by_cases hR : bPtI.mid = 0 ∧ bPtI.rad = 0
                        · exact decide_eq_true hR
                        · exfalso; simp [AcbVal.isReal, ArbVal.isExactZero, hR] at hreNz
                      have hw9u := q_acbAt_unpack
                        (fperm% hm29 : (AcbAt st9 (scrPtr + 720#64) vw9 ⋆ _) m29)
                      fsteps_straight; refine wp_call_spec hArbZero ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨st9, _, hwf9, q_arbAt_to_slot_sep
                        (by rw [hw90]; fperm hw9u :
                          (ArbAt st9 (w + 9 * 80 + 40) vw9.2 ⋆ _) m29),
                        fun m30 hm30 => by
                          rw [hw90] at hm30
                          have hw9P := q_acbAt_pack (fperm% hm30 :
                            (ArbAt st9 (scrPtr + 720#64) vw9.1 ⋆
                             ArbAt st9 (scrPtr + 720#64 + 40#64) _ ⋆ _) m30)
                          fsteps_straight; exact hJ9 () m30 ⟨(vw9.1, .ball (RatBall.point 0)),
                            fun a b ha hb => Or.inr ⟨hisR1, (hAdd9 a b ha hb).1, rfl⟩,
                            fperm% hw9P⟩⟩)
                  (fun J45 hJ45 => ?_)
                fbranch hrNz hrZ; rotate_left 1
                · have hisR0 : isR = false := by
                    by_cases hR : bPtI.mid = 0 ∧ bPtI.rad = 0
                    · exfalso; simp [AcbVal.isReal, ArbVal.isExactZero, hR] at hrZ
                    · exact decide_eq_false hR
                  have hw4iu := q_arbSlot_unpack
                    (fperm% hm18p5 : (ArbSlot (scrPtr + 320#64 + 40#64) ⋆ _) m18)
                  have hw5iu := q_arbSlot_unpack
                    (fperm% hw4iu : (ArbSlot (scrPtr + 400#64 + 40#64) ⋆ _) m18)
                  have hne4i0i : scrPtr + 320#64 + (40 : BitVec 64) ≠ scrPtr + (40 : BitVec 64) :=
                    fun h => absurd (congrArg (· - scrPtr) h) (by
                      rw [BitVec.add_assoc, BitVec.add_comm scrPtr, BitVec.add_sub_cancel,
                        BitVec.add_comm scrPtr, BitVec.add_sub_cancel]; decide)
                  fsteps_straight; refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
                  refine ⟨st3, .finite mIm, _, hwf3, by
                    rw [hw40, hw00]; unfold ArfUnaryPre; simp only [hne4i0i, ↓reduceIte]
                    fperm hw5iu, fun m19 hm19 => ?_⟩
                  unfold ArfUnaryRest at hm19; rw [hw40, hw00] at hm19
                  simp only [hne4i0i, ↓reduceIte] at hm19
                  have s4 : scrPtr + 320#64 + (64 : BitVec 64) = scrPtr + 320#64 + 40#64 + 24#64 :=
                    by simp only [BitVec.add_assoc]; rfl
                  have s5 : scrPtr + 400#64 + (64 : BitVec 64) = scrPtr + 400#64 + 40#64 + 24#64 :=
                    by simp only [BitVec.add_assoc]; rfl
                  fsteps_straight; dsimp only; try rw [hmwEq]; rw [hw40, s4]
                  refine krawczyk_mag_set_wp hMagSet
                    (by rw [hw40, s4]; fperm hm19) (fun m20 hm20 => ?_)
                  fsteps_straight; refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
                  refine ⟨st3, _, hwf3, by rw [hw50]; fperm hm20, fun m21 hm21 => ?_⟩
                  fsteps_straight; dsimp only; try rw [hmwEq]; rw [hw50, s5]
                  refine krawczyk_mag_set_wp hMagSet
                    (by rw [hw50, s5]; fperm hm21) (fun m22 hm22 => ?_)
                  rw [hw50, s5, hw40, s4] at hm22
                  obtain ⟨v4i, v5i, hvN, hvS, hm22f⟩ := krawczyk_s2_imag_pack_finish hsub2 hExt3
                    hExt13 hrPos (m22 := m22) (fperm% hm22)
                  fsteps_straight; refine hJ45 () m22 ⟨v4i, v5i, ⟨fun hn => by simp [hisR0, hvN hn],
                    fun r hr => by
                      obtain ⟨h0, h4, h5⟩ := hvS r hr
                      exact ⟨h0, by rw [h4]; simp [mIm, hisR0], by simp [hisR0, h5]⟩⟩, hm22f⟩
                · have hisR1 : isR = true := by
                    by_cases hR : bPtI.mid = 0 ∧ bPtI.rad = 0
                    · exact decide_eq_true hR
                    · exfalso; simp [AcbVal.isReal, ArbVal.isExactZero, hR] at hrNz
                  fsteps_straight; refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                  refine ⟨st3, _, hwf3, by rw [hw40]; fperm hm18p5, fun m19 hm19 => ?_⟩
                  rw [hw40] at hm19; fsteps_straight; refine wp_call_spec hArbZero ?_;
                  dsimp only [vals, Arg.val]
                  refine ⟨st3, _, hwf3, by rw [hw50]; fperm hm19, fun m20 hm20 => ?_⟩
                  rw [hw50] at hm20; fsteps_straight
                  have hm22f :=
                    krawczyk_stage2_finish hsub2 hExt3 hExt13 (m22 := m20) (fperm% hm20)
                  exact hJ45 () m20 ⟨.ball (RatBall.point 0), .ball (RatBall.point 0),
                    ⟨fun _ => by
                      simp [hisR1], fun r hr => ⟨Rat.le_of_lt (hrPos r hr), by simp [hisR1],
                      by simp [hisR1]⟩⟩, hm22f⟩
              · subst h0; rw [hw3p, hw1p, hw2p] at hm6; dsimp only; fbranch hb3 hk3
                · exact absurd hb3 (by decide)
                · exact hJ1 (0#64, ()) m6 (krawczyk_s1_div_fail hsub2 hwf3
                    (PoolState.Extends.trans hExt12 hExt3) hExt3 h848Le (fperm% hm6))
            · subst h0; rw [hw2p, hwEq] at hm5; dsimp only; fbranch hb2 hk2
              · exact absurd hb2 (by decide)
              · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                fsep_apply [q_acbAt_to_slot_sep (p := scrPtr),
                  q_acbAt_to_slot_sep (p := scrPtr + 80#64),
                  q_acbAt_mono hExt12 (p := ptPtr)] at hm5
                exact hJ1 (0#64, ()) m5 (krawczyk_s1_fail_collapse hwf2 hExt12 h848Le (fperm% hm5))
          · subst h0; rw [hw1p, hwEq] at hm4; dsimp only; fbranch hb1 hk1
            · exact absurd hb1 (by decide)
            · exact hJ1 (0#64,
                ()) m4 (krawczyk_s1_eval_fail hwf1 hExt1 h848Le (fperm% hm4))

end

end LeanQbe.T.Examples.Flint.Proofs
