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
import LeanQbe.T.Examples.Flint.Proofs.QqbarQuadBody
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

theorem q_quad_verified_iso {P Fac Cof : FmpzPoly} {vz : AcbVal} {z0 : CComplex}
    (hFacNe : Fac ≠ []) (hMul : zPolyMul Cof Fac = P)
    (hCofNz : ∀ w : CComplex, vz.contains w → evalZPolyC Cof w ≠ (0, 0))
    (hroot : evalZPolyC P z0 = (0, 0)) (hcon : vz.contains z0)
    (huniq : ∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) :
    Fac ≠ [] ∧ evalZPolyC Fac z0 = (0, 0) ∧
    (∀ w : CComplex, vz.contains w → evalZPolyC Fac w = (0, 0) → w = z0) :=
  quad_verified_iso_body hFacNe hMul hCofNz hroot hcon huniq

theorem q_quad_zPolyIsNormal_of_last :
    ∀ (Q : FmpzPoly) (hne : Q ≠ []), Q.getLast hne ≠ 0 → zPolyIsNormal Q :=
  quad_zPolyIsNormal_of_last_body


/-! ## 2. Fn 45: `qqbar_try_even_quad_factor` -/

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
theorem qqbar_try_even_quad_factor_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hFindRat : Γ.Has "qqbar_find_exact_rat_root" qqbarFindExactRatRootSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarTryFactorSpec xs m Q X →
      Func.wp Γ qqbar_try_even_quad_factor.body xs m Q X := by
  rintro ⟨ctx, pPtr, zPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocP, dP, vz, z0, R,
     hwfSt, hwfAr, hPne, hroot, hcon, huniq, hm, hQ⟩
  dsimp only [Func.wp, qqbar_try_even_quad_factor, qqbar_try_even_quad_factor_body]
  have hReadsP := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m)
  obtain ⟨cPtr, hs, _, hPnorm, hhsLen, _, hltP, hdenP, hldC, hldLen, _, hldE⟩ := hReadsP
  have hRet1Unch : Q (1#64, ()) m :=
    (hQ 1#64 st ar allocP dP P vz m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1 rfl hPne hroot hcon huniq hm
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hlt5 hge5
  · exact hRet1Unch
  · have hPlen5 : 5 ≤ P.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (5 : BitVec 64).toNat = 5 from rfl] at hge5; omega
    refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
    fbranch hodd heven
    · exact hRet1Unch
    · have hPeven : (P.length - 1) % 2 = 0 := by
        have h1Le : (1 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        have h0 := congrArg BitVec.toNat heven
        rw [BitVec.toNat_and, BitVec.toNat_sub_of_le h1Le, BitVec.toNat_ofNat,
          show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.and_one_is_mod] at h0; exact h0
      fwhile_vars (μ := fun i => P.length + 1 - i.toNat)
        (inv := fun i m0 => m = m0 ∧ i.toNat ≤ P.length + 1)
      · rintro ⟨rfl, hiLe⟩
        wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
        fbranch hilt hige
        · have hiNat : i.toNat < P.length := by
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hilt
          have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          refine ⟨cPtr, hldC, hs[i.toNat]'(by omega), by
            rw [hi8]; exact hldE i.toNat (by omega), ?_⟩
          fbranch hnz hz
          · exact hRet1Unch
          · have h2 : (i + 2#64).toNat = i.toNat + 2 := by
              rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hBack (i + 2#64) m (by rw [h2]; omega) ⟨rfl, by rw [h2]; omega⟩
        · have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
          obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
            (by framecalc using hmEnt :
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
                _) m)
          have hwfAr0 : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
          have hldTop :=
            q_factor_flintArena_load_top (by framecalc using hu :
              (FlintArenaAt arenaPtr ar.clearRetired ⋆ _) m)
          let qlen : Nat := (P.length + 1) / 2
          have hqlenBv : (BitVec.ofNat 64 P.length + (1 : BitVec 64)) >>> (1 : Nat) =
            BitVec.ofNat 64 qlen := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.shiftRight_eq_div_pow]
          have hqlenPos : 3 ≤ qlen := by dsimp only [qlen]; omega
          have h2qlen : 2 * (qlen - 1) = P.length - 1 := by dsimp only [qlen]; omega
          refine ⟨polyPtr, loadVal_cell64 (by framecalc using hu),
            arenaPtr, loadVal_cell64 (by framecalc using hu),
            polyPtr, loadVal_cell64 (by framecalc using hu),
            poolPtr, loadVal_cell64 (by framecalc using hu),
            arbPtr, loadVal_cell64 (by framecalc using hu),
            BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 P.length, hldLen, ?_⟩
          refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
          refine ⟨ar.clearRetired, _, hwfAr0,
            by rw [hqlenBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
            by framecalc using hu, fun qpPtr ar1 m1 hwfAr1 hExtAr1 hqpRes => ?_⟩
          dsimp only
          let FailJoin :=
            QuadEvenFailJoin ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar P
              allocP dP vz R
          have hFailRel : ∀ mF, FailJoin mF → storeOk mF i64 (arenaPtr + 8#64) ∧
              Q (0#64, ()) (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
            fun mF ⟨arF, dDead, hwfF, hbuf, hcap, htop, hcov, hmF⟩ =>
              quad_even_fail0_release hQ hwfSt hwfAr hwfF hbuf hcap htop hcov hmF
          rcases hqpRes with ⟨rfl, hCons1, hm1⟩ | ⟨hqpEq, hqpNe, har1Eq, wsQ, hwsQLen, hm1⟩
          · refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
            refine ⟨ar1, _, hwfAr1, by decide, by
              framecalc using hm1, fun facPtr ar2 m2 hwfAr2 hExtAr2 hfacRes => ?_⟩
            dsimp only
            refine wp_join_group (fun _ mF => FailJoin mF) (fun _ _ mF h => by
              wp_unfold; exact hFailRel mF h)
              (fun Jf0 hJf0 => ?_)
            fbranch h0 hnz
            · rcases hfacRes with ⟨_, hCons2, hm2⟩ | ⟨hfacEq, _, har2Eq, wsF, hwsFLen, hm2⟩
              · exact hJf0 () m2
                  (quad_even_fail_emp hcap58 hscrPos hscrFit hwfAr2 hExtAr1 hExtAr2 hCons1 hCons2
                    (by framecalc using hm2))
              · have h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3 :=
                  by decide
                rw [h3Sz] at har2Eq hwsFLen hm2
                exact hJf0 () m2
                  (quad_even_fail_f3 hcap58 hscrPos hscrFit hwfAr2 hExtAr1 hExtAr2 hfacEq har2Eq
                    hCons1 (by framecalc using hm2))
            · exact absurd rfl hnz
          · have hqSz :
              (if (BitVec.ofNat 64 qlen).toNat = 0 then 1 else (BitVec.ofNat 64 qlen).toNat) =
                qlen := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
            rw [hqlenBv, hqSz] at har1Eq hwsQLen hm1
            refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
            refine ⟨ar1, _, hwfAr1, by decide, by
              framecalc using hm1, fun facPtr ar2 m2 hwfAr2 hExtAr2 hfacRes => ?_⟩
            dsimp only
            refine wp_join_group (fun _ mF => FailJoin mF) (fun _ _ mF h => by
              wp_unfold; exact hFailRel mF h)
              (fun Jf0 hJf0 => ?_)
            fbranch hqp0 hqpNz
            · exact absurd hqp0 hqpNe
            · fbranch hfac0 hfacNz
              · rcases hfacRes with ⟨_, hCons2, hm2⟩ | ⟨_, hne, _⟩
                · exact hJf0 () m2
                    (quad_even_fail_q hcap58 hscrPos hscrFit hwfAr2 hExtAr1 hExtAr2 hqpEq har1Eq
                      hCons2 (by framecalc using hm2))
                · exact absurd hfac0 hne
              · rcases hfacRes with ⟨h0, _⟩ | ⟨hfacEq, hfacNe, har2Eq, wsF, hwsFLen, hm2⟩
                · exact absurd h0 hfacNz
                · have h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) =
                    3 := by decide
                  rw [h3Sz] at har2Eq hwsFLen hm2
                  let dQ := inRange qpPtr (24 + 8 * qlen)
                  let dF := inRange facPtr (24 + 8 * 3)
                  have hcov2 :=
                    quad_even_cov2 (qpPtr := qpPtr) (facPtr :=
                      facPtr) hwfAr2 hqpEq har1Eq hfacEq har2Eq
                  obtain ⟨qBuf, _, hqLt, hdomQ, hqFlat⟩ := q_fmpzPolyBufAt_withDom_unpack
                    (by framecalc using hm2 : (WithDom (FmpzPolyBufAt qpPtr 0 wsQ) dQ ⋆ _) m2)
                  fwhile_vars (μ := fun i => qlen - i.toNat)
                    (inv := fun i mL =>
                      ∃ (wsL : List (BitVec 64)) (valsL : List Int),
                        wsL.length = qlen ∧ valsL.length = i.toNat ∧ i.toNat ≤ qlen ∧
                        BigIntListDenotes st (wsL.take i.toNat) valsL ∧
                        (∀ k, k < i.toNat → valsL.getD k 0 = P.getD (2 * k) 0) ∧
                        (cell64 qpPtr qBuf ⋆ cell64 (qpPtr + 8#64) 0#64 ⋆
                         cell64 (qpPtr + 16#64) (BitVec.ofNat 64 qlen) ⋆ array64 qBuf wsL ⋆
                         WithDom (FmpzPolyBufAt facPtr 0 wsF) dF ⋆
                         FlintArenaAt arenaPtr ar2 ⋆ MemDom ar.retired ⋆
                         cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
                         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                         cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
                         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                         BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
                         WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) mL)
                  · rintro ⟨wsL, valsL, hwsLLen, hvalsLen, hiLe, hdenL, hvalsEq, hmL⟩
                    fbranch hilt hige
                    · have hiNat : i.toNat < qlen := by
                        rw [hqlenBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hilt;
                        exact hilt
                      obtain ⟨cPtrL, elem, hdenElem, hldQ, hldCL, hpiLoad, hokS, hi8, mS⟩ :=
                        quad_even_copy_load_args (P := P) (qlen := qlen) (i := i) (mL := mL)
                          (by dsimp only [qlen]; omega) hiNat (by omega) hwsLLen
                            (by framecalc using hmL)
                      wp_unfold;
                      refine ⟨qBuf, hldQ, cPtrL, hldCL, elem, hpiLoad, by rw [hi8]; exact hokS, ?_⟩
                      have hpk :=
                        quad_even_copy_step_pack (by omega) hwsLLen hvalsLen hiNat
                          (by omega) hdenElem hdenL hvalsEq
                      rw [hi8]
                      exact hBack (i + 1#64) _ (by rw [hpk.1]; omega)
                        ⟨_, _, hpk.2.1, hpk.2.2.1, by omega, hpk.2.2.2.1, hpk.2.2.2.2, by
                          framecalc using mS⟩
                    · have hiEq : i.toNat = qlen := by
                        rw [hqlenBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hige; omega
                      have hvalsLenQ : valsL.length = qlen := by omega
                      have hdenLQ : BigIntListDenotes st (wsL.take qlen) valsL := by
                        simpa [hiEq] using hdenL
                      have hvalsEqQ : ∀ k, k < qlen → valsL.getD k 0 = P.getD (2 * k) 0 := by
                        simpa [hiEq] using hvalsEq
                      have hdomQ' : ∀ k, dQ k ↔ inRange qpPtr 24 k ∨ inRange qBuf (8 * qlen) k := by
                        intro k; rw [← hwsQLen]; exact hdomQ k
                      obtain ⟨hokL, cQ, hldCQ, hqElemLoad, hQdenLast, hQpack⟩ :=
                        quad_even_qpack_step (qlen := qlen) (mL := mL) (by dsimp only [qlen]; omega)
                          hqlenPos h2qlen hPne hPnorm hwsLLen hvalsLenQ hdenLQ hvalsEqQ hdomQ'
                            (by framecalc using hmL)
                      wp_unfold; rw [hqlenBv]
                      refine ⟨hokL, cQ, hldCQ, wsL[qlen - 1]'(by omega), hqElemLoad, ?_⟩
                      refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
                      refine ⟨st, valsL[qlen - 1]'(by omega), _, hwfSt, hQdenLast, by
                        framecalc using hQpack, ?_⟩
                      dsimp only; wp_unfold
                      fjoin_vars (inv := fun wpV mW =>
                        storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen) = mW)
                      · rintro rfl
                        have hctxQ :=
                          qqbarCtxPtrs_pack (m :=
                            storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen))
                          hcap58 hscrPos hscrFit (by framecalc using hQpack)
                        obtain ⟨_, _, _, huQ⟩ := qqbarCtxPtrs_unpack
                          (by framecalc using hctxQ :
                            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar2 scrPtr scrCap ⋆
                              _)
                            (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)))
                        wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using huQ),
                          BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using huQ), ?_⟩
                        let RedInv :=
                          QuadEvenRedInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr
                            scrCap st ar ar2 P allocP dP dQ dF vz z0 R
                        obtain ⟨htopMod, hSavedEq⟩ := quad_even_top_eqs hwfAr hExtAr1 hExtAr2
                        have h80Al :
                          (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) +
                            7) / 8) * 8 = 80 := by decide
                        have h16Al :
                          (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) +
                            7) / 8) * 8 = 16 := by decide
                        have hcov2' : ∀ k, ((dQ k ∨ dF k) ∨ ar2.retired k) ↔
                            inRange (ar2.bufPtr + BitVec.ofNat 64 (BitVec.ofNat 64 ar.top).toNat)
                              (ar2.top - (BitVec.ofNat 64 ar.top).toNat) k := by
                          intro k; rw [htopMod, hExtAr2.1.trans hExtAr1.1]; exact hcov2 k
                        have hFin := fun (redJ : BitVec 64) (mJ : Mem 64) (hI : RedInv redJ mJ) =>
                          quad_even_finish_red hQ hcap58 hscrPos hscrFit hwfAr hwfAr2 hExtAr1
                            hExtAr2
                            hPne hroot hcon huniq hcov2 hI
                        refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                        refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by
                          framecalc using huQ, fun z2Ptr m3 hz2Res => ?_⟩
                        dsimp only
                        rcases hz2Res with ⟨rfl, hm3⟩ | ⟨hz2Eq, hz2Ne, h80Le, hm3⟩
                        · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by
                            framecalc using hm3, fun rPtr m4 hrRes => ?_⟩
                          dsimp only; fjoin_vars (inv := fun redJ mJ => RedInv redJ mJ)
                          · intro hI; obtain ⟨hok1, hok2, hR0, hR1⟩ := hFin _ _ hI
                            wp_unfold; refine ⟨hok1, hok2, ?_⟩
                            fbranch hredNz hredZ
                            · have hred1 : redJ = 1#64 := by
                                rcases hI with ⟨_, _, _, h01, _⟩; rcases h01 with h | h;
                                exact absurd h hredNz; exact h
                              exact quad_even_commit_wp hCommit hQ hwfAr0 hwfAr2 htopMod
                                (Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1) hwfAr.2.2.1 hSavedEq hcon
                                  hcov2' hred1 hR1
                            · exact hR0 hredZ
                          · fbranch h0 hnz
                            · exact absurd rfl h0
                            · rcases hrRes with ⟨_, hm4⟩ | ⟨_, _, h16Le, hm4⟩
                              · exact hJ 0#64 m4 (quad_even_r_fail_0 (used :=
                                  0) hcap58 (by simpa using hscrPos)
                                  (by simpa using hscrFit) hwfSt (Nat.zero_le _) (by
                                  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
                                    Nat.sub_zero, region_zero]; framecalc using hm4))
                              · rw [h16Al] at h16Le hm4;
                                have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
                                exact hJ 0#64 m4
                                  (quad_even_r_fail_0 hs1.1 hs1.2.1 hs1.2.2 hwfSt h16Le
                                    (by framecalc using hm4))
                        · rw [h80Al] at h80Le hm3;
                          have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
                          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, _, hs1.1, hs1.2.1, hs1.2.2,
                            by framecalc using hm3, fun rPtr m4 hrRes => ?_⟩
                          dsimp only; fjoin_vars (inv := fun redJ mJ => RedInv redJ mJ)
                          · intro hI; obtain ⟨hok1, hok2, hR0, hR1⟩ := hFin _ _ hI
                            wp_unfold; refine ⟨hok1, hok2, ?_⟩
                            fbranch hredNz hredZ
                            · have hred1 : redJ = 1#64 := by
                                rcases hI with ⟨_, _, _, h01, _⟩; rcases h01 with h | h;
                                exact absurd h hredNz; exact h
                              exact quad_even_commit_wp hCommit hQ hwfAr0 hwfAr2 htopMod
                                (Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1) hwfAr.2.2.1 hSavedEq hcon
                                  hcov2' hred1 hR1
                            · exact hR0 hredZ
                          · fbranch hz2Nz hz2Z
                            · fbranch hrNz hrZ
                              · rcases hrRes with ⟨h0, _⟩ | ⟨hrEq, _, h16Le, hm4⟩
                                · exact absurd h0 hrNz
                                · rw [h16Al] at h16Le hm4; have h96Le : 96 ≤ scrCap := by omega
                                  have hs2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h96Le
                                  rw [show scrPtr + 80#64 + 16#64 = scrPtr + 96#64 by
                                    rw [BitVec.add_assoc]; rfl,
                                      show scrCap - 80 - 16 = scrCap - 96 by omega] at hm4
                                  have hz2Slot :=
                                    sep_mono (P' := AcbSlot scrPtr) (fun _ h =>
                                      q_region80_to_acbSlot h)
                                    (by framecalc using hm4 : (region scrPtr 80 ⋆ _) m4)
                                  have hrSlot :=
                                    sep_mono (P' := BigRat.Slot (scrPtr + 80#64)) (fun _ h =>
                                      q_region16_to_bigRatSlot h)
                                    (by framecalc using hz2Slot :
                                      (region (scrPtr + 80#64) 16 ⋆ _) m4)
                                  refine wp_call_spec
                                    ((((hAcbMul.of_le Spec.le_or_right).of_le
                                      Spec.le_or_right).of_le Spec.le_or_right).of_le
                                        Spec.le_or_left) ?_
                                  dsimp only [vals, Arg.val]
                                  refine ⟨poolPtr, scrPtr + 96#64, scrCap - 96, st, vz, _, rfl,
                                    hwfSt,
                                    hs2.1, hs2.2.1, hs2.2.2, by
                                      rw [hz2Eq]; unfold AcbCtxPtrs; framecalc using hrSlot,
                                    fun rcM st1 vz2 m5 _ hwf1 hExt1 =>
                                      ⟨fun h1 _ hm5 => ?_, fun h0 hm5 => ?_⟩⟩
                                  · subst h1; rw [hz2Eq] at hm5; dsimp only; fbranch hmOk hmBad
                                    · have hz2u :=
                                        q_acbAt_unpack (by framecalc using hm5 :
                                          (AcbAt st1 scrPtr vz2 ⋆ _) m5)
                                      wp_unfold; refine wp_call_spec hArbCon0 ?_;
                                      dsimp only [vals, Arg.val]
                                      refine ⟨st1, vz2.2, _, hwf1,
                                        q_arbReads_of_arbAt (by rw [hz2Eq]; framecalc using hz2u),
                                        by unfold AcbCtxPtrs at hz2u; framecalc using hz2u,
                                          fun rcZ _ _ => ?_⟩
                                      dsimp only; fbranch hz2z hz2nz
                                      · have hm5q :=
                                          sep_mono (P' :=
                                            WithDom (FmpzPolyAtCap st1 qpPtr valsL qlen) dQ)
                                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
                                          (by framecalc using hz2u :
                                            (WithDom (FmpzPolyAtCap st qpPtr valsL qlen) dQ ⋆ _) m5)
                                        have ha5 :=
                                          acbCtxPtrs_to_arbCtx (m := m5) hs2.1 hs2.2.1 hs2.2.2
                                          (by framecalc using hm5q :
                                            (AcbCtxPtrs arbPtr poolPtr st1 _ _ ⋆ _) m5)
                                        refine wp_call_spec hFindRat ?_; dsimp only [vals, Arg.val]
                                        refine ⟨poolPtr, scrPtr + 96#64, scrCap - 96, st1, valsL,
                                          qlen, dQ, vz2.1, _,
                                          hwf1, by omega, by rw [hrEq, hz2Eq]; framecalc using ha5,
                                          fun rcF st2 qR m6 _ hwf2 hExt2 =>
                                            ⟨fun h1' _ hm6 => ?_, fun h0' hm6 => ?_⟩⟩
                                        · subst h1'; rw [hrEq, hz2Eq] at hm6; dsimp only;
                                          fbranch hfOk hfBad
                                          · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                                            obtain ⟨rnH, _, hrnDen, _, hrC6⟩ :=
                                              q_factor_bigRatAt_unpack
                                              (by framecalc using hm6 :
                                                (BigRat.AtRat st2 (scrPtr + 80#64) qR ⋆ _) m6)
                                            have hctx6 :=
                                              q_factor_qqbarCtx_of_arbCtx (m :=
                                                m6) (by framecalc using hm6)
                                            obtain ⟨_, _, _, hu6⟩ := qqbarCtxPtrs_unpack
                                              (by framecalc using hctx6 :
                                                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr
                                                  st2 ar2 _ _ ⋆ _) m6)
                                            wp_unfold;
                                            refine ⟨rnH, by
                                              rw [hrEq];
                                              exact loadVal_cell64 (by framecalc using hrC6), ?_⟩
                                            refine wp_call_spec hBiNeg ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨st2, qR.num, _, hwf2, hrnDen, by
                                              framecalc using hu6,
                                              fun nnum st3 m7 hwf3 hExt3 hNegRes hm7 => ?_⟩
                                            dsimp only;
                                            have hExt13 := PoolState.Extends.trans hExt12 hExt3
                                            refine wp_join_group (fun xs mF => RedInv xs.1 mF)
                                              (fun _ xs mF hI => by
                                                wp_unfold; exact hJ xs.1 mF hI) (fun Jnb hJnb => ?_)
                                            fbranch hnNz hnZ
                                            · rcases hNegRes with h0'' | hDenNeg
                                              · exact absurd h0'' hnNz
                                              · have hctx7 :=
                                                  qqbarCtxPtrs_pack (m :=
                                                    m7) hs2.1 hs2.2.1 hs2.2.2
                                                      (by framecalc using hm7)
                                                obtain ⟨fBuf, rnH7, rdH7, hld0, hok0, hld1, hok1,
                                                  hld2, hldRd, hok2, hokL, hmS3⟩ :=
                                                  quad_even_fpack (m7 :=
                                                    m7) hExt1 hExt2 hExt3 hwsFLen hDenNeg
                                                      (by framecalc using hctx7)
                                                wp_unfold
                                                refine ⟨fBuf, hld0, hok0, fBuf, hld1, hok1, fBuf,
                                                  hld2, rdH7,
                                                  by rw [hrEq]; exact hldRd, hok2, hokL, ?_⟩
                                                exact quad_even_verdiv_wp hVerDiv hwf3 hwfAr2 hExt1
                                                  hExt2 hExt3 h96Le
                                                  hroot hcon huniq (by framecalc using hmS3)
                                                  (fun rcV m8 hI => hJnb (rcV, ()) m8 hI)
                                            · exact hJnb (0#64,
                                                ()) m7
                                                  (quad_even_bineg_fail hs2 hwf3 hExt1 hExt2 hExt3
                                                    h96Le
                                                (by unfold AcbCtxPtrs; framecalc using hm7))
                                          · exact absurd hfBad (by decide)
                                        · subst h0'; rw [hrEq, hz2Eq] at hm6; dsimp only;
                                          fbranch hfOk hfBad
                                          · exact absurd hfOk (by decide)
                                          · exact hJ 0#64 m6
                                              (quad_even_findrat_fail hwf2 hExt1 hExt2 h96Le
                                                (by framecalc using hm6))
                                      · exact hJ 0#64 m5
                                          (quad_even_con0_fail hs2 hwf1 hExt1 h96Le
                                            (by framecalc using hm5))
                                    · exact absurd hmBad (by decide)
                                  · subst h0; rw [hz2Eq] at hm5; dsimp only; fbranch hmOk hmBad
                                    · exact absurd hmOk (by decide)
                                    · exact hJ 0#64 m5
                                        (quad_even_mul_fail hs2 hwf1 hExt1 h96Le
                                          (by framecalc using hm5))
                              · rcases hrRes with ⟨_, hm4⟩ | ⟨_, hne, _⟩
                                · exact hJ 0#64 m4
                                    (quad_even_r_fail_0 hs1.1 hs1.2.1 hs1.2.2 hwfSt h80Le
                                      (by framecalc using hm4))
                                · exact absurd hrZ hne
                            · exact absurd hz2Z hz2Ne
                      · wp_unfold; fbranch hltDef hgeDef
                        · exact hJ 128#64
                            (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)) rfl
                        · exact hJ _ (storeMem mL i64 (qpPtr + 8#64) (BitVec.ofNat 64 qlen)) rfl
                  · wp_unfold; exact hJ 0#64 m2 ⟨wsQ, [], hwsQLen, rfl, Nat.zero_le _, trivial,
                      fun _ hk => absurd hk (Nat.not_lt_zero _), by framecalc using hqFlat⟩
      · wp_unfold; exact hJ 1#64 m ⟨rfl, by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega⟩


/-! ## 3. Fn 46: `qqbar_try_complex_quad_factor` -/

private theorem quad_complex_commit_join_wp {Γ : Env}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr : BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {Q : Post [i64]} {X :
      XPost}
    (hQ : QuadTryPost ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr scrPtr scrCap st ar dP z0 R Q)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap <
      2 ^ 64)
    (hwfAr : ar.Wf) (hwfAr0 : ar.clearRetired.Wf) (hwfAr1 : ar1.Wf) (hExtAr1 :
      ar.clearRetired.Extends ar1)
    (hPne : P ≠ []) (hroot : evalZPolyC P z0 = (0, 0)) (hcon : vz.contains z0)
    (huniq : ∀ w, vz.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (redJ : BitVec 64) (mJ : Mem 64)
    (hI :
      QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st ar
        ar1 P allocP dP vz z0 R redJ mJ) :
    storeOk mJ i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64) ∧
    (redJ ≠ 0#64 → wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs :=
      [i64]) "qqbar_poly_commit"
      (Arg.var ctx, Arg.var pPtr, Arg.var facPtr, Arg.var (BitVec.ofNat 64 ar.top), ())
      fun rc => Expr.ret (Arg.var rc.fst, ()))
      (storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap))) ∧
    (redJ = 0#64 →
      storeOk
        (storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
          (BitVec.ofNat 64 scrCap)) i64 (arenaPtr + 8#64) ∧
      Q (1#64,
        ())
          (storeMem
            (storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
              (BitVec.ofNat 64 scrCap)) i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))) := by
  obtain ⟨hok1, hok2, hR0, hR1⟩ :=
    quad_complex_redc_exit hQ hcap58 hscrPos hscrFit hwfAr hwfAr1 hExtAr1 hPne hroot hcon huniq hI
  refine ⟨hok1, hok2, fun hredNz => ?_, hR0⟩
  have hred1 : redJ = 1#64 := by rcases hI with ⟨_, _, _, _, h01, _⟩; exact h01.resolve_left hredNz
  obtain ⟨htopMod, hSavedEq⟩ := quad_complex_top_eqs hwfAr hExtAr1
  exact quad_complex_commit_wp hCommit hQ hwfAr0 hwfAr1 htopMod hExtAr1.2.2.1 hwfAr.2.2.1 hExtAr1.1
    hSavedEq hcon hred1 hR1

private theorem quad_complex_unpack_m1
    {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr : BitVec 64}
    {scrCap allocP : Nat} {st : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz : AcbVal} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hfacRes : (facPtr = 0#64 ∧
        ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar1 ⋆ (cell64 ctx polyPtr ⋆ (cell64 (ctx + 8#64) arbPtr ⋆
          (cell64 polyPtr poolPtr ⋆ (cell64 (polyPtr + 8#64) arenaPtr ⋆ (cell64 arbPtr poolPtr ⋆
          (cell64 (arbPtr + 8#64) scrPtr ⋆ (cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
          (BiPool.At poolPtr st ⋆ (region scrPtr scrCap ⋆ (MemDom ar.retired ⋆
          (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ (AcbAt st zPtr vz ⋆ R))))))))))))) m1) ∨
      (facPtr = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top ∧ facPtr ≠ 0#64 ∧
        ar1 =
          ar.clearRetired.bump (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat)) ∧
        ∃ ws : List (BitVec 64), ws.length =
          (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) ∧
          (FlintArenaAt arenaPtr ar1 ⋆
            WithDom (FmpzPolyBufAt facPtr 0 ws)
              (inRange facPtr (24 +
                8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat))) ⋆
            (cell64 ctx polyPtr ⋆ (cell64 (ctx + 8#64) arbPtr ⋆ (cell64 polyPtr poolPtr ⋆
            (cell64 (polyPtr + 8#64) arenaPtr ⋆ (cell64 arbPtr poolPtr ⋆
            (cell64 (arbPtr + 8#64) scrPtr ⋆ (cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
            (BiPool.At poolPtr st ⋆ (region scrPtr scrCap ⋆ (MemDom ar.retired ⋆
            (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ (AcbAt st zPtr vz ⋆ R))))))))))))) m1)) :
    loadVal m1 i64 (arbPtr + 8#64) = some scrPtr ∧
    loadVal m1 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) ∧
    ((facPtr = 0#64 ∧ ar.clearRetired.Conserves ar1 (fun _ => False) (fun _ => False)) ∨
      (facPtr = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ facPtr ≠ 0#64 ∧
        ar1 =
          ar.clearRetired.bump (24 +
            8 * (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat)))) ∧
    (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      QuadFacSlot facPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
        cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m1 :=
        by
  have h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3 := by decide
  refine ⟨by rcases hfacRes with ⟨_, _, h⟩ | ⟨_, _, _, _, _,
    h⟩ <;> exact loadVal_cell64 (by framecalc using h),
    by rcases hfacRes with ⟨_, _, h⟩ | ⟨_, _, _, _, _,
      h⟩ <;> exact loadVal_cell64 (by framecalc using h),
    ?_, ?_⟩
  · rcases hfacRes with ⟨h0, hc, _⟩ | ⟨h1, h2, h3, _⟩; exact Or.inl ⟨h0, hc⟩;
    exact Or.inr ⟨h1, h2, h3⟩
  · rcases hfacRes with ⟨h0, _, h⟩ | ⟨_, hne, _, wsF, hwsFL, h⟩
    · have : (QuadFacSlot facPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆
            R) m1 := by
        unfold QuadFacSlot; simp only [h0, ↓reduceIte]; framecalc using h
      framecalc using this
    · rw [h3Sz] at hwsFL h
      have hl := sep_mono (P' := QuadFacSlot facPtr)
        (fun _ hx => by unfold QuadFacSlot; simp only [hne, ↓reduceIte]; exact ⟨wsF, hwsFL, hx⟩)
        (by framecalc using h :
          (WithDom (FmpzPolyBufAt facPtr 0 wsF) (inRange facPtr (24 + 8 * 3)) ⋆ _) m1)
      framecalc using hl

private def QuadComplexPpFrame (ctx polyPtr arbPtr poolPtr pPtr zPtr scrPtr s0H s1H : BitVec 64)
    (scrCap allocP : Nat) (st8 : PoolState) (ar : ArenaState) (P : FmpzPoly) (dP : BitVec 64 → Prop)
    (vz : AcbVal) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
  cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
  cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
  region (scrPtr + 256#64) (scrCap - 256) ⋆ MemDom ar.retired ⋆
  ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
  ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
  ArbSlot (scrPtr + 200#64) ⋆ cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
  WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ AcbAt st8 zPtr vz ⋆ R

private theorem quad_complex_s3_norm {ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr :
  BitVec 64}
    {scrCap allocP : Nat} {st8 : PoolState} {ar ar1 : ArenaState} {P : FmpzPoly}
    {dP dF : BitVec 64 → Prop} {vz : AcbVal} {k1 k0 lcV : Int}
    {s0H s1H nbH lcH fBuf : BitVec 64} {R : Mem 64 → Prop} {m13 : Mem 64}
    (hmS3 : (WithDom (FmpzPolyAtCap st8 facPtr [k1, -k0, lcV] 3) dF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + 256#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 256)) ⋆
      BiPool.At poolPtr st8 ⋆ region (scrPtr + 256#64) (scrCap - 256) ⋆
      FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ ArbSlot (scrPtr + 200#64) ⋆
      cell64 (scrPtr + 240#64) s0H ⋆ cell64 (scrPtr + 248#64) s1H ⋆
      WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ AcbAt st8 zPtr vz ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m13
          i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H)
          i64 (fBuf + BitVec.ofNat 64 (8 * 1)) nbH)
          i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH)
          i64 (facPtr + 8#64) 3#64)) :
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
      WithDom (FmpzPolyAtCap st8 pPtr P allocP) dP ⋆ AcbAt st8 zPtr vz ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m13
          i64 (fBuf + 0 * 8) s1H)
          i64 (fBuf + 1 * 8) nbH)
          i64 (fBuf + 2 * 8) lcH)
          i64 (facPtr + 8) 3) := by
  rw [show storeMem (storeMem (storeMem (storeMem m13
      i64 (fBuf + BitVec.ofNat 64 (8 * 0)) s1H)
      i64 (fBuf + BitVec.ofNat 64 (8 * 1)) nbH)
      i64 (fBuf + BitVec.ofNat 64 (8 * 2)) lcH)
      i64 (facPtr + 8#64) 3#64 =
    storeMem (storeMem (storeMem (storeMem m13
      i64 (fBuf + 0 * 8) s1H)
      i64 (fBuf + 1 * 8) nbH)
      i64 (fBuf + 2 * 8) lcH)
      i64 (facPtr + 8) 3 from rfl] at hmS3
  exact hmS3

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
theorem qqbar_try_complex_quad_factor_wp (Γ : Env)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hArbSqr : Γ.Has "arb_sqr" arbSqrFullSpec)
    (hArbAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hArbUniqZ : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzFullSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarTryFactorSpec xs m Q X →
      Func.wp Γ qqbar_try_complex_quad_factor.body xs m Q X := by
  rintro ⟨ctx, pPtr, zPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocP, dP, vz, z0, R,
     hwfSt, hwfAr, hPne, hroot, hcon, huniq, hm, hQ⟩
  dsimp only [Func.wp, qqbar_try_complex_quad_factor, qqbar_try_complex_quad_factor_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hReadsP := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hu : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m)
  obtain ⟨cPtr, hs, _, hPnorm, hhsLen, _, hltP, hdenP, hldC, hldLen, _, hldE⟩ := hReadsP
  have hRet1Unch : Q (1#64, ()) m :=
    (hQ 1#64 st ar allocP dP P vz m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1 rfl hPne hroot hcon huniq hm
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hu),
    poolPtr, loadVal_cell64 (by framecalc using hu),
    arbPtr, loadVal_cell64 (by framecalc using hu),
    BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hlt4 hge4
  · exact hRet1Unch
  · have hPlen4 : 4 ≤ P.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (4 : BitVec 64).toNat = 4 from rfl] at hge4; omega
    have hzu := q_acbAt_unpack (by framecalc using hu : (AcbAt st zPtr vz ⋆ _) m)
    refine wp_call_spec hArbCon0 ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.2, _, hwfSt, q_arbReads_of_arbAt (by framecalc using hzu),
      by framecalc using hzu, fun rc0 _ _ => ?_⟩
    dsimp only; fbranch hhas0 hno0
    · exact hRet1Unch
    · let lcH := hs[P.length - 1]'(by omega)
      let lcV := P[P.length - 1]'(by omega)
      obtain ⟨hlcLoad, hlcDen, hlcNz⟩ :=
        quad_complex_read_lc hPlen4 (by omega) hPnorm hPne hhsLen hdenP
        (fun i _ hih => hldE i hih)
      wp_unfold; refine ⟨cPtr, hldC, BitVec.ofNat 64 P.length, hldLen, lcH, hlcLoad, ?_⟩
      refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
      refine ⟨st, lcV, _, hwfSt, hlcDen, by framecalc using hu, ?_⟩
      dsimp only; wp_unfold
      fjoin_vars (inv := fun wpV mW => m = mW)
      · rintro rfl
        have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
        obtain ⟨_, _, _, huE⟩ := qqbarCtxPtrs_unpack
          (by framecalc using hmEnt :
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
              _) m)
        have hwfAr0 : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
        have hldTop :=
          q_factor_flintArena_load_top (by framecalc using huE :
            (FlintArenaAt arenaPtr ar.clearRetired ⋆ _) m)
        wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using huE),
          arenaPtr, loadVal_cell64 (by framecalc using huE), BitVec.ofNat 64 ar.top, hldTop, ?_⟩
        refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
        refine ⟨ar.clearRetired, _, hwfAr0, by decide, by
          framecalc using huE, fun facPtr ar1 m1 hwfAr1 hExtAr1 hfacRes => ?_⟩
        dsimp only; wp_unfold
        obtain ⟨hldScr1, hldCap1, hFacRes0, hm1u⟩ := quad_complex_unpack_m1 hfacRes
        refine ⟨scrPtr, hldScr1, BitVec.ofNat 64 scrCap, hldCap1, ?_⟩
        let RedCInv :=
          QuadComplexRedCInv ctx polyPtr arbPtr poolPtr arenaPtr pPtr zPtr facPtr scrPtr scrCap st
            ar ar1 P allocP dP vz z0 R
        have h240Al :
          (((if (6 * 40 : BitVec 64).toNat = 0 then 8 else (6 * 40 : BitVec 64).toNat) +
            7) / 8) * 8 = 240 := by decide
        have h16Al :
          (((if (2 * 8 : BitVec 64).toNat = 0 then 8 else (2 * 8 : BitVec 64).toNat) + 7) / 8) * 8 =
            16 := by decide
        have h3Sz : (if (3 : BitVec 64).toNat = 0 then 1 else (3 : BitVec 64).toNat) = 3 := by
          decide
        have hFacDead :=
          fun {R' : Mem 64 → Prop} {m' : Mem 64} (hm' : (QuadFacSlot facPtr ⋆ R') m') =>
          quad_complex_fac_dead h3Sz hFacRes0 hm'
        refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by
          framecalc using hm1u, fun awPtr m2 hawRes => ?_⟩
        dsimp only; wp_unfold
        rcases hawRes with ⟨rfl, hm2⟩ | ⟨hawEq, hawNe, h240Le, hm2⟩
        · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by
            framecalc using hm2, fun slPtr m3 hslRes => ?_⟩
          dsimp only; fjoin_vars (inv := fun redJ mJ => RedCInv redJ mJ)
          · intro hI;
            obtain ⟨hok1, hok2, hR1, hR0⟩ := quad_complex_commit_join_wp (Γ := Γ) (Q := Q) (X := X)
              hCommit hQ hcap58 hscrPos hscrFit hwfAr hwfAr0 hwfAr1 hExtAr1 hPne hroot hcon huniq _
                _ hI
            wp_unfold; refine ⟨hok1, hok2, ?_⟩
            fbranch hredNz hredZ
            · exact hR1 hredNz
            · exact hR0 hredZ
          · have hMkRed0 : RedCInv 0#64 m3 :=
              quad_complex_sl_fail_none hcap58 hscrPos hscrFit hwfSt h3Sz h16Al hFacRes0 (by
                rcases hslRes with ⟨h1, hm3⟩ | ⟨h1, h2, h3, hm3⟩
                · exact Or.inl ⟨h1, by framecalc using hm3⟩
                · exact Or.inr ⟨h1, h2, h3, by framecalc using hm3⟩)
            fbranch hfNz hfZ
            · fbranch h0 hnz
              · exact absurd rfl h0
              · exact hJ 0#64 m3 hMkRed0
            · exact hJ 0#64 m3 hMkRed0
        · rw [h240Al] at h240Le hm2; have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h240Le
          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr + 240#64, scrCap - 240, _, hs1.1, hs1.2.1, hs1.2.2,
            by framecalc using hm2, fun slPtr m3 hslRes => ?_⟩
          dsimp only; fjoin_vars (inv := fun redJ mJ => RedCInv redJ mJ)
          · intro hI;
            obtain ⟨hok1, hok2, hR1, hR0⟩ := quad_complex_commit_join_wp (Γ := Γ) (Q := Q) (X := X)
              hCommit hQ hcap58 hscrPos hscrFit hwfAr hwfAr0 hwfAr1 hExtAr1 hPne hroot hcon huniq _
                _ hI
            wp_unfold; refine ⟨hok1, hok2, ?_⟩
            fbranch hredNz hredZ
            · exact hR1 hredNz
            · exact hR0 hredZ
          · fbranch hfNz hfZ
            · rcases hfacRes with ⟨h0, _⟩ | ⟨hfacEq, hfacNe, har1Eq, _, _, _⟩
              · exact absurd h0 hfNz
              · rw [h3Sz] at har1Eq
                let dF := inRange facPtr (24 + 8 * 3)
                have hcovF : ∀ k, (dF k ∨ ar1.retired k) ↔
                  inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k := by
                  intro k; dsimp only [dF]; rw [har1Eq, hfacEq];
                  simp only [ArenaState.bump, ArenaState.clearRetired, or_false,
                    Nat.add_sub_cancel_left]
                fbranch hawNz hawZ
                · fbranch hslNz hslZ
                  · rcases hslRes with ⟨h0, _⟩ | ⟨hslEq, _, h16Le, hm3⟩
                    · exact absurd h0 hslNz
                    · rw [h16Al] at h16Le hm3; have h256Le : 256 ≤ scrCap := by omega
                      have hs2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h256Le
                      rw [show scrPtr + 240#64 + 16#64 = scrPtr + 256#64 by
                        rw [BitVec.add_assoc]; rfl,
                          show scrCap - 240 - 16 = scrCap - 256 by omega] at hm3
                      obtain ⟨w0, w1, wsF, hwsFLen, hm3z⟩ := quad_complex_unpack256 (m3 := m3)
                        (R' :=
                          FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
                            cell64 (ctx + 8#64) arbPtr ⋆
                          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                            MemDom ar.retired ⋆
                          WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R)
                        hfacNe hs2 (by framecalc using hm3)
                      obtain ⟨ha1, ha2, ha3, ha4, ha5, hsl1⟩ := quad_arb6_ptrs hawEq hslEq
                      obtain ⟨_, _, ha3', ha4', ha5', _⟩ := quad_arb6_ptrs (aw := scrPtr) rfl hslEq
                      refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
                      refine ⟨st, lcV, _, hwfSt, hlcDen, by
                        rw [hawEq]; framecalc using hm3z, fun m4 hm4 => ?_⟩
                      rw [hawEq] at hm4; dsimp only; fbranch hsz1 hsz0
                      · wp_unfold; rw [ha1]
                        refine quad_complex_arb_sqr_wp hArbSqr hwfSt (by framecalc using hm4)
                          (fun st1 va1 m5 hwf1 hExt1 hm5 => ?_) (fun st1 m5 hwf1 hExt1 hm5 => ?_)
                        · dsimp only; fbranch hs1Ok hs1Bad
                          · have hm5z2 := sep_mono (P' := ArbAt st1 (zPtr + 40#64) vz.2)
                              (fun _ h => q_arbAt_mono hExt1 h)
                              (by framecalc using hm5 : (ArbAt st (zPtr + 40#64) vz.2 ⋆ _) m5)
                            wp_unfold; rw [ha2]
                            refine quad_complex_arb_sqr_wp hArbSqr hwf1 (by framecalc using hm5z2)
                              (fun st2 va2 m6 hwf2 hExt2 hm6 => ?_) (fun st2 m6 hwf2 hExt2 hm6 =>
                                ?_)
                            · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                              dsimp only; fbranch hs2Ok hs2Bad
                              · have hm6a1 := sep_mono (P' := ArbAt st2 (scrPtr + 40#64) va1)
                                  (fun _ h => q_arbAt_mono hExt2 h)
                                  (by framecalc using hm6 : (ArbAt st1 (scrPtr + 40#64) va1 ⋆ _) m6)
                                wp_unfold; rw [ha3, ha1, ha2]
                                refine quad_complex_arb_add_wp hArbAdd hwf2
                                  (by framecalc using hm6a1)
                                  (fun st3 va3 m7 hwf3 hExt3 hm7 =>
                                    ?_) (fun st3 m7 hwf3 hExt3 hm7 => ?_)
                                · have hExt13 := PoolState.Extends.trans hExt12 hExt3
                                  dsimp only; fbranch haOk haBad
                                  · have hm7z1 := quad_complex_pre_mul1 hExt13 hExt2 hExt3
                                      (by framecalc using hm7 :
                                        (ArbAt st scrPtr (.ball (RatBall.point (lcV : Rat))) ⋆
                                          ArbAt st1 zPtr vz.1 ⋆ _) m7)
                                    wp_unfold; rw [ha4, hawEq]
                                    refine quad_complex_arb_mul_wp hArbMul hwf3
                                      (by framecalc using hm7z1)
                                      (fun st4 va4 m8 hwf4 hExt4 hm8 =>
                                        ?_) (fun st4 m8 hwf4 hExt4 hm8 => ?_)
                                    · have hExt14 := PoolState.Extends.trans hExt13 hExt4
                                      dsimp only; fbranch hm4Ok hm4Bad
                                      · have hm8a3 :=
                                          sep_mono (P' := ArbAt st4 (scrPtr + 120#64) va3)
                                          (fun _ h => q_arbAt_mono hExt4 h)
                                          (by framecalc using hm8 :
                                            (ArbAt st3 (scrPtr + 120#64) va3 ⋆ _) m8)
                                        wp_unfold; rw [ha5', ha3']
                                        refine quad_complex_arb_mul_wp hArbMul hwf4
                                          (by framecalc using hm8a3)
                                          (fun st5 va5 m9 hwf5 hExt5 hm9 =>
                                            ?_) (fun st5 m9 hwf5 hExt5 hm9 => ?_)
                                        · have hExt15 := PoolState.Extends.trans hExt14 hExt5
                                          dsimp only; fbranch hm5Ok hm5Bad
                                          · have hm9a4 := quad_complex_pre_mul2exp (m9 := m9) hExt5
                                              (by framecalc using hm9 :
                                                (ArbAt st5 scrPtr
                                                  (.ball (RatBall.point (lcV : Rat))) ⋆
                                                ArbAt st5 (scrPtr + 120#64) va3 ⋆
                                                  ArbAt st4 (scrPtr + 160#64) va4 ⋆
                                                ArbAt st3 (scrPtr + 40#64) va1 ⋆
                                                  ArbAt st3 (scrPtr + 80#64) va2 ⋆
                                                ArbAt st5 (scrPtr + 200#64) va5 ⋆ _) m9)
                                            wp_unfold; refine wp_call_spec hArbMul2 ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨st5, va4, _, hwf5, by
                                              rw [ha4']; unfold ArbUnaryPre; simp only [↓reduceIte];
                                              framecalc using hm9a4,
                                              fun va4' m10 _ _ _ hm10 => ?_⟩
                                            unfold ArbUnaryRest at hm10; rw [ha4'] at hm10;
                                            simp only [↓reduceIte] at hm10
                                            refine wp_join_group (fun xs mF => RedCInv xs.1 mF)
                                              (fun _ xs mF hI => by
                                                wp_unfold; exact hJ xs.1 mF hI) (fun Jq hJq => ?_)
                                            wp_unfold; refine wp_call_spec hArbUniqZ ?_;
                                            dsimp only [vals, Arg.val]
                                            refine ⟨poolPtr, scrPtr + 256#64, w0, st5, scrCap - 256,
                                              va4', _, hwf5,
                                              by rw [hslEq, ha4']; framecalc using hm10,
                                              fun rcU0 s0H st6 m11 h01U0 hwf6 hExt6 hUniq0 hm11 =>
                                                ?_⟩
                                            rw [hslEq, ha4'] at hm11; dsimp only;
                                            fbranch hu0Ok hu0Bad
                                            · have hrcU0 : rcU0 = 1#64 := by
                                                rcases h01U0 with h | h; exact absurd h hu0Ok;
                                                exact h
                                              obtain ⟨k0, hk0Den, _, _⟩ := hUniq0 hrcU0
                                              have hExt16 := PoolState.Extends.trans hExt15 hExt6
                                              have hm11a5 :=
                                                sep_mono (P' := ArbAt st6 (scrPtr + 200#64) va5)
                                                (fun _ h => q_arbAt_mono hExt6 h)
                                                (by framecalc using hm11 :
                                                  (ArbAt st5 (scrPtr + 200#64) va5 ⋆ _) m11)
                                              wp_unfold; refine wp_call_spec hArbUniqZ ?_;
                                              dsimp only [vals, Arg.val]
                                              refine ⟨poolPtr, scrPtr + 256#64, w1, st6,
                                                scrCap - 256, va5, _, hwf6,
                                                by rw [hsl1, ha5']; framecalc using hm11a5,
                                                fun rcU1 s1H st7 m12 h01U1 hwf7 hExt7 hUniq1 hm12 =>
                                                  ?_⟩
                                              rw [hsl1, ha5'] at hm12; dsimp only;
                                              fbranch hu1Ok hu1Bad
                                              · have hrcU1 : rcU1 = 1#64 := by
                                                  rcases h01U1 with h | h; exact absurd h hu1Ok;
                                                  exact h
                                                obtain ⟨k1, hk1Den, _, _⟩ := hUniq1 hrcU1
                                                have hExt17 := PoolState.Extends.trans hExt16 hExt7
                                                obtain ⟨hldS0, hm12a⟩ :=
                                                  quad_complex_pre_bineg (ctx := ctx) (polyPtr :=
                                                    polyPtr)
                                                  (arbPtr := arbPtr) (poolPtr :=
                                                    poolPtr) (arenaPtr := arenaPtr)
                                                  (pPtr := pPtr) (zPtr := zPtr) (facPtr :=
                                                    facPtr) (scrPtr := scrPtr)
                                                  (scrCap := scrCap) (allocP := allocP) (st :=
                                                    st) (st2 := st2)
                                                  (st3 := st3) (st4 := st4) (st5 := st5) (st6 :=
                                                    st6) (st7 := st7)
                                                  (ar := ar) (ar1 := ar1) (P := P) (dP := dP) (dF :=
                                                    dF) (vz := vz)
                                                  (s0H := s0H) (s1H := s1H) (wsF := wsF) (va4' :=
                                                    va4') (va5 := va5)
                                                  (m12 := m12) (R := R)
                                                  hExt16 hExt3 hExt4 hExt5 hExt6 hExt7
                                                    (by framecalc using hm12)
                                                wp_unfold;
                                                refine ⟨s0H, by
                                                  rw [hslEq, show (0 : BitVec 64) * 8 = 0#64 by
                                                    decide, BitVec.add_zero]; exact hldS0, ?_⟩
                                                refine wp_call_spec hBiNeg ?_;
                                                dsimp only [vals, Arg.val]
                                                refine ⟨st7, k0, _, hwf7,
                                                  BigInt.Denotes.mono hExt7 hk0Den,
                                                  by unfold AcbCtxPtrs at hm12a; framecalc using
                                                    hm12a,
                                                  fun nbH st8 m13 hwf8 hExt8 hNegRes hm13 => ?_⟩
                                                dsimp only;
                                                have hExt18 := PoolState.Extends.trans hExt17 hExt8
                                                refine wp_join_group (fun xs mF => RedCInv xs.1 mF)
                                                  (fun _ xs mF hI => by
                                                    wp_unfold;
                                                    exact hJq xs mF hI) (fun Jnb hJnb => ?_)
                                                fbranch hnbNz hnbZ
                                                · rcases hNegRes with h0' | hDenNb
                                                  · exact absurd h0' hnbNz
                                                  · obtain ⟨fBuf, hldF0, hldS1, hok0, hldF1, hok1,
                                                      hldF2, hok2, hokL, hldCtx, hmS3⟩ :=
                                                      quad_complex_fpack (m13 := m13) (P :=
                                                        P) (lcV := lcV) (lcNz := hlcNz) (s0H :=
                                                          s0H) (R := R)
                                                        hExt8 hExt18 hwsFLen hk1Den hDenNb hlcDen
                                                        (by unfold AcbCtxPtrs; framecalc using hm13)
                                                    wp_unfold
                                                    refine ⟨fBuf, hldF0, s1H,
                                                      by rw [hslEq,
                                                        show (1 : BitVec 64) * 8 = 8#64 by
                                                          decide, show scrPtr + 240#64 + 8#64 =
                                                            scrPtr + 248#64 by
                                                              rw [BitVec.add_assoc]; rfl];
                                                              exact hldS1,
                                                      hok0, fBuf, hldF1, hok1, fBuf, hldF2, hok2,
                                                        hokL, ?_⟩
                                                    refine wp_join_group (fun xs mF =>
                                                      RedCInv xs.1 mF)
                                                      (fun _ xs mF hI => by
                                                        wp_unfold;
                                                        exact hJnb xs mF hI) (fun Jpp hJpp => ?_)
                                                    wp_unfold; refine ⟨polyPtr, hldCtx, ?_⟩
                                                    refine wp_call_spec hPrimPart ?_;
                                                    dsimp only [vals, Arg.val]
                                                    refine ⟨poolPtr, arenaPtr, st8, ar1,
                                                      [k1, -k0, lcV], 3, 3, dF, dF,
                                                      QuadComplexPpFrame ctx polyPtr arbPtr poolPtr
                                                        pPtr zPtr scrPtr s0H s1H
                                                        scrCap allocP st8 ar P dP vz R,
                                                      hwf8, hwfAr1, by
                                                        have hmS3' := quad_complex_s3_norm hmS3
                                                        unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre
                                                          QuadComplexPpFrame
                                                        simp only [↓reduceIte]
                                                        framecalc using hmS3',
                                                      fun rcP st9 arP allocP' dF' m14 _ hwf9 hExt9 _
                                                        _ _ hNoReP =>
                                                        ⟨fun h1P hm14 => ?_, fun h0P hm14 => ?_⟩⟩
                                                    · subst h1P; dsimp only; fbranch hppOk hppBad
                                                      · have hExt19 :=
                                                          PoolState.Extends.trans hExt18 hExt9
                                                        have hctx14 :=
                                                          quad_complex_primpart_ok (m14 :=
                                                            m14) (st8 := st8) (ar := ar) (R :=
                                                              R) hs2 hExt9
                                                          (fun _ =>
                                                            ⟨(hNoReP (by simp)).1,
                                                              (hNoReP (by simp)).2.2,
                                                                (hNoReP (by simp)).2.1⟩)
                                                          (by
                                                            unfold QuadComplexPpFrame at hm14
                                                            framecalc using hm14)
                                                        refine wp_call_spec hVerDiv ?_;
                                                        dsimp only [vals, Arg.val]
                                                        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
                                                          scrPtr + 256#64, scrCap - 256, st9, ar1,
                                                          P, zPolyPrimitivePart [k1, -k0,
                                                            lcV], allocP, 3, dP, dF, vz, _,
                                                          hwf9, hwfAr1, by framecalc using hctx14,
                                                          fun rcV st10 m15 h01V hwf10 hExt10 hVerSnd
                                                            hm15 => ?_⟩
                                                        exact hJpp (rcV,
                                                          ()) m15
                                                            (quad_complex_verdiv_done h01V hwf10
                                                              hExt19 hExt10 h256Le
                                                          hroot hcon huniq hcovF hVerSnd
                                                            (by framecalc using hm15))
                                                      · exact absurd hppBad (by decide)
                                                    · subst h0P; dsimp only; fbranch hppOk hppBad
                                                      · exact absurd hppOk (by decide)
                                                      · exact hJpp (0#64,
                                                          ()) m14
                                                            (quad_complex_primpart_fail (m14 :=
                                                              m14) (st8 := st8) (ar := ar) (R := R)
                                                          hs2 hwf9 hExt18 hExt9 h256Le hcovF
                                                          (fun _ =>
                                                            ⟨(hNoReP (by simp)).1,
                                                              (hNoReP (by simp)).2.2,
                                                                (hNoReP (by simp)).2.1⟩)
                                                          (by
                                                            unfold QuadComplexPpFrame at hm14
                                                            framecalc using hm14))
                                                · exact hJnb (0#64,
                                                    ()) m13 (quad_complex_fail_nb (m13 := m13) (R :=
                                                      R) hs2 hwf8 hExt17 hExt8 h256Le hcovF
                                                    (by unfold AcbCtxPtrs; framecalc using hm13))
                                              · exact hJq (0#64,
                                                  ()) m12
                                                    (quad_complex_fail_s7 hwf7 hExt16 hExt3 hExt4
                                                      hExt5 hExt6 hExt7 h256Le hcovF
                                                        (by framecalc using hm12))
                                            · exact hJq (0#64,
                                                ()) m11
                                                  (quad_complex_fail_s6 hwf6 hExt15 hExt3 hExt4
                                                    hExt5 hExt6 h256Le hcovF
                                                      (by framecalc using hm11))
                                          · exact absurd hm5Bad (by decide)
                                        · dsimp only; fbranch hm5Ok hm5Bad
                                          · exact absurd hm5Ok (by decide)
                                          · exact hJ 0#64 m9
                                              (quad_complex_fail_s5 hwf5 hExt1 hExt2 hExt3 hExt4
                                                hExt5 h256Le hcovF (by framecalc using hm9))
                                      · exact absurd hm4Bad (by decide)
                                    · dsimp only; fbranch hm4Ok hm4Bad
                                      · exact absurd hm4Ok (by decide)
                                      · exact hJ 0#64 m8
                                          (quad_complex_fail_s4 hwf4 hExt1 hExt2 hExt3 hExt4 h256Le
                                            hcovF (by framecalc using hm8))
                                  · exact absurd haBad (by decide)
                                · dsimp only; fbranch haOk haBad
                                  · exact absurd haOk (by decide)
                                  · exact hJ 0#64 m7
                                      (quad_complex_fail_s3 hwf3 hExt1 hExt2 hExt3 h256Le hcovF
                                        (by framecalc using hm7))
                              · exact absurd hs2Bad (by decide)
                            · dsimp only; fbranch hs2Ok hs2Bad
                              · exact absurd hs2Ok (by decide)
                              · exact hJ 0#64 m6
                                  (quad_complex_fail_s2 hwf2 hExt1 hExt2 h256Le hcovF
                                    (by framecalc using hm6))
                          · exact absurd hs1Bad (by decide)
                        · dsimp only; fbranch hs1Ok hs1Bad
                          · exact absurd hs1Ok (by decide)
                          · exact hJ 0#64 m5
                              (quad_complex_fail_s1 hwf1 hExt1 h256Le hcovF
                                (by framecalc using hm5))
                      · exact absurd hsz0 (by decide)
                  · rcases hslRes with ⟨_, hm3⟩ | ⟨_, hne, _⟩
                    · refine hJ 0#64 m3
                        (quad_complex_sl_fail_pack hs1.1 hs1.2.1 hs1.2.2 hwfSt h240Le ?_)
                      obtain ⟨dDead, hcov, hmd⟩ :=
                        hFacDead (m' := m3) (by framecalc using hm3 : (QuadFacSlot facPtr ⋆ _) m3)
                      exact ⟨dDead, hcov, by framecalc using hmd⟩
                    · exact absurd hslZ hne
                · exact absurd hawZ hawNe
            · exact hJ 0#64 m3
                (quad_complex_sl_fail_240 hcap58 hscrPos hscrFit h240Le hwfSt h3Sz h16Al hFacRes0
                  (by
                rcases hslRes with ⟨h1, hm3⟩ | ⟨h1, h2, h3, hm3⟩
                · exact Or.inl ⟨h1, by framecalc using hm3⟩
                · exact Or.inr ⟨h1, h2, h3, by framecalc using hm3⟩))
      · wp_unfold; fbranch hltDef hgeDef
        · exact hJ 128#64 m rfl
        · exact hJ _ m rfl

end

end LeanQbe.T.Examples.Flint.Proofs
