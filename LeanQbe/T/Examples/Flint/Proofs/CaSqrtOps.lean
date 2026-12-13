/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtOpsBody
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Exact Square Root Building Blocks
(`Flint/Proofs/CaSqrtOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` functions of `Flint/Src/Ca.lean` (Fns 35–40):
`ca_bi_isqrt_exact`, `ca_br_sqrt_exact`, `ca_sqrt_squarefree_int`, `ca_sqrt_pos_int`,
`ca_sqrt_rat`, and `ca_certify_sqrt_sign`.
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
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 6. `ca_sqrt_rat_wp` (Fn 39) & `ca_certify_sqrt_sign_wp` (Fn 40) -/

theorem ca_sqrt_rat_wp (Γ : Env)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSqrtPos : Γ.Has "ca_sqrt_pos_int" caSqrtPosIntFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec) :
    ∀ xs m Q X, caSqrtRatFullSpec xs m Q X → Func.wp Γ ca_sqrt_rat.body xs m Q X := by
  rintro ⟨ctx, resPtr, qPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, q, R, hst, har, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨mL, mQR, huQR, hdQR, hL, ⟨mQSub, hQSub, qnH, qdH, hQCells, hQNum, hQDen⟩, hR⟩ :=
    sep_iff.mp (by framecalc using hm : ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr) ⋆
      (fun mR => BigRatReads st mR qPtr q ∧ R mR)) m)
  have hSubQ : memSub mQSub m := memSub_trans hQSub (by rw [← huQR]; exact memSub_union_right)
  have hldQN0 : loadVal m i64 qPtr = some qnH :=
    loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
  have hldQD0 : loadVal m i64 (qPtr + 8#64) = some qdH :=
    loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
  have hQR' : CaKeepMem mQSub R mQR := ⟨hQSub, hR⟩
  have hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ CaKeepMem mQSub R) m := by
    have ht := sep_iff.mpr ⟨mL, mQR, huQR, hdQR, hL, hQR'⟩; framecalc using ht
  have hStrip : ∀ {st' : PoolState} {ar' : ArenaState} {cs' : CaCtxState} {P' : Mem 64 → Prop}
    {m' : Mem 64},
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P' ⋆ CaKeepMem mQSub R) m' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P' ⋆ R) m' := by
    intro st' ar' cs' P' m' h
    have h1 := sep_mono (P' := R) (fun _ ⟨_, hr⟩ => hr)
      (by framecalc using h : (CaKeepMem mQSub R ⋆ _) m')
    framecalc using h1
  have hLdSub : ∀ {F : Mem 64 → Prop} {m' : Mem 64},
      (CaKeepMem mQSub R ⋆ F) m' → memSub mQSub m' := fun h => by
    obtain ⟨_, _, rfl, hd, ⟨hs, _⟩, _⟩ := sep_iff.mp h; exact memSub_trans hs (memSub_union_left hd)
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
    (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaKeepMem mQSub R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
        (hStrip (by framecalc using hmF))
  dsimp only [Func.wp, ca_sqrt_rat, ca_sqrt_rat_body]
  wp_unfold; refine ⟨qnH, hldQN0, ?_⟩
  fbranch hq0 hqNz
  · have hqNum0 : q.num = 0 := (bigInt_denotes_zero_iff_so hQNum).mp hq0
    have hqZero : q = 0 := by
      have hd1 : q.den = 1 := by have h := q.reduced; rw [hqNum0] at h; simpa using h
      exact Rat.ext hqNum0 hd1
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, _, hst, har, by framecalc using hmKeep, fun ar1 m1 har1 hExt1 hm1 => ?_⟩
    dsimp only; wp_unfold
    refine (hQ 1#64 st ar1 cs (.rat 0) m1 (Or.inr rfl) (CaStep.of_arena hst har1 hExt1)).1 rfl
      trivial (caFieldScale_zero hcsWf) ?_ (hStrip (by framecalc using hm1))
    rw [hqZero, CReal.ofRat_zero, caComplexSqrt_real_nonneg (CReal.le_refl 0)]
    simp only [caDen, CReal.ofRat_zero]; congr 1; apply CComplex.ext
    · exact
        (CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
          (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])).symm
    · rfl
  have hqNumNe0 : q.num ≠ 0 := fun h => hqNz ((bigInt_denotes_zero_iff_so hQNum).mpr h)
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmKeep),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hmKeep),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmKeep),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmKeep), qnH, hldQN0, ?_⟩
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hst, hQNum, by framecalc using hSpP, ?_⟩
  dsimp only
  -- Join for `abs_n = (is_neg != 0) ? bi_neg(pool, q->num) : q->num`
  refine wp_join_state (α := BitVec 64 × PoolState) (proj := fun s => (s.1, ()))
    (fun ⟨absH, st1⟩ m1 =>
      CaPoolStep st st1 ∧ (absH = 0#64 ∨ BigInt.Denotes st1 absH (q.num.natAbs : Int)) ∧
      (BiPool.At L.poolPtr st1 ⋆ Fp st1 ⋆ CaFullSlot resPtr ⋆ CaKeepMem mQSub R) m1)
    (fun _ ⟨absH, st1⟩ m1 ⟨hPS1, hAbsRes, hm1⟩ => by
      simp only [Blocks.get]; wp_unfold
      have hm1Ctx := hReP st1 _ m1 (by framecalc using hm1)
      fbranch habs0 habsNz
      · exact hFail st1 ar cs emp m1 (CaStep.of_pool hPS1 har) (by framecalc using hm1Ctx)
      rcases hAbsRes with h0 | hDenAbs
      · exact absurd h0 habsNz
      refine
        ⟨qdH,
          loadVal_of_memSub (hLdSub (by framecalc using hm1))
            (loadVal_cell64 (by framecalc using hQCells)), ?_⟩
      refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
      refine
        ⟨st1, (q.num.natAbs : Int), (q.den : Int), _, hPS1.1, hDenAbs,
          BigInt.Denotes.mono hPS1.2 hQDen,
        by framecalc using hm1, fun ndH st2 m2 hst2 hExt2 hNdRes hm2 => ?_⟩
      dsimp only; wp_unfold
      have hPS02 : CaPoolStep st st2 := ⟨hst2, PoolState.Extends.trans hPS1.2 hExt2⟩
      have hm2Ctx := hReP st2 _ m2 (by
        have s1 :=
          sep_mono (P' := Fp st2) (fun _ h => hMoP st1 st2 _ hExt2 h)
            (by framecalc using hm2 : (Fp st1 ⋆ _) m2)
        framecalc using s1)
      fbranch hnd0 hndNz
      · exact hFail st2 ar cs emp m2 (CaStep.of_pool hPS02 har) (by framecalc using hm2Ctx)
      rcases hNdRes with h0 | hDenNd
      · exact absurd h0 hndNz
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
        (by framecalc using hm2Ctx) (fun sr ar1 m3 har1 hExt1 hm3 => ?_)
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
        (by framecalc using hm3) (fun denC ar2 m4 har2 hExt2 hm4 => ?_)
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
        (by framecalc using hm4) (fun ic ar3 m5 har3 hExt3 hm5 => ?_)
      have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
      have hStep05 : CaStep st st2 ar ar3 cs cs := CaStep.of_poly ⟨hPS02.1, hPS02.2, har3, hExt03⟩
      have hFail5 : Q (0#64, ()) m5 := hFail st2 ar3 cs _ m5 hStep05 (by framecalc using hm5)
      fbranch h1 h1Nz; · exact hFail5
      fbranch h2 h2Nz; · exact hFail5
      fbranch h3 h3Nz; · exact hFail5
      simp only
        [show sr ≠ 0#64 from h1Nz, show denC ≠ 0#64 from h2Nz, show ic ≠ 0#64 from h3Nz, ↓reduceIte]
          at hm5
      have hm5Sl : (CaCtxFullAt L ctx st2 ar3 cs ⋆ CaFullSlot sr ⋆ CaFullSlot denC ⋆ CaFullSlot ic ⋆
          CaFullSlot resPtr ⋆ CaKeepMem mQSub R) m5 := by
        have s1 :=
          sep_mono (P' := CaFullSlot sr) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using hm5 : (region sr 144 ⋆ _) m5)
        have s2 :=
          sep_mono (P' := CaFullSlot denC) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using s1 : (region denC 144 ⋆ _) m5)
        have s3 :=
          sep_mono (P' := CaFullSlot ic) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using s2 : (region ic 144 ⋆ _) m5)
        framecalc using s3
      have hNdGe1 : 1 ≤ (q.num.natAbs : Int) * (q.den : Int) := by
        have h1 : 0 < (q.num.natAbs : Int) := by have := Int.natAbs_pos.mpr hqNumNe0; omega
        have h2 : 0 < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
        have := Int.mul_pos h1 h2; omega
      -- `ca_sqrt_pos_int(ctx, sr, nd)`
      refine wp_call_spec hSqrtPos ?_; dsimp only [vals, Arg.val]
      refine
        ⟨L, st2, ar3, cs, (q.num.natAbs : Int) * (q.den : Int), _, hPS02.1, har3, hNdGe1, hDenNd,
        by framecalc using hm5Sl, fun rcS stS arS csS srE mS hrcS hStepS => ?_⟩
      dsimp only; refine ⟨fun h1S hwfSr hscSr hDenSr hmS => ?_, fun h0S hmS => ?_⟩
      · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
        have hStep0S := CaStep.trans hStep05 hStepS
        have hcsSWf : csS.Wf L :=
          (caCtxFullAt_unpack (by framecalc using hmS : (CaCtxFullAt L ctx stS arS csS ⋆ _) mS)).1
        wp_unfold
        refine
          ⟨qdH,
            loadVal_of_memSub (hLdSub (by framecalc using hmS))
              (loadVal_cell64 (by framecalc using hQCells)), ?_⟩
        refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
        refine
          ⟨L, stS, arS, csS, (q.den : Int), _, hStep0S.1, hStep0S.2.2.1,
            BigInt.Denotes.mono hStep0S.2.1 hQDen,
          by framecalc using hmS, fun arZ mZ harZ hExtZ hmZ => ?_⟩
        dsimp only
        have hStep0Z := CaStep.trans hStep0S (CaStep.of_arena hStep0S.1 harZ hExtZ)
        have hDivPre :
          (CaCtxFullAt L ctx stS arZ csS ⋆ CaBinPre L stS csS sr sr denC srE (.rat (q.den : Rat))
            (CaFullAt stS denC (.rat (q.den : Rat)) ⋆ CaFullSlot ic ⋆ CaFullSlot resPtr ⋆
              CaKeepMem mQSub R)) mZ := by
          obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ :=
            sep_iff.mp
              (by framecalc using hmZ :
                (CaCtxFullAt L ctx stS arZ csS ⋆ (CaFullAt stS sr srE ⋆ _)) mZ)
          exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
            caFullAt_caReads_to_binPre_self (L := L) (st := stS) (cs := csS) (by framecalc using hO)
              (fun mR hR =>
                caFullAt_to_caReads (R := CaFullSlot ic ⋆ CaFullSlot resPtr ⋆ CaKeepMem mQSub R)
                  (by framecalc using hR))⟩
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stS, arZ, csS, srE, .rat (q.den : Rat), _, hStep0Z.1, hStep0Z.2.2.1,
          hwfSr, trivial, hDivPre, fun rcD stD arD csD sr1 mD hrcD hStepD => ?_⟩
        dsimp only; refine ⟨fun h1D hwfSr1 hscSr1 hDenSr1 _ _ _ hmD => ?_, fun h0D hmD => ?_⟩
        · subst h1D; fbranch hbadD _hokD; · exact absurd hbadD (by decide)
          have hStep0D := CaStep.trans hStep0Z hStepD
          have hcsDWf : csD.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmD : (CaCtxFullAt L ctx stD arD csD ⋆ _) mD)).1
          have hDenRatNe : (q.den : Rat) ≠ 0 := by intro h; have :=
                                                              Rat.natCast_inj.mp h; exact q.den_nz
                                                                this
          have hSr1Den : caDen csD.toRef sr1 = some (cSqrt (CReal.ofRat q.abs), 0) := by
            have h1 := hDenSr1 _ (q.den : Rat) hDenSr rfl hDenRatNe
            rw [h1]; congr 1
            have hdPosR : (0 : CReal) < CReal.ofRat (q.den : Rat) :=
              (cReal_ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr q.den_pos)
            have hAbsNN : (0 : CReal) ≤ CReal.ofRat ((q.num.natAbs : Int) : Rat) :=
              (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
            have hdNeC : (CReal.ofRat (q.den : Rat), (0 : CReal)) ≠ (0, 0) := fun h =>
              hdPosR.2 (congrArg Prod.fst h).symm
            rw [cComplex_cDiv_eq_iff hdNeC]
            apply CComplex.ext
            · dsimp only [CComplex.cMul]
              have hqAbs : CReal.ofRat q.abs = CReal.ofRat ((q.num.natAbs : Int) : Rat) /
                CReal.ofRat (q.den : Rat) := by
                rw [← CReal.ofRat_div]; congr 1
                have hqEq : q = (q.num : Rat) / (q.den : Rat) :=
                  by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
                have hdPosQ : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
                unfold Rat.abs; by_cases hle : 0 ≤ q
                · simp only [hle, ↓reduceIte]
                  have hnn : 0 ≤ q.num := by
                    by_cases hlt : q.num < 0
                    · exfalso
                      have h1 : (q.num : Rat) < 0 := by simpa using Rat.intCast_lt_intCast.mpr hlt
                      have h2 :=
                        Rat.mul_pos (show (0 : Rat) < -(q.num : Rat) by grind)
                          (Rat.inv_pos.mpr hdPosQ)
                      rw [hqEq, Rat.div_def] at hle; grind
                    · omega
                  rw [show (q.num.natAbs : Int) = q.num by omega]
                  exact hqEq
                · simp only [hle, ↓reduceIte]
                  have hneg : q.num < 0 := by
                    by_cases hge : 0 ≤ q.num
                    · exfalso
                      have h1 :=
                        Rat.mul_nonneg (Rat.intCast_nonneg.mpr hge)
                          (Rat.le_of_lt (Rat.inv_pos.mpr hdPosQ))
                      rw [← Rat.div_def, ← hqEq] at h1; exact hle h1
                    · omega
                  rw [show (q.num.natAbs : Int) = -q.num by omega, Rat.intCast_neg]
                  conv => lhs; rw [hqEq]
                  grind
              rw [hqAbs, cSqrt_div_pos hAbsNN hdPosR,
                show CReal.ofRat (((q.num.natAbs : Int) * (q.den : Int) : Int) : Rat) =
                  CReal.ofRat ((q.num.natAbs : Int) : Rat) * CReal.ofRat (q.den : Rat) by
                  rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast, CReal.ofRat_mul],
                cSqrt_mul_nonneg hAbsNN hdPosR.1]
              have hsdPos : cSqrt (CReal.ofRat (q.den : Rat)) ≠ 0 := fun h0 => by
                have :=
                  cSqrt_mul_self hdPosR.1; rw [h0, CReal.zero_mul] at this; exact hdPosR.2 this
              have hsqD := cSqrt_mul_self hdPosR.1
              rw [CReal.div_eq_mul_inv]; grind
            · dsimp only [CComplex.cMul]; grind
          -- Join after `if (is_neg != 0) { ca_i(ic); ca_mul(sr, sr, ic); }` -> `ca_copy_struct(res,
          -- sr)`
          refine wp_join0 (fun mC => ∃ stC arC csC sr2, CaStep st stC ar arC cs csC ∧
              CaElemWf csC sr2 ∧ caFieldScale csC (caElemFieldIdx sr2) = 1 ∧
              caDen csC.toRef sr2 = some (caComplexSqrt (CReal.ofRat q, 0)) ∧
              (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC sr sr2 ⋆ CaFullSlot ic ⋆
                CaFullSlot denC ⋆
               CaFullSlot resPtr ⋆ CaKeepMem mQSub R) mC)
            (fun _ mC ⟨stC, arC, csC, sr2, hStepC, hwf2, hsc2, hDen2, hmC⟩ => by
              simp only [Blocks.get]
              have hCpPre : (CaCtxFullAt L ctx stC arC csC ⋆ CaUnaryPre L stC csC resPtr sr sr2
                  (CaFullAt stC sr sr2 ⋆ CaFullSlot ic ⋆ CaFullSlot denC ⋆ CaKeepMem mQSub R)) mC :=
                caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmC)
                  (fun mR hR =>
                    Or.inl
                      (caFullAt_to_caReads
                        (R := CaFullSlot ic ⋆ CaFullSlot denC ⋆ CaKeepMem mQSub R)
                          (by framecalc using hR)))
              refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
              refine Or.inl ⟨L, stC, arC, csC, sr2, _, hStepC.1, hStepC.2.2.1, hwf2, hCpPre,
                fun rcC arF0 mF0 hrcC harF0 hExtF0 => ?_⟩
              dsimp only; refine ⟨fun h1C hmF0 => ?_, fun h0C hmF0 => ?_⟩
              · subst h1C; wp_unfold
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mF0)
                  (P := CaFullAt stC sr sr2 ⋆ CaFullSlot ic ⋆ CaFullSlot denC) harF0
                    (by framecalc using hmF0)
                exact (hQ 1#64 stC arF csC sr2 mF0 (Or.inr rfl)
                  (CaStep.trans hStepC
                    (CaStep.of_arena hStepC.1 harF (ArenaState.Extends.trans hExtF0 hExtF)))).1 rfl
                  hwf2 hsc2 hDen2 (hStrip (by framecalc using hmF))
              · subst h0C; wp_unfold
                exact hFail stC arF0 csC _ mF0
                  (CaStep.trans hStepC (CaStep.of_arena hStepC.1 harF0 hExtF0))
                    (by framecalc using hmF0))
            (fun Jcp hJcp => ?_)
          have hmDSl := sep_mono (P' := CaFullSlot denC) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hmD : (CaFullAt stS denC _ ⋆ _) mD)
          wp_unfold; fbranch hNegQ hPosQ
          · have hqNeg : q < 0 := by
              by_cases hlt : q.num < 0
              · have hqEq : q = (q.num : Rat) / (q.den : Rat) :=
                  by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
                rw [hqEq, Rat.div_def]
                have h1 : (q.num : Rat) < 0 := by simpa using Rat.intCast_lt_intCast.mpr hlt
                have h2 :=
                  Rat.mul_pos (show (0 : Rat) < -(q.num : Rat) by grind)
                    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr q.den_pos))
                grind
              · simp only [hlt, ↓reduceIte] at hNegQ; exact absurd rfl hNegQ
            refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stD, arD, csD, _, hStep0D.1, hStep0D.2.2.1, by framecalc using hmDSl,
              fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
            dsimp only; refine ⟨fun h1I hwfI hscI hDenI hmI => ?_, fun h0I hmI => ?_⟩
            · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
              have hStep0I := CaStep.trans hStep0D hStepI
              have hmI1 :=
                sep_mono (P' := CaFullAt stI sr sr1) (fun _ h => CaFullAt.mono hStepI.2.1 h)
                (by framecalc using hmI : (CaFullAt stD sr sr1 ⋆ _) mI)
              have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆ CaBinPre L stI csI sr sr ic sr1 icE
                  (CaFullAt stI ic icE ⋆ CaFullSlot denC ⋆ CaFullSlot resPtr ⋆ CaKeepMem mQSub R))
                    mI := by
                obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ :=
                  sep_iff.mp
                    (by framecalc using hmI1 :
                      (CaCtxFullAt L ctx stI arI csI ⋆ (CaFullAt stI sr sr1 ⋆ _)) mI)
                exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                  caFullAt_caReads_to_binPre_self (L := L) (st := stI) (cs := csI)
                    (by framecalc using hO)
                    (fun mR hR =>
                      caFullAt_to_caReads
                        (R := CaFullSlot denC ⋆ CaFullSlot resPtr ⋆ CaKeepMem mQSub R)
                          (by framecalc using hR))⟩
              have hscSrI : caFieldScale csI (caElemFieldIdx sr1) = 1 := by
                rw [caFieldScale_elem_mono hcsDWf hStepI.2.2.2.2.1 hwfSr1]; exact hscSr1 hscSr
                                                                              (caFieldScale_zero
                                                                                hcsSWf)
              refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stI, arI, csI, sr1, icE, _, hStep0I.1, hStep0I.2.2.1,
                caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfSr1, hwfI, hMulPre,
                  fun rcM stM arM csM sr2 mM hrcM hStepM => ?_⟩
              dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
              · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
                have hmM1 := sep_mono (P' := CaFullSlot ic) (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using hmM : (CaFullAt stI ic icE ⋆ _) mM)
                refine hJcp mM
                  ⟨stM, arM, csM, sr2, CaStep.trans hStep0I hStepM, hwfM, hscM hscSrI hscI, ?_, by
                      framecalc using hmM1⟩
                rw [hDenM _ _
                  (caDen_mono_ctx hcsDWf hStepI.2.2.2.2.1 hSr1Den) hDenI]
                have hqNegR : CReal.ofRat q < 0 :=
                  by simpa [CReal.ofRat_zero] using (cReal_ofRat_lt_iff q 0).mpr hqNeg
                rw [caComplexSqrt_real_neg hqNegR]
                have habsEq : q.abs = -q := by unfold Rat.abs; split <;> grind
                rw [habsEq, CReal.ofRat_neg]; congr 1; apply CComplex.ext <;> dsimp only
                                                         [CComplex.cMul] <;> grind
              · subst h0M; fbranch _hokM hbadM
                · wp_unfold; exact hFail stM arM csM _ mM (CaStep.trans hStep0I hStepM)
                               (by framecalc using hmM)
                · exact absurd rfl hbadM
            · subst h0I; fbranch _hokI hbadI
              · wp_unfold; exact hFail stI arI csI _ mI (CaStep.trans hStep0D hStepI)
                             (by framecalc using hmI)
              · exact absurd rfl hbadI
          · have hqNonneg : 0 ≤ q := by
              by_cases hlt : q.num < 0
              · simp only [hlt, ↓reduceIte] at hPosQ; exact absurd hPosQ (by decide)
              · have hqEq : q = (q.num : Rat) / (q.den : Rat) :=
                  by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
                rw [hqEq, Rat.div_def]
                exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega))
                  (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr q.den_pos)))
            refine hJcp mD
              ⟨stD, arD, csD, sr1, hStep0D, hwfSr1, hscSr1 hscSr (caFieldScale_zero hcsSWf), ?_, by
                  framecalc using hmDSl⟩
            have hqNNR : (0 : CReal) ≤ CReal.ofRat q :=
              by simpa [CReal.ofRat_zero] using (CReal.ofRat_le_iff 0 q).mpr hqNonneg
            rw [caComplexSqrt_real_nonneg hqNNR]
            have habsEq : q.abs = q := by unfold Rat.abs; split <;> grind
            rwa [habsEq] at hSr1Den
        · subst h0D; fbranch _hokD hbadD
          · wp_unfold; exact hFail stD arD csD _ mD (CaStep.trans hStep0Z hStepD)
                         (by framecalc using hmD)
          · exact absurd rfl hbadD
      · subst h0S; fbranch _hokS hbadS
        · wp_unfold; exact hFail stS arS csS _ mS (CaStep.trans hStep05 hStepS)
                       (by framecalc using hmS)
        · exact absurd rfl hbadS)
    (fun Jabs hJabs => by
      wp_unfold; fbranch hNeg hPos
      · have hqNeg : q.num < 0 := by
          by_cases hlt : q.num < 0
          · exact hlt
          · simp only [hlt, ↓reduceIte] at hNeg; exact absurd rfl hNeg
        refine ⟨qnH, hldQN0, ?_⟩
        refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
        refine
          ⟨st, q.num, _, hst, hQNum, by
              framecalc using hSpP, fun negH st1 m1 hst1 hExt1 hRes hm1 => ?_⟩
        dsimp only
        have hm1F :=
          sep_mono (P' := Fp st1) (fun _ h => hMoP st st1 _ hExt1 h)
            (by framecalc using hm1 : (Fp st ⋆ _) m1)
        refine hJabs (negH, st1) m1 ⟨⟨hst1, hExt1⟩, ?_, by framecalc using hm1F⟩
        rcases hRes with h0 | hd
        · exact Or.inl h0
        · right; rw [show (q.num.natAbs : Int) = -q.num by omega]; exact hd
      · have hqNN : 0 ≤ q.num := by
          by_cases hlt : q.num < 0
          · simp only [hlt, ↓reduceIte] at hPos; exact absurd hPos (by decide)
          · omega
        refine
          ⟨qnH, hldQN0,
            hJabs (qnH, st) m
              ⟨⟨hst, PoolState.Extends.refl st⟩, Or.inr ?_, by framecalc using hSpP⟩⟩
        rw [show (q.num.natAbs : Int) = q.num by omega]; exact hQNum)

private theorem caCert_acb_ov_pre {L : CaCtxLayout} {st : PoolState} {p1 p2 : BitVec 64}
    {v1 v2 : AcbVal} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆
      AcbAt st p1 v1 ⋆ AcbAt st p2 v2 ⋆ F) m) :
    (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆
      (fun mR => AcbReads st mR p1 v1 ∧ AcbReads st mR p2 v2 ∧
        (AcbAt st p1 v1 ⋆ AcbAt st p2 v2 ⋆ F) mR)) m := by
  obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm :
    (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆
      (AcbAt st p1 v1 ⋆ AcbAt st p2 v2 ⋆ F)) m)
  exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
    ⟨acbAt_to_reads_so (by framecalc using hO), acbAt_to_reads_so (by framecalc using hO), hO⟩⟩

private theorem caCert_mono_ov1 {L : CaCtxLayout} {ctx tb cb ncb candPtr xPtr : BitVec 64}
    {st4 st5 : PoolState} {ar4 : ArenaState} {cs3 : CaCtxState} {vt vc : AcbVal}
    {cand x : CaElemRef} {Fa : PoolState → Mem 64 → Prop} {R F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st4.Extends st5)
    (hMo : ∀ s1 s2 m0, s1.Extends s2 → Fa s1 m0 → Fa s2 m0)
    (hRe : ∀ s' R' m0, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap s' ⋆ Fa s' ⋆ R') m0 →
      (CaCtxFullAt L ctx s' ar4 cs3 ⋆ R') m0)
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st5 ⋆ Fa st4 ⋆ AcbAt st4 tb vt ⋆
      AcbAt st4 cb vc ⋆ AcbAt st4 ncb (caAcbNeg vc) ⋆ CaFullAt st4 candPtr cand ⋆
      CaReadPre L st4 cs3 xPtr x R ⋆ F) m) :
    (CaCtxFullAt L ctx st5 ar4 cs3 ⋆ AcbAt st5 tb vt ⋆ AcbAt st5 cb vc ⋆
      AcbAt st5 ncb (caAcbNeg vc) ⋆ CaFullAt st5 candPtr cand ⋆
      CaReadPre L st5 cs3 xPtr x R ⋆ F) m := by
  have s1 := sep_mono (P' := Fa st5) (fun _ h => hMo st4 st5 _ hExt h)
    (by framecalc using hm : (Fa st4 ⋆ _) m)
  have s2 := hRe st5 _ m (by framecalc using s1)
  have s3 := sep_mono (P' := AcbAt st5 tb vt) (fun _ h => AcbAt.mono hExt h)
    (by framecalc using s2 : (AcbAt st4 tb vt ⋆ _) m)
  have s4 := sep_mono (P' := AcbAt st5 cb vc) (fun _ h => AcbAt.mono hExt h)
    (by framecalc using s3 : (AcbAt st4 cb vc ⋆ _) m)
  have s5 := sep_mono (P' := AcbAt st5 ncb (caAcbNeg vc)) (fun _ h => AcbAt.mono hExt h)
    (by framecalc using s4 : (AcbAt st4 ncb (caAcbNeg vc) ⋆ _) m)
  have s6 := sep_mono (P' := CaFullAt st5 candPtr cand) (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using s5 : (CaFullAt st4 candPtr cand ⋆ _) m)
  have s7 := sep_mono (P' := CaReadPre L st5 cs3 xPtr x R)
    (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hExt (CaCtxState.Extends.refl cs3) hRd, hR⟩)
    (by framecalc using s6 : (CaReadPre L st4 cs3 xPtr x R ⋆ _) m)
  framecalc using s7

private theorem caCert_mono_ov2 {L : CaCtxLayout} {ctx tb cb ncb candPtr xPtr : BitVec 64}
    {st5 st6 : PoolState} {ar4 : ArenaState} {cs3 : CaCtxState} {vt vc : AcbVal}
    {cand x : CaElemRef} {Fa : PoolState → Mem 64 → Prop} {R F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st5.Extends st6)
    (hMo : ∀ s1 s2 m0, s1.Extends s2 → Fa s1 m0 → Fa s2 m0)
    (hRe : ∀ s' R' m0, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap s' ⋆ Fa s' ⋆ R') m0 →
      (CaCtxFullAt L ctx s' ar4 cs3 ⋆ R') m0)
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st6 ⋆ Fa st5 ⋆ AcbAt st5 tb vt ⋆
      AcbAt st5 cb vc ⋆ AcbAt st5 ncb (caAcbNeg vc) ⋆ CaFullAt st5 candPtr cand ⋆
      CaReadPre L st5 cs3 xPtr x R ⋆ F) m) :
    (CaCtxFullAt L ctx st6 ar4 cs3 ⋆ AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
      CaFullAt st6 candPtr cand ⋆ CaReadPre L st6 cs3 xPtr x R ⋆ F) m := by
  have s1 := sep_mono (P' := Fa st6) (fun _ h => hMo st5 st6 _ hExt h)
    (by framecalc using hm : (Fa st5 ⋆ _) m)
  have s2 := hRe st6 _ m (by framecalc using s1)
  have s3 := sep_mono (P' := AcbSlot tb) (fun _ h => acbAt_to_slot_so h)
    (by framecalc using s2 : (AcbAt st5 tb vt ⋆ _) m)
  have s4 := sep_mono (P' := AcbSlot cb) (fun _ h => acbAt_to_slot_so h)
    (by framecalc using s3 : (AcbAt st5 cb vc ⋆ _) m)
  have s5 := sep_mono (P' := AcbSlot ncb) (fun _ h => acbAt_to_slot_so h)
    (by framecalc using s4 : (AcbAt st5 ncb (caAcbNeg vc) ⋆ _) m)
  have s6 := sep_mono (P' := CaFullAt st6 candPtr cand) (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using s5 : (CaFullAt st5 candPtr cand ⋆ _) m)
  have s7 := sep_mono (P' := CaReadPre L st6 cs3 xPtr x R)
    (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hExt (CaCtxState.Extends.refl cs3) hRd, hR⟩)
    (by framecalc using s6 : (CaReadPre L st5 cs3 xPtr x R ⋆ _) m)
  framecalc using s7

private theorem caCert_unary_self {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs p p e F) m := by
  obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e ⋆ F)) m)
  obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hO
  exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, by
    unfold CaUnaryPre; simp only [↓reduceIte]
    exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun h => absurd rfl h, by framecalc using hR⟩⟩

private theorem caArbNeg_contains_so {v : ArbVal} {x : CReal} (h : v.contains x) :
    (caArbNeg v).contains (-x) := by
  cases v with
  | indet => trivial
  | ball b =>
    obtain ⟨hlo, hhi⟩ := h
    refine ⟨?_, ?_⟩
    · have : CReal.ofRat (-b.mid - b.rad) = -CReal.ofRat (b.mid + b.rad) := by
        rw [← CReal.ofRat_neg]; congr 1; grind
      rw [this]; grind
    · have : CReal.ofRat (-b.mid + b.rad) = -CReal.ofRat (b.mid - b.rad) := by
        rw [← CReal.ofRat_neg]; congr 1; grind
      rw [this]; grind

private theorem caAcbNeg_contains_so {v : AcbVal} {z : CComplex} (h : v.contains z) :
    (caAcbNeg v).contains (CComplex.cNeg z) :=
  ⟨caArbNeg_contains_so h.1, caArbNeg_contains_so h.2⟩

theorem ca_certify_sqrt_sign_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbSqrt : Γ.Has "acb_sqrt" CaDeps.acbSqrtSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hAcbOv : Γ.Has "acb_overlaps" acbOverlapsReadsSpec)
    (hCaNeg : Γ.Has "ca_neg" caNegFullSpec) :
    ∀ xs m Q X, caCertifySqrtSignFullSpec xs m Q X → Func.wp Γ ca_certify_sqrt_sign.body xs m Q X :=
      by
  rintro ⟨ctx, candPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, cand, x, R, hst, har, hwfC, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
    (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot candPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    obtain ⟨mL, mR0, hu, hd, hL, ⟨_, hR0⟩⟩ := sep_iff.mp
      (by framecalc using hmF :
        ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot candPtr) ⋆ CaReadPre L st' cs' xPtr x R) m')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
      (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  have hRetKeep : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
    (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (∀ z w : CComplex, caDen cs.toRef x = some z → caDen cs.toRef cand = some w →
        CComplex.cMul w w = z → caDen cs'.toRef cand = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' candPtr cand ⋆ CaReadPre L st' cs' xPtr x R)
        m' →
      Q (1#64, ()) m' := fun st' ar' cs' P m' hSt' hCert hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    obtain ⟨mL, mR0, hu, hd, hL, ⟨_, hR0⟩⟩ := sep_iff.mp
      (by framecalc using hmF :
        ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullAt st' candPtr cand) ⋆ CaReadPre L st' cs' xPtr x R)
          m')
    exact (hQ 1#64 st' arF cs' cand m' (Or.inr rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl
      (caElemWf_mono_ctx hSt'.2.2.2.2.1 hwfC)
      (fun h => by rw [caFieldScale_elem_mono hcsWf hSt'.2.2.2.2.1 hwfC]; exact h)
      (fun w hw => Or.inl (caDen_mono_ctx hcsWf hSt'.2.2.2.2.1 hw))
      hCert
      id (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  dsimp only [Func.wp, ca_certify_sqrt_sign, ca_certify_sqrt_sign_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har rfl 80#64 rfl (by decide)
    (by framecalc using hm) (fun xb ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
    (by framecalc using hm1) (fun tb ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har2 rfl 80#64 rfl (by decide)
    (by framecalc using hm2) (fun cb ar3 m3 har3 hExt3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har3 rfl 80#64 rfl (by decide)
    (by framecalc using hm3) (fun ncb ar4 m4 har4 hExt4 hm4 => ?_)
  have hExt04 :=
    ArenaState.Extends.trans hExt1
      (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4))
  have hStep04 := CaStep.of_arena (cs := cs) hst har4 hExt04
  have hFailA : Q (0#64, ()) m4 := by
    have hSl := sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
      (by framecalc using hm4 : (CaFullAt st candPtr cand ⋆ _) m4)
    exact hFail st ar4 cs _ m4 hStep04 (by framecalc using hSl)
  fbranch h1 h1Nz; · exact hFailA
  fbranch h2 h2Nz; · exact hFailA
  fbranch h3 h3Nz; · exact hFailA
  fbranch h4 h4Nz; · exact hFailA
  simp only [show xb ≠ 0#64 from h1Nz, show tb ≠ 0#64 from h2Nz, show cb ≠ 0#64 from h3Nz,
    show ncb ≠ 0#64 from h4Nz, ↓reduceIte] at hm4
  have hm4Sl : (CaCtxFullAt L ctx st ar4 cs ⋆ AcbSlot xb ⋆ AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
      CaFullAt st candPtr cand ⋆ CaReadPre L st cs xPtr x R) m4 := by
    have s1 :=
      sep_mono (P' := AcbSlot xb) (fun _ h => caTail_region80_to_acbSlot h)
        (by framecalc using hm4 : (region xb 80 ⋆ _) m4)
    have s2 :=
      sep_mono (P' := AcbSlot tb) (fun _ h => caTail_region80_to_acbSlot h)
        (by framecalc using s1 : (region tb 80 ⋆ _) m4)
    have s3 :=
      sep_mono (P' := AcbSlot cb) (fun _ h => caTail_region80_to_acbSlot h)
        (by framecalc using s2 : (region cb 80 ⋆ _) m4)
    have s4 :=
      sep_mono (P' := AcbSlot ncb) (fun _ h => caTail_region80_to_acbSlot h)
        (by framecalc using s3 : (region ncb 80 ⋆ _) m4)
    framecalc using s4
  -- Loop `while (prec <= 512)`
  let InvP : Nat × PoolState × CaCtxState → Prop := fun ⟨pr, stP, csP⟩ =>
    64 ≤ pr ∧ pr < 2 ^ 16 ∧ CaStep st stP ar ar4 cs csP
  let MemP : Nat × PoolState × CaCtxState → Mem 64 → Prop := fun ⟨_, stP, csP⟩ =>
    CaCtxFullAt L ctx stP ar4 csP ⋆ AcbSlot xb ⋆ AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
    CaFullAt stP candPtr cand ⋆ CaReadPre L stP csP xPtr x R
  refine wp_while_record (α := Nat × PoolState × CaCtxState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ()))
    (μ := fun s => 513 - s.1) InvP MemP emp
    (fun Jp hJp => by
      wp_unfold
      exact hJp (64, st, cs) m4 ⟨by decide, by decide, hStep04⟩
        (by dsimp only [MemP]; framecalc using hm4Sl))
    (fun Jp ⟨pr, stP, csP⟩ mlP ⟨hprGe, hprLt, hStepP⟩ hmlP ihP => ?_)
  have hprNat : (BitVec.ofNat 64 pr).toNat = pr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsPWf : csP.Wf L :=
    (caCtxFullAt_unpack
      (by dsimp only [MemP] at hmlP; framecalc using hmlP :
        (CaCtxFullAt L ctx stP ar4 csP ⋆ _) mlP)).1
  simp only [Blocks.get]; wp_unfold; dsimp only [MemP] at hmlP
  fbranch hprLe hprGt
  · have hprLe512 : pr ≤ 512 := by
      rw [hprNat, show (512 : BitVec 64).toNat = 512 from rfl] at hprLe; omega
    -- 1. `ca_eval_acb(ctx, xb, x, prec)`
    have hEvalXPre : (CaCtxFullAt L ctx stP ar4 csP ⋆ AcbSlot xb ⋆
        CaReadPre L stP csP xPtr x
          (AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆ CaFullAt stP candPtr cand ⋆
          CaReadPre L stP csP xPtr x R)) mlP := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmlP :
        ((CaCtxFullAt L ctx stP ar4 csP ⋆ AcbSlot xb) ⋆ (AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
          CaFullAt stP candPtr cand ⋆ CaReadPre L stP csP xPtr x R)) mlP)
      obtain ⟨mX, mOX, huX, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
        (by framecalc using hO : (CaReadPre L stP csP xPtr x R ⋆ _) mO)
      have ht : ((CaCtxFullAt L ctx stP ar4 csP ⋆ AcbSlot xb) ⋆
          CaReadPre L stP csP xPtr x
            (AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆ CaFullAt stP candPtr cand ⋆
            CaReadPre L stP csP xPtr x R)) mlP :=
        sep_iff.mpr
          ⟨mL, mO, hu, hd, hL,
            ⟨CaReadable.mono_mem (by rw [← huX]; exact memSub_union_left hdX) hRdX, hO⟩⟩
      framecalc using ht
    refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, ar4, csP, x, _, hStepP.1, har4, caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfX,
      hEvalXPre, fun rc1 st1 cs1 vx m1 hrc1 hStep1 => ?_⟩
    dsimp only; refine ⟨fun h11 hContX hm1 => ?_, fun h01 hm1 => ?_⟩
    · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
      have hStep01 := CaStep.trans hStepP hStep1
      have hm1U :
        (CaCtxFullAt L ctx st1 ar4 cs1 ⋆ AcbAt st1 xb vx ⋆ AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
          CaFullAt st1 candPtr cand ⋆ CaReadPre L st1 cs1 xPtr x R) m1 := by
        have s1 :=
          sep_mono (P' := CaFullAt st1 candPtr cand) (fun _ h => CaFullAt.mono hStep1.2.1 h)
            (by framecalc using hm1 : (CaFullAt stP candPtr cand ⋆ _) m1)
        have s2 :=
          sep_mono (P' := CaReadPre L st1 cs1 xPtr x R)
            (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hRd, hR⟩)
          (by framecalc using s1 : (CaReadPre L stP csP xPtr x R ⋆ _) m1)
        framecalc using s2
      -- 2. `acb_sqrt(ctx->arb, tb, xb, prec)`
      wp_unfold
      obtain ⟨Fa1, hSpA1, hMoA1, hReA1⟩ :=
        caCtxFullAt_split_arb (by framecalc using hm1U : (CaCtxFullAt L ctx st1 ar4 cs1 ⋆ _) m1)
      refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm1U), ?_⟩
      have hSqPre : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot tb ⋆
          (fun mR => AcbReads st1 mR xb vx ∧ (Fa1 st1 ⋆ AcbAt st1 xb vx ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
            CaFullAt st1 candPtr cand ⋆ CaReadPre L st1 cs1 xPtr x R) mR)) m1 := by
        obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hSpA1 :
          ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot tb) ⋆
           (Fa1 st1 ⋆ AcbAt st1 xb vx ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆ CaFullAt st1 candPtr cand ⋆
            CaReadPre L st1 cs1 xPtr x R)) m1)
        have hRR :
          (fun mR => AcbReads st1 mR xb vx ∧ (Fa1 st1 ⋆ AcbAt st1 xb vx ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
            CaFullAt st1 candPtr cand ⋆ CaReadPre L st1 cs1 xPtr x R) mR) mO :=
          ⟨acbAt_to_reads_so (by framecalc using hO), hO⟩
        have ht : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot tb) ⋆
            (fun mR =>
              AcbReads st1 mR xb vx ∧ (Fa1 st1 ⋆ AcbAt st1 xb vx ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
              CaFullAt st1 candPtr cand ⋆ CaReadPre L st1 cs1 xPtr x R) mR)) m1 :=
          sep_iff.mpr ⟨mL, mO, hu, hd, hL, hRR⟩
        framecalc using ht
      refine wp_call_spec hAcbSqrt ?_; dsimp only [vals, Arg.val]
      refine
        ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vx, _, hStep01.1, (fun _ h => by cases h), hSqPre,
          fun rc2 st2 vt m2 hrc2 hPS2 => ?_⟩
      dsimp only; refine ⟨fun h12 hContT hm2 => ?_, fun h02 hm2 => ?_⟩
      · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
        have hStep02 := CaStep.trans hStep01 (CaStep.of_pool hPS2 har4)
        have hm2Ctx :
          (CaCtxFullAt L ctx st2 ar4 cs1 ⋆ AcbSlot xb ⋆ AcbAt st2 tb vt ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
            CaFullAt st2 candPtr cand ⋆ CaReadPre L st2 cs1 xPtr x R) m2 := by
          have s1 :=
            sep_mono (P' := Fa1 st2) (fun _ h => hMoA1 st1 st2 _ hPS2.2 h)
              (by framecalc using hm2 : (Fa1 st1 ⋆ _) m2)
          have s2 := hReA1 st2 _ m2 (by framecalc using s1)
          have s3 :=
            sep_mono (P' := AcbSlot xb) (fun _ h => acbAt_to_slot_so h)
              (by framecalc using s2 : (AcbAt st1 xb vx ⋆ _) m2)
          have s4 :=
            sep_mono (P' := CaFullAt st2 candPtr cand) (fun _ h => CaFullAt.mono hPS2.2 h)
              (by framecalc using s3 : (CaFullAt st1 candPtr cand ⋆ _) m2)
          have s5 :=
            sep_mono (P' := CaReadPre L st2 cs1 xPtr x R)
              (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hPS2.2 (CaCtxState.Extends.refl cs1) hRd, hR⟩)
            (by framecalc using s4 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m2)
          framecalc using s5
        -- 3. `ca_eval_acb(ctx, cb, cand, prec)`
        have hEvalCPre : (CaCtxFullAt L ctx st2 ar4 cs1 ⋆ AcbSlot cb ⋆
            CaReadPre L st2 cs1 candPtr cand (AcbSlot xb ⋆ AcbAt st2 tb vt ⋆ AcbSlot ncb ⋆
              CaFullAt st2 candPtr cand ⋆ CaReadPre L st2 cs1 xPtr x R)) m2 := by
          obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm2Ctx :
            ((CaCtxFullAt L ctx st2 ar4 cs1 ⋆ AcbSlot cb) ⋆
              (AcbSlot xb ⋆ AcbAt st2 tb vt ⋆ AcbSlot ncb ⋆
              CaFullAt st2 candPtr cand ⋆ CaReadPre L st2 cs1 xPtr x R)) m2)
          have ht : ((CaCtxFullAt L ctx st2 ar4 cs1 ⋆ AcbSlot cb) ⋆
              CaReadPre L st2 cs1 candPtr cand (AcbSlot xb ⋆ AcbAt st2 tb vt ⋆ AcbSlot ncb ⋆
                CaFullAt st2 candPtr cand ⋆ CaReadPre L st2 cs1 xPtr x R)) m2 :=
            sep_iff.mpr
              ⟨mL, mO, hu, hd, hL, ⟨Or.inl (caFullAt_to_caReads (R := AcbSlot xb ⋆ AcbAt st2 tb vt ⋆
              AcbSlot ncb ⋆ CaReadPre L st2 cs1 xPtr x R) (by framecalc using hO)), hO⟩⟩
          framecalc using ht
        refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st2, ar4, cs1, cand, _, hPS2.1, har4, caElemWf_mono_ctx hStep02.2.2.2.2.1 hwfC,
          hEvalCPre, fun rc3 st3 cs3 vc m3 hrc3 hStep3 => ?_⟩
        dsimp only; refine ⟨fun h13 hContC hm3 => ?_, fun h03 hm3 => ?_⟩
        · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
          have hStep03 := CaStep.trans hStep02 hStep3
          have hm3U :
            (CaCtxFullAt L ctx st3 ar4 cs3 ⋆ AcbSlot xb ⋆ AcbAt st3 tb vt ⋆ AcbAt st3 cb vc ⋆
              AcbSlot ncb ⋆
              CaFullAt st3 candPtr cand ⋆ CaReadPre L st3 cs3 xPtr x R) m3 := by
            have s1 :=
              sep_mono (P' := AcbAt st3 tb vt) (fun _ h => AcbAt.mono hStep3.2.1 h)
                (by framecalc using hm3 : (AcbAt st2 tb vt ⋆ _) m3)
            have s2 :=
              sep_mono (P' := CaFullAt st3 candPtr cand) (fun _ h => CaFullAt.mono hStep3.2.1 h)
                (by framecalc using s1 : (CaFullAt st2 candPtr cand ⋆ _) m3)
            have s3 :=
              sep_mono (P' := CaReadPre L st3 cs3 xPtr x R)
                (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStep3.2.1 hStep3.2.2.2.2.1 hRd, hR⟩)
              (by framecalc using s2 : (CaReadPre L st2 cs1 xPtr x R ⋆ _) m3)
            framecalc using s3
          -- 4. `acb_neg(ctx->poly->pool, ncb, cb)`
          wp_unfold
          obtain ⟨Fp3, hSpP3, hMoP3, hReP3⟩ :=
            caCtxFullAt_split_pool
              (by framecalc using hm3U : (CaCtxFullAt L ctx st3 ar4 cs3 ⋆ _) m3)
          refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm3U),
            L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm3U), ?_⟩
          refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨st3, vc, _, hStep03.1, by framecalc using hSpP3, fun rc4 st4 m4 hrc4 hPS4 => ?_⟩
          dsimp only; refine ⟨fun h14 hm4 => ?_, fun h04 hm4 => ?_⟩
          · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
            have hStep04' := CaStep.trans hStep03 (CaStep.of_pool hPS4 har4)
            have hm4Ctx :
              (CaCtxFullAt L ctx st4 ar4 cs3 ⋆ AcbSlot xb ⋆ AcbAt st4 tb vt ⋆ AcbAt st4 cb vc ⋆
                AcbAt st4 ncb (caAcbNeg vc) ⋆ CaFullAt st4 candPtr cand ⋆
                  CaReadPre L st4 cs3 xPtr x R) m4 := by
              have s1 :=
                sep_mono (P' := Fp3 st4) (fun _ h => hMoP3 st3 st4 _ hPS4.2 h)
                  (by framecalc using hm4 : (Fp3 st3 ⋆ _) m4)
              have s2 := hReP3 st4 _ m4 (by framecalc using s1)
              have s3 :=
                sep_mono (P' := AcbAt st4 tb vt) (fun _ h => AcbAt.mono hPS4.2 h)
                  (by framecalc using s2 : (AcbAt st3 tb vt ⋆ _) m4)
              have s4 :=
                sep_mono (P' := CaFullAt st4 candPtr cand) (fun _ h => CaFullAt.mono hPS4.2 h)
                  (by framecalc using s3 : (CaFullAt st3 candPtr cand ⋆ _) m4)
              have s5 :=
                sep_mono (P' := CaReadPre L st4 cs3 xPtr x R)
                  (fun _ ⟨hRd, hR⟩ =>
                    ⟨CaReadable.mono hPS4.2 (CaCtxState.Extends.refl cs3) hRd, hR⟩)
                (by framecalc using s4 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m4)
              framecalc using s5
            -- 5. `ov_pos = acb_overlaps(ctx->arb, cb, tb)` & `ov_neg = acb_overlaps(ctx->arb, ncb,
            -- tb)`
            wp_unfold
            obtain ⟨Fa4, hSpA4, hMoA4, hReA4⟩ :=
              caCtxFullAt_split_arb
                (by framecalc using hm4Ctx : (CaCtxFullAt L ctx st4 ar4 cs3 ⋆ _) m4)
            refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm4Ctx), ?_⟩
            have hOv1Pre := caCert_acb_ov_pre (p1 := cb) (p2 := tb) (m := m4)
              (F := Fa4 st4 ⋆ AcbSlot xb ⋆ AcbAt st4 ncb (caAcbNeg vc) ⋆
                CaFullAt st4 candPtr cand ⋆ CaReadPre L st4 cs3 xPtr x R)
              (by framecalc using hSpA4)
            refine wp_call_spec hAcbOv ?_; dsimp only [vals, Arg.val]
            refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st4, vc, vt, _, hPS4.1, hOv1Pre,
              fun ovPos st5 m5 hrc5 hPS5 hDisjPos hm5 => ?_⟩
            dsimp only; wp_unfold
            have hStep05 := CaStep.trans hStep04' (CaStep.of_pool hPS5 har4)
            have hm5Ctx := caCert_mono_ov1 (tb := tb) (cb := cb) (ncb := ncb) (m := m5) hPS5.2
              hMoA4 hReA4 (by framecalc using hm5)
            obtain ⟨Fa5, hSpA5, hMoA5, hReA5⟩ :=
              caCtxFullAt_split_arb
                (by framecalc using hm5Ctx : (CaCtxFullAt L ctx st5 ar4 cs3 ⋆ _) m5)
            refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm5Ctx), ?_⟩
            have hOv2Pre := caCert_acb_ov_pre (p1 := ncb) (p2 := tb) (m := m5)
              (F := Fa5 st5 ⋆ AcbSlot xb ⋆ AcbAt st5 cb vc ⋆
                CaFullAt st5 candPtr cand ⋆ CaReadPre L st5 cs3 xPtr x R)
              (by framecalc using hSpA5)
            refine wp_call_spec hAcbOv ?_; dsimp only [vals, Arg.val]
            refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st5, caAcbNeg vc, vt, _, hPS5.1, hOv2Pre,
              fun ovNeg st6 m6 hrc6 hPS6 hDisjNeg hm6 => ?_⟩
            dsimp only
            have hStep06 := CaStep.trans hStep05 (CaStep.of_pool hPS6 har4)
            have hm6Ctx := caCert_mono_ov2 (tb := tb) (cb := cb) (ncb := ncb) (m := m6) hPS6.2
              hMoA5 hReA5 (by framecalc using hm6)
            -- Branch 1: `if (ov_pos != 0 && ov_neg == 0) return 1;`
            -- Branch 2: `if (ov_neg != 0 && ov_pos == 0) return ca_neg(ctx, cand, cand);`
            -- Else: `prec = prec << 1;`
            have hPrecNext : wp Γ Q X
                (.let_
                  { code := .shl i64, args := (Arg.var (BitVec.ofNat 64 pr), Arg.imm 1, ()) }
                    fun p =>
                  .jump Jp (Arg.var p.1, ())) m6 := by
              wp_unfold
              rw [show BitVec.ofNat 64 pr <<< 1 = BitVec.ofNat 64 (2 * pr) by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : pr < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 2 * pr < 2 ^ 64), Nat.shiftLeft_eq]; omega]
              exact ihP (2 * pr, st6, cs3) m6 (by omega) ⟨by omega, by omega, hStep06⟩
                (by dsimp only [MemP]; framecalc using hm6Ctx)
            refine wp_join0 (fun m0 => m0 = m6) (fun _ m0 hm0 => by
              subst m0; simp only [Blocks.get]
              refine wp_join0 (fun m0 => m0 = m6)
                (fun _ m0 hm0 => by subst m0; simp only [Blocks.get]; exact hPrecNext)
                (fun J2 hJ2 => by
                  wp_unfold; fbranch hNegNz _hNegZ
                  · fbranch hPosZ _hPosNz
                    · -- `ov_pos == 0`: `ca_neg(ctx, cand, cand)`!
                      have hNegPre := caCert_unary_self (m := m6)
                        (F := AcbSlot xb ⋆ AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb ⋆
                          CaReadPre L st6 cs3 xPtr x R) (by framecalc using hm6Ctx)
                      refine wp_call_spec hCaNeg ?_; dsimp only [vals, Arg.val]
                      refine
                        ⟨L, st6, ar4, cs3, cand, _, hStep06.1, har4,
                          caElemWf_mono_ctx hStep06.2.2.2.2.1 hwfC,
                        hNegPre, fun rcN stN arN csN candN mN hrcN hStepN => ?_⟩
                      dsimp only; refine ⟨fun h1N hwfN hscN hDenN hSpN hmN => ?_, fun h0N hmN => ?_⟩
                      · subst h1N; wp_unfold
                        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mN)
                          (P := AcbSlot xb ⋆ AcbSlot tb ⋆ AcbSlot cb ⋆ AcbSlot ncb) hStepN.2.2.1
                            (by framecalc using hmN)
                        obtain ⟨mL, mR0, hu, hd, hL, ⟨_, hR0⟩⟩ := sep_iff.mp
                          (by framecalc using hmF :
                            ((CaCtxFullAt L ctx stN arF csN ⋆ CaFullAt stN candPtr candN) ⋆
                              CaReadPre L st6 cs3 xPtr x R) mN)
                        refine (hQ 1#64 stN arF csN candN mN (Or.inr rfl)
                          (CaStep.trans (CaStep.trans hStep06 hStepN)
                            (CaStep.of_arena hStepN.1 harF hExtF))).1 rfl
                          hwfN
                            (fun h =>
                              hscN
                                (by rw
                                  [caFieldScale_elem_mono hcsWf hStep06.2.2.2.2.1 hwfC]; exact h))
                          (fun w hw =>
                            Or.inr (hDenN w (caDen_mono_ctx hcsWf hStep06.2.2.2.2.1 hw) trivial))
                          (fun z w hz hw hsq => by
                            rw [hDenN w (caDen_mono_ctx hcsWf hStep06.2.2.2.2.1 hw) trivial]
                            have hNegEq : CComplex.cNeg w = caComplexSqrt z :=
                              caCertifySqrtSign_neg hsq
                                (hContT z (hContX z (caDen_mono_ctx hcsWf hStep01.2.2.2.2.1 hz))
                                  trivial)
                                (hContC w (caDen_mono_ctx hcsWf hStep03.2.2.2.2.1 hw))
                                (hDisjPos hPosZ)
                            exact congrArg some hNegEq)
                          hSpN
                            (by have ht :=
                              sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
                      · subst h0N; wp_unfold
                        have s1 := sep_mono (P' := CaReadPre L stN csN xPtr x R)
                          (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepN.2.1 hStepN.2.2.2.2.1 hRd, hR⟩)
                          (by framecalc using hmN : (CaReadPre L st6 cs3 xPtr x R ⋆ _) mN)
                        exact hFail stN arN csN _ mN (CaStep.trans hStep06 hStepN)
                          (by framecalc using s1)
                    · exact hJ2 m6 rfl
                  · exact hJ2 m6 rfl))
              (fun J1 hJ1 => by
                wp_unfold; fbranch _hPosNz _hPosZ
                · fbranch hNegZ _hNegNz
                  · refine hRetKeep st6 ar4 cs3 _ m6 hStep06 (fun z w hz hw hsq => ?_)
                      (by framecalc using hm6Ctx)
                    have hwEq : w = caComplexSqrt z :=
                      caCertifySqrtSign_pos hsq
                        (hContT z (hContX z (caDen_mono_ctx hcsWf hStep01.2.2.2.2.1 hz)) trivial)
                        (caAcbNeg_contains_so
                          (hContC w (caDen_mono_ctx hcsWf hStep03.2.2.2.2.1 hw)))
                        (hDisjNeg hNegZ)
                    rw [← hwEq]
                    exact caDen_mono_ctx hcsWf hStep06.2.2.2.2.1 hw
                  · exact hJ1 m6 rfl
                · exact hJ1 m6 rfl)
          · subst h04; fbranch _hok4 hbad4
            · wp_unfold
              have s1 :=
                sep_mono (P' := Fp3 st4) (fun _ h => hMoP3 st3 st4 _ hPS4.2 h)
                  (by framecalc using hm4 : (Fp3 st3 ⋆ _) m4)
              have s2 := hReP3 st4 _ m4 (by framecalc using s1)
              have s3 :=
                sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using s2 : (CaFullAt st3 candPtr cand ⋆ _) m4)
              have s4 :=
                sep_mono (P' := CaReadPre L st4 cs3 xPtr x R)
                  (fun _ ⟨hRd, hR⟩ =>
                    ⟨CaReadable.mono hPS4.2 (CaCtxState.Extends.refl cs3) hRd, hR⟩)
                (by framecalc using s3 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m4)
              exact hFail st4 ar4 cs3 _ m4 (CaStep.trans hStep03 (CaStep.of_pool hPS4 har4))
                (by framecalc using s4)
            · exact absurd rfl hbad4
        · subst h03; fbranch _hok3 hbad3
          · wp_unfold
            have s1 :=
              sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hm3 : (CaFullAt st2 candPtr cand ⋆ _) m3)
            have s2 :=
              sep_mono (P' := CaReadPre L st3 cs3 xPtr x R)
                (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStep3.2.1 hStep3.2.2.2.2.1 hRd, hR⟩)
              (by framecalc using s1 : (CaReadPre L st2 cs1 xPtr x R ⋆ _) m3)
            exact hFail st3 ar4 cs3 _ m3 (CaStep.trans hStep02 hStep3) (by framecalc using s2)
          · exact absurd rfl hbad3
      · subst h02; fbranch _hok2 hbad2
        · wp_unfold
          have s1 :=
            sep_mono (P' := Fa1 st2) (fun _ h => hMoA1 st1 st2 _ hPS2.2 h)
              (by framecalc using hm2 : (Fa1 st1 ⋆ _) m2)
          have s2 := hReA1 st2 _ m2 (by framecalc using s1)
          have s3 :=
            sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using s2 : (CaFullAt st1 candPtr cand ⋆ _) m2)
          have s4 :=
            sep_mono (P' := CaReadPre L st2 cs1 xPtr x R)
              (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hPS2.2 (CaCtxState.Extends.refl cs1) hRd, hR⟩)
            (by framecalc using s3 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m2)
          exact hFail st2 ar4 cs1 _ m2 (CaStep.trans hStep01 (CaStep.of_pool hPS2 har4))
            (by framecalc using s4)
        · exact absurd rfl hbad2
    · subst h01; fbranch _hok1 hbad1
      · wp_unfold
        have s1 :=
          sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm1 : (CaFullAt stP candPtr cand ⋆ _) m1)
        have s2 :=
          sep_mono (P' := CaReadPre L st1 cs1 xPtr x R)
            (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hRd, hR⟩)
          (by framecalc using s1 : (CaReadPre L stP csP xPtr x R ⋆ _) m1)
        exact hFail st1 ar4 cs1 _ m1 (CaStep.trans hStepP hStep1) (by framecalc using s2)
      · exact absurd rfl hbad1
  · have s1 := sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
      (by framecalc using hmlP : (CaFullAt stP candPtr cand ⋆ _) mlP)
    exact hFail stP ar4 csP _ mlP hStepP (by framecalc using s1)

#assert_std3 ca_bi_isqrt_exact_wp
#assert_std3 ca_br_sqrt_exact_wp
#assert_std3 ca_sqrt_squarefree_int_wp
#assert_std3 ca_sqrt_pos_int_wp
#assert_std3 ca_sqrt_rat_wp
#assert_std3 ca_certify_sqrt_sign_wp

end

end LeanQbe.T.Examples.Flint.Proofs
