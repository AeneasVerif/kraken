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
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRefine
public import LeanQbe.T.Examples.Flint.Proofs.QqbarSqfreeHelpers
import LeanQbe.T.Examples.Flint.Proofs.QqbarSqfreeBody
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
# FrameCalc WP Proof for FLINT `qqbar_select_sqfree_factor` (Fn `41`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `41` of `Flint/Src/Qqbar.lean`:
* Fn `41`: `qqbar_select_sqfree_factor` (Musser squarefree decomposition + root-factor selection,
  aliasing-safe `out = p` or disjoint, full `QqbarIsoAt` unique-root preservation).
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

set_option maxRecDepth 2048 in
set_option maxHeartbeats 700000 in
theorem qqbar_select_sqfree_factor_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosurePresZSpec) :
    ∀ xs m Q X, qqbarSelectSqfreeFactorSpec xs m Q X →
      Func.wp Γ qqbar_select_sqfree_factor.body xs m Q X := by
  rintro ⟨ctx, outPtr, zPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocOut, allocP, dOut, dP,
     vz, z0, R, hwfSt, hwfAr, hPne, hPrt, hCn, hUn, hm, hQ⟩
  dsimp only [Func.wp, qqbar_select_sqfree_factor, qqbar_select_sqfree_factor_body]
  let pAlloc := if outPtr = pPtr then allocOut else allocP
  let dP' := if outPtr = pPtr then dOut else dP
  have hmP := sq_outRest_extract
    (by framecalc using hm : (FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆ _) m)
  obtain ⟨hPnorm, hPleA, hAlt58, hldLenP⟩ :=
    q_sq_poly_info (by framecalc using hmP : (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) m)
  have hPlen2 : 2 ≤ P.length := sq_nonconst_of_root hPnorm hPne hPrt
  have hPlenLt : P.length < 2 ^ 58 := Nat.lt_of_le_of_lt hPleA hAlt58
  have hlenBV : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h24mul : (BitVec.ofNat 64 P.length * (24 : BitVec 64)).toNat = 24 * P.length := by
    rw [BitVec.toNat_mul, hlenBV, show (24 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have h24al : (((if (BitVec.ofNat 64 P.length * (24 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 P.length * (24 : BitVec 64)).toNat) + 7) / 8) * 8 = 24 * P.length := by
    rw [h24mul]; split <;> omega
  have hlenNZ : (if (BitVec.ofNat 64 P.length).toNat = 0 then 1
      else (BitVec.ofNat 64 P.length).toNat) = P.length := by
    rw [hlenBV]; split <;> omega
  have hmEnt := qqbarCtxPtrs_enter_frame
    (by framecalc using hmP :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hmEnt :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆ _) m)
  have hwfAr0 : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
  have hldTop := q_factor_flintArena_load_top
    (by framecalc using hu : (FlintArenaAt arenaPtr ar.clearRetired ⋆ _) m)
  let FailInv := SqFailInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr scrCap
    allocOut pAlloc st ar P dOut dP' R
  have hFailWp : ∀ mF, FailInv mF →
      storeOk mF i64 (arenaPtr + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro mF hFail
    dsimp only [FailInv, SqFailInv] at hFail
    rcases hFail with ⟨stF, arF, dFrame, hwfF, hExtF, hwfArF, hbuf, hcap, htop, hcov, hmF⟩
    have hPre := sq_outRest_repack
      (by framecalc using hmF :
        (WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP' ⋆ (SqOutRest outPtr pPtr allocOut dOut) ⋆
          _) mF)
    exact sq_release_to_Q0 hwfArF hbuf hcap htop hcov
      (fun m' hm' => (hQ 0#64 stF ar allocOut dOut vz m' (Or.inl rfl) hwfF hExtF hwfAr
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)).2 rfl hm')
      (by framecalc using hPre)
  -- Initial loads + 6× `qqbar_alloc_zp` + `fmpz_poly_arena_alloc(arena, len * 24)`
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hu),
    arenaPtr, loadVal_cell64 (by framecalc using hu),
    arbPtr, loadVal_cell64 (by framecalc using hu),
    BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 P.length, hldLenP, ?_⟩
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, hwfAr0, by rw [hlenBV]; omega, by framecalc using hu,
    fun dpPtr ar1 m1 hwfAr1 hExtAr1 hdpRes => ?_⟩
  dsimp only; obtain ⟨dDp0, hcov1, hm1⟩ := sqOptZp_of_alloc hdpRes
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, hwfAr1, by rw [hlenBV]; omega, by framecalc using hm1,
    fun gPtr ar2 m2 hwfAr2 hExtAr2 hgRes => ?_⟩
  dsimp only; obtain ⟨dG0, hcov2, hm2⟩ := sqOptZp_of_alloc hgRes
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar2, _, hwfAr2, by rw [hlenBV]; omega, by framecalc using hm2,
    fun radPtr ar3 m3 hwfAr3 hExtAr3 hradRes => ?_⟩
  dsimp only; obtain ⟨dRad0, hcov3, hm3⟩ := sqOptZp_of_alloc hradRes
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar3, _, hwfAr3, by rw [hlenBV]; omega, by framecalc using hm3,
    fun wPtr ar4 m4 hwfAr4 hExtAr4 hwRes => ?_⟩
  dsimp only; obtain ⟨dW0, hcov4, hm4⟩ := sqOptZp_of_alloc hwRes
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar4, _, hwfAr4, by rw [hlenBV]; omega, by framecalc using hm4,
    fun yPtr ar5 m5 hwfAr5 hExtAr5 hyRes => ?_⟩
  dsimp only; obtain ⟨dY0, hcov5, hm5⟩ := sqOptZp_of_alloc hyRes
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar5, _, hwfAr5, by rw [hlenBV]; omega, by framecalc using hm5,
    fun fkPtr ar6 m6 hwfAr6 hExtAr6 hfkRes => ?_⟩
  dsimp only; obtain ⟨dFk0, hcov6, hm6⟩ := sqOptZp_of_alloc hfkRes
  wp_unfold; refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar6, _, hwfAr6, by framecalc using hm6, fun facsPtr m7 hfacsRes => ?_⟩
  dsimp only
  obtain ⟨ar7, dFacs0, hwfAr7, hExtAr7, hcov7, hm7⟩ := sqOptReg_of_alloc hwfAr6 hfacsRes
  have hExt02 := ArenaState.Extends.trans hExtAr1 hExtAr2
  have hExt03 := ArenaState.Extends.trans hExt02 hExtAr3
  have hExt04 := ArenaState.Extends.trans hExt03 hExtAr4
  have hExt05 := ArenaState.Extends.trans hExt04 hExtAr5
  have hExt06 := ArenaState.Extends.trans hExt05 hExtAr6
  have hExt07 := ArenaState.Extends.trans hExt06 hExtAr7
  have hcov17 := sq_cov_combine hwfAr7 hExt06 hExtAr7
    (sq_cov_combine hwfAr6 hExt05 hExtAr6
      (sq_cov_combine hwfAr5 hExt04 hExtAr5
        (sq_cov_combine hwfAr4 hExt03 hExtAr4
          (sq_cov_combine hwfAr3 hExt02 hExtAr3
            (sq_cov_combine hwfAr2 hExtAr1 hExtAr2 hcov1 hcov2) hcov3) hcov4) hcov5) hcov6) hcov7
  have hcov7' : ∀ k, ((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨
      dFacs0 k) ∨ ar7.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar7.top - ar.top) k := fun k => by
    have h := hcov17 k; simpa [ArenaState.clearRetired] using h
  have hBuf7 : ar7.bufPtr = ar.bufPtr := hExt07.1
  have hCap7 : ar7.cap = ar.cap := hExt07.2.1
  have hTop7 : ar.top ≤ ar7.top := hExt07.2.2.1
  -- Group 1: null checks + `deriv(dp, p)` + `gcd(g, p, dp)` + `pp(g, g)`
  refine wp_join_group (fun _ mF => FailInv mF)
    (fun _ _ mF hF => by wp_unfold; exact hFailWp mF hF)
    (fun Jf1 hJf1 => ?_)
  have hAllocFail : FailInv m7 := by
    rw [h24al, hlenNZ] at hm7
    exact sq_alloc_fail_inv hcap58 hscrPos hscrFit hwfSt hwfAr7 hBuf7 hCap7 hTop7 hPlenLt hcov7'
      (by unfold FlintPolyCtxPtrs; framecalc using hm7)
  fbranch hdpZ hdpNz; · exact hJf1 () m7 hAllocFail
  fbranch hgZ hgNz; · exact hJf1 () m7 hAllocFail
  fbranch hradZ hradNz; · exact hJf1 () m7 hAllocFail
  fbranch hwZ hwNz; · exact hJf1 () m7 hAllocFail
  fbranch hyZ hyNz; · exact hJf1 () m7 hAllocFail
  fbranch hfkZ hfkNz; · exact hJf1 () m7 hAllocFail
  fbranch hfacsZ hfacsNz; · exact hJf1 () m7 hAllocFail
  rw [h24al, hlenNZ] at hm7
  obtain ⟨hdFacsEq, hs6⟩ := sq_unpack_alloc_slots (m7 := m7) hdpNz hgNz hradNz hwNz hyNz hfkNz
    hfacsNz (by framecalc using hm7)
  -- `deriv(dp, p)` → `gcd(g, p, dp)` → `pp(g, g)`
  refine sq_call_deriv_wp hDeriv hwfSt hwfAr7
    (by unfold FlintPolyCtxPtrs; framecalc using hs6) (by omega) (fun st1 m8 hwf1 hExt1 hm8 => ?_)
    (fun st1 m8 hwf1 hExt1 hm8 => ?_)
  · dsimp only; fbranch hdZ hdNz; · exact absurd hdZ (by decide)
    have hdl := (q_sq_poly_info (by framecalc using hm8 :
      (WithDom (FmpzPolyAtCap st1 dpPtr (zPolyDeriv P) P.length) dDp0 ⋆ _) m8)).2.1
    refine sq_call_gcd_wp hGcd hwf1 hwfAr7 (by framecalc using hm8)
      (by split <;> (try split) <;> omega) (fun st2 G0 m9 hwf2 hExt2 hG0 hm9 => ?_)
      (fun st2 m9 hwf2 hExt2 hm9 => ?_)
    · dsimp only; fbranch hg0Z hg0Nz; · exact absurd hg0Z (by decide)
      have hExt02s := PoolState.Extends.trans hExt1 hExt2
      refine sq_call_prim_wp hPrimPart hwf2 hwfAr7 (by framecalc using hm9)
        (fun st3 m10 hwf3 hExt3 hm10 => ?_) (fun st3 m10 hwf3 hExt3 hm10 => ?_)
      · dsimp only; fbranch hp0Z hp0Nz; · exact absurd hp0Z (by decide)
        have hExt03s := PoolState.Extends.trans hExt02s hExt3
        let G := zPolyPrimitivePart G0
        have hm10p := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P pAlloc) dP')
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
          (by framecalc using hm10 : (WithDom (FmpzPolyAtCap st2 pPtr P pAlloc) dP' ⋆ _) m10)
        have hm10z := sep_mono (P' := AcbAt st3 zPtr vz) (fun _ h => q_acbAt_mono hExt03s h)
          (by framecalc using hm10p : (AcbAt st zPtr vz ⋆ _) m10)
        have hdpD := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm10z :
          (WithDom (FmpzPolyAtCap st2 dpPtr (zPolyDeriv P) P.length) dDp0 ⋆ _) m10)
        have hInfoG := q_sq_poly_info (by framecalc using hdpD :
          (WithDom (FmpzPolyAtCap st3 gPtr G P.length) dG0 ⋆ _) m10)
        wp_unfold; refine ⟨BitVec.ofNat 64 G.length, hInfoG.2.2.2, ?_⟩
        fbranch hgLe1 hgGt1
        · -- `g->length <= 1`: commit `p` via Branch 2!
          have hPre := sq_g_le1_commit_prep (dRet := ar.retired) (dDp0 := dDp0)
            (allocP := allocP) (dP := dP) (m10 := m10)
            hcap58 hscrPos hscrFit hPlenLt hdFacsEq (by framecalc using hdpD)
          refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
          exact sq_commit_p_spec hwf3 hExt03s hwfAr hwfAr7 hBuf7 hCap7 hTop7 hcov7'
            hPne hPrt hCn hUn hQ (by framecalc using hPre)
        · -- `g->length > 1`: Group 2 (`divexact(rad, p, g)`, `pp(rad, rad)`, `set(w, rad)`)
          have hG1 : 1 < (zPolyPrimitivePart G0).length := by
            have := hInfoG.2.1; dsimp only [G] at this
            rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)] at hgGt1; exact hgGt1
          refine wp_join_group (fun _ mF => FailInv mF)
            (fun _ _ mF hF => by wp_unfold; exact hFailWp mF hF) (fun Jf2 hJf2 => ?_)
          refine sq_init_rad_wp (ctx := ctx) (arbPtr := arbPtr) (poolPtr := poolPtr)
            (zPtr := zPtr) (yPtr := yPtr) (fkPtr := fkPtr) (dDp0 := dDp0) (dY0 := dY0)
            (dFk0 := dFk0) (dRet := ar.retired) (OutRest := SqOutRest outPtr pPtr allocOut dOut)
            (R := R) hDivex hPrimPart hSet hwf3 hwfAr7 hcap58 hscrPos hscrFit
            hPnorm hPne hPlenLt hG0 hG1 hdFacsEq (by framecalc using hdpD)
            (fun st5 Rad m13 hwf5 hExt35 hGne hGnorm hGlenLe hRadNe hRadNorm hRadLenLe hRadRootIff
              hctx13 => ?_)
            (fun stF mF hwfF hExt3F hmF => by
              wp_unfold;
              exact hJf2 () mF ⟨stF, ar7, _, hwfF, PoolState.Extends.trans hExt03s hExt3F,
                hwfAr7, hBuf7, hCap7, hTop7, hcov7', hmF⟩)
          have hExt05s := PoolState.Extends.trans hExt03s hExt35
          have hRadRtZ0 : evalZPolyC Rad z0 = (0, 0) := (hRadRootIff z0).mpr hPrt
          have hRadUnZ0 : ∀ w : CComplex, vz.contains w → evalZPolyC Rad w = (0, 0) →
              w = z0 := fun w hw hr => hUn w hw ((hRadRootIff w).mp hr)
          -- Musser loop + selection loop!
          let MusserInv := SqMusserInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr
            radPtr wPtr yPtr fkPtr facsPtr outPtr scrCap allocOut pAlloc st ar P Rad vz z0 dOut
            dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 R
          let MusserBrk := SqMusserBrk ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr
            radPtr wPtr yPtr fkPtr facsPtr outPtr scrCap allocOut pAlloc st ar P Rad vz z0 dOut
            dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 R
          refine wp_loop_group (fun mu xs mL => MusserInv mu xs.1 mL)
            (fun _ mu ⟨nfac, ⟨⟩⟩ mL hBack hInv => by
              dsimp only at hInv ⊢
              refine wp_join_group (fun _ mB => MusserBrk nfac mB)
                (fun _ _ mB hBrkInv => by
                  -- After Musser loop: `if (nfac == 1)` or `ev` selection loop!
                  rcases hBrkInv with ⟨stB, arB, WL, GL, Fs, dFs, hwfB, hExtB, hwfArB,
                    hbfB, hcpB, htpB, hnfEq, hFs1, hFsLt, hFsProps, hFsRoot, hcovB, hmB⟩
                  fbranch hnf1 hnfNe1
                  · have hLen1 : Fs.length = 1 := by
                      have := congrArg BitVec.toNat hnf1
                      rw [hnfEq, show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
                    obtain ⟨dK, dRest, hcv0, hmC0⟩ := sq_commit_fac_idx_prep hPlenLt (by omega)
                      (by omega : 0 < Fs.length) hcovB hmB
                    have hF0Rt : evalZPolyC (Fs[0]'(by omega)) z0 = (0, 0) := by
                      obtain ⟨i, hi, hrt⟩ := hFsRoot
                      have hi0 : i = 0 := by omega
                      subst hi0; exact hrt
                    have hF0P := hFsProps 0 (by omega)
                    wp_unfold; refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
                    exact sq_commit_src_spec hwfB hExtB hwfAr hwfArB hbfB hcpB htpB hcv0
                      hF0P.1 hF0Rt hF0P.2.2 hCn (fun w hw hr => hUn w hw (hF0P.2.2 w hr)) hQ
                      (by simp only [Nat.mul_zero, BitVec.add_zero] at hmC0
                          rw [show facsPtr + (0 : BitVec 64) * 24 = facsPtr by simp]
                          exact hmC0)
                  · -- `nfac ≠ 1`: scratch alloc `ev`, precision loop, commit `winner` or `rad`!
                    have hRad3 : 3 ≤ Rad.length := by
                      have hne1 : Fs.length ≠ 1 := fun h1 => hnfNe1 (by
                        apply BitVec.eq_of_toNat_eq; rw [hnfEq, h1]; rfl)
                      omega
                    unfold SqLoopMem at hmB
                    obtain ⟨_, _, _, huB⟩ := qqbarCtxPtrs_unpack (by framecalc using hmB :
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stB arB scrPtr scrCap ⋆
                        _) mB)
                    wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using huB),
                      BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using huB), ?_⟩
                    refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
                      by framecalc using huB, fun evPtr mE hevRes => ?_⟩
                    dsimp only
                    let EvJoin : BitVec 64 → Mem 64 → Prop := fun win mW =>
                      ∃ (stW : PoolState) (vzW : AcbVal) (used : Nat),
                        stW.Wf ∧ st.Extends stW ∧ used ≤ scrCap ∧ vzW.contains z0 ∧
                        (∀ w : CComplex, vzW.contains w → evalZPolyC Rad w = (0, 0) → w = z0) ∧
                        (win.toNat < Fs.length → ∀ hlt : win.toNat < Fs.length,
                          evalZPolyC (Fs[win.toNat]'hlt) z0 = (0, 0)) ∧
                        (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr
                           (scrPtr + BitVec.ofNat 64 used) pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
                           facsPtr (scrCap - used) pAlloc P.length stW arB P Rad WL GL Fs vzW dP'
                           dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs ar.retired
                             (SqOutRest outPtr pPtr allocOut dOut) R ⋆
                         region scrPtr used) mW
                    fjoin_vars (inv := fun win mW => EvJoin win mW)
                    · rintro ⟨stW, vzW, used, hwfW, hExtW, hleU, hCnW, hUnW, hWinRt, hmW⟩
                      exact sq_ev_commit_wp hCommit hwfW hExtW hwfAr hwfArB hbfB hcpB htpB hcap58
                        hscrPos hscrFit hleU hPlenLt hnfEq (by omega) hRadNe hRadRtZ0 hRadRootIff
                        hFsProps hCnW hUnW hWinRt hcovB hQ hmW
                    · fbranch hevNz hevZ
                      · rcases hevRes with ⟨h0, _⟩ | ⟨hevEq, _, h80Le, hmE⟩
                        · exact absurd h0 hevNz
                        · have h80Al : (((if (80 : BitVec 64).toNat = 0 then 8
                              else (80 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := by decide
                          rw [h80Al] at h80Le hmE
                          have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
                          have hEvS := sep_mono (P' := AcbSlot scrPtr)
                            (fun _ h => q_region80_to_acbSlot h)
                            (by framecalc using hmE : (region scrPtr 80 ⋆ _) mE)
                          have hldRadL := (q_sq_poly_info (by framecalc using hEvS :
                            (WithDom (FmpzPolyAtCap stB radPtr Rad P.length) dRad0 ⋆ _) mE)).2.2.2
                          wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hEvS), ?_⟩
                          refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
                          refine ⟨stB, Rad, P.length, dRad0, _, hwfB, by framecalc using hEvS,
                            fun _ => ?_⟩
                          dsimp only; wp_unfold
                          refine ⟨BitVec.ofNat 64 Rad.length, hldRadL, ?_⟩
                          have hLmE : (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr
                              (scrPtr + 80#64) pPtr zPtr gPtr radPtr wPtr yPtr fkPtr facsPtr
                              (scrCap - 80) pAlloc P.length stB arB P Rad WL GL Fs vz dP' dDp0 dG0
                              dRad0 dW0 dY0 dFk0 dFs ar.retired
                              (SqOutRest outPtr pPtr allocOut dOut) R ⋆ AcbSlot scrPtr) mE := by
                            have hctxE := qqbarCtxPtrs_pack (m := mE) hs1.1 hs1.2.1 hs1.2.2
                              (by framecalc using hEvS)
                            unfold SqLoopMem; framecalc using hctxE
                          refine sq_prec_loop_wp hClamp hEval hAcbCon0 hRefine hwfB hExtB hevEq
                            hnfEq (by omega) hRadNe hRad3 hRadRtZ0 hFsRoot hCn hRadUnZ0 hLmE
                            (fun win _ stP vzP mP hwfP hExtP hCnP hUnP hWinRt hmP => by
                              wp_unfold
                              have hReg80 := sep_mono (P' := region scrPtr 80)
                                (fun _ h => q_acbSlot_to_region80 h)
                                (by framecalc using hmP : (AcbSlot scrPtr ⋆ _) mP)
                              exact hJ win mP ⟨stP, vzP, 80, hwfP, hExtP, h80Le, hCnP, hUnP,
                                hWinRt, by framecalc using hReg80⟩)
                      · rcases hevRes with ⟨_, hmE⟩ | ⟨_, hne, _⟩
                        · have hctxE := qqbarCtxPtrs_pack (m := mE) hcap58 hscrPos hscrFit
                            (by framecalc using hmE)
                          exact hJ nfac mE ⟨stB, vz, 0, hwfB, hExtB, Nat.zero_le _, hCn, hRadUnZ0,
                            fun hlt => by rw [hnfEq] at hlt; omega, by
                              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
                                Nat.sub_zero, region_zero]; unfold SqLoopMem; framecalc using hctxE⟩
                        · exact absurd hevZ hne)
                (fun _ hBrk => by
                  -- Musser loop body!
                  rcases hInv with ⟨stL, arL, WL, GL, Fs, dFs, hwfL, hExtL, hwfArL, hbfL,
                    hcpL, htpL, hnfEq, hFWle, hWne, hWnorm, hGneL, hGnormL, hGlenL, hmuL,
                    hWimp, hFsProps, hCovRoot, hcovL, hmL⟩
                  unfold SqLoopMem at hmL
                  have hInfoW := q_sq_poly_info (by framecalc using hmL :
                    (WithDom (FmpzPolyAtCap stL wPtr WL P.length) dW0 ⋆ _) mL)
                  wp_unfold; refine ⟨BitVec.ofNat 64 WL.length, hInfoW.2.2.2, ?_⟩
                  fbranch hwGt1 hwLe1
                  · have hW1 : 1 < WL.length := by
                      have :=
                        hInfoW.2.1; rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)] at hwGt1; exact hwGt1
                    fbranch hnfLt hnfGe
                    · refine wp_join_group (fun _ mF => FailInv mF)
                        (fun _ _ mF hF => by wp_unfold; exact hFailWp mF hF) (fun Jmf1 hJmf1 => ?_)
                      refine sq_musser_div_wp hGcd hPrimPart hDivex hwfL hwfArL hcap58 hscrPos
                        hscrFit
                        hWne hWnorm (by omega) hGlenL (by unfold SqLoopMem; exact hmL)
                        (fun stFP Y Fk mFP hwfFP hExtL_FP hYne hYnorm hYlenW hFkNe hFkNorm hFkLenW
                          hSumLen hStepRoots hneGY hctxFP => ?_)
                        (fun stF mF hwfF hExtLF hmF => by
                          wp_unfold
                          exact hJmf1 () mF (sq_musser_fail_inv (mF := mF) (dFs := dFs) hPlenLt hwfF
                            (PoolState.Extends.trans hExtL hExtLF) hwfArL hbfL hcpL htpL
                              (by omega) hcovL hmF))
                      have hExtLFP := PoolState.Extends.trans hExtL hExtL_FP
                      refine sq_push_fac_wp hArenaAlloc hwfArL hbfL hcpL htpL hcap58 hscrPos
                        hscrFit hPlenLt hRadLenLe hnfEq hFWle hWimp hFkNe hFkNorm hFkLenW hSumLen
                        hStepRoots hFsProps hCovRoot hcovL hctxFP
                        (fun mCb hmCb => hFailWp mCb (sq_musser_fail_inv (mF := mCb) (dFs := dFs)
                          hPlenLt hwfFP hExtLFP hwfArL hbfL hcpL htpL (by omega) hcovL hmCb))
                        (fun nfac1 arA Fs1 dFs1 mA hwfArA hbfA hcpA htpA hnf1Eq hFYle hFs1Props
                          hCov1 hcovA hmA => by
                          refine wp_join_group (fun _ mF => FailInv mF)
                            (fun _ _ mF hF => by
                              wp_unfold; exact hFailWp mF hF) (fun Jmf2 hJmf2 => ?_)
                          refine sq_musser_post_wp hSet hDivex hPrimPart hwfFP hwfArA hcap58
                            hscrPos hscrFit hneGY hW1 hGneL hGnormL hGlenL hYne hYnorm hYlenW
                            (by omega) hPlenLt hmA
                            (fun stN GN mN hwfN hExtN hGNne hGNnorm hGNle hDrop hLmN => by
                              wp_unfold
                              exact hBack (GN.length + Y.length) (nfac1, ()) mN (by omega)
                                ⟨stN, arA, Y, GN, Fs1, dFs1, hwfN,
                                  PoolState.Extends.trans hExtLFP hExtN, hwfArA, hbfA, hcpA, htpA,
                                  hnf1Eq, hFYle, hYne, hYnorm, hGNne, hGNnorm, hGNle, Nat.le_refl _,
                                  fun w hw => hWimp w ((hStepRoots w).mpr (Or.inr hw)),
                                  hFs1Props, hCov1, hcovA, hLmN⟩)
                            (fun stF mF hwfF hExtF hmF => by
                              wp_unfold
                              exact hJmf2 () mF (sq_musser_fail_inv (mF := mF) (dFs := dFs1) hPlenLt
                                hwfF (PoolState.Extends.trans hExtLFP hExtF) hwfArA hbfA hcpA htpA
                                (by omega) hcovA hmF)))
                    · rw [hnfEq, hlenBV] at hnfGe; omega
                  · have hWle1 : WL.length ≤ 1 := by
                      have :=
                        hInfoW.2.1; rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)] at hwLe1; omega
                    have hWNoRt : evalZPolyC WL z0 ≠ (0, 0) := fun hrt => by
                      have := sq_nonconst_of_root hWnorm hWne hrt; omega
                    have hExRt := hCovRoot.resolve_left hWNoRt
                    have ⟨_, hi0, _⟩ := hExRt
                    have hWpos : 1 ≤ WL.length := List.length_pos_iff.mpr hWne
                    exact hBrk () mL ⟨stL, arL, WL, GL, Fs, dFs, hwfL, hExtL, hwfArL,
                      hbfL, hcpL, htpL, hnfEq, by omega, by omega, hFsProps, hExRt, hcovL,
                      by unfold SqLoopMem; exact hmL⟩))
            (fun _ hL => by
              wp_unfold
              have hNil := sq_facs_nil_intro (st := st5) (facsPtr := facsPtr) hctx13
              have hSq : SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr
                  wPtr yPtr fkPtr facsPtr scrCap pAlloc P.length st5 ar7 P Rad Rad G [] vz dP'
                  dDp0 dG0 dRad0 dW0 dY0 dFk0 (fun _ => False) ar.retired
                  (SqOutRest outPtr pPtr allocOut dOut) R m13 := by
                unfold SqLoopMem
                simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
                dsimp only [G, pAlloc, dP']
                framecalc using hNil
              exact hL (G.length + Rad.length) (0#64, ()) m13
                ⟨st5, ar7, Rad, G, [], fun _ => False, hwf5, hExt05s, hwfAr7, hBuf7, hCap7, hTop7,
                  rfl, by simp, hRadNe, hRadNorm, hGne, hGnorm, hGlenLe, Nat.le_refl _,
                  fun w hw => (hRadRootIff w).mp hw, fun _ hi => by simp at hi, Or.inl hRadRtZ0,
                  fun k => by
                    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero,
                      or_false]
                    rw [← hdFacsEq]; exact hcov7' k, hSq⟩)
      · dsimp only; fbranch hp0Z hp0Nz
        · have d1 := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm10 :
            (WithDom (FmpzPolyAtCap st2 dpPtr (zPolyDeriv P) P.length) dDp0 ⋆ _) m10)
          have hp := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P pAlloc) dP')
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
            (by framecalc using d1 : (WithDom (FmpzPolyAtCap st2 pPtr P pAlloc) dP' ⋆ _) m10)
          have hctx := sq_slots5_fail_pack (m := m10) (dDp := dDp0) (gPtr := gPtr)
            (radPtr := radPtr) (wPtr := wPtr) (yPtr := yPtr) (fkPtr := fkPtr) (dG := dG0)
            (dRad := dRad0) (dW := dW0) (dY := dY0) (dFk := dFk0) hcap58 hscrPos hscrFit hPlenLt
            hdFacsEq (by framecalc using hp)
          exact hJf1 () m10 ⟨st3, ar7, _, hwf3, PoolState.Extends.trans hExt02s hExt3, hwfAr7,
            hBuf7, hCap7, hTop7, hcov7', by framecalc using hctx⟩
        · exact absurd rfl hp0Nz
    · dsimp only; fbranch hg0Z hg0Nz
      · have d1 := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm9 :
          (WithDom (FmpzPolyAtCap st2 dpPtr (zPolyDeriv P) P.length) dDp0 ⋆ _) m9)
        have hctx := sq_slots5_fail_pack (m := m9) (dDp := dDp0) (gPtr := gPtr) (radPtr := radPtr)
          (wPtr := wPtr) (yPtr := yPtr) (fkPtr := fkPtr) (dG := dG0) (dRad := dRad0) (dW := dW0)
          (dY := dY0) (dFk := dFk0) hcap58 hscrPos hscrFit hPlenLt hdFacsEq (by framecalc using d1)
        exact hJf1 () m9 ⟨st2, ar7, _, hwf2, PoolState.Extends.trans hExt1 hExt2, hwfAr7,
          hBuf7, hCap7, hTop7, hcov7', by framecalc using hctx⟩
      · exact absurd rfl hg0Nz
  · dsimp only; fbranch hdZ hdNz
    · have d1 := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hm8 :
        (WithDom (FmpzPolySlotCap dpPtr P.length) dDp0 ⋆ _) m8)
      have hctx := sq_slots5_fail_pack (m := m8) (dDp := dDp0) (gPtr := gPtr) (radPtr := radPtr)
        (wPtr := wPtr) (yPtr := yPtr) (fkPtr := fkPtr) (dG := dG0) (dRad := dRad0) (dW := dW0)
        (dY := dY0) (dFk := dFk0) hcap58 hscrPos hscrFit hPlenLt hdFacsEq (by framecalc using d1)
      exact hJf1 () m8 ⟨st1, ar7, _, hwf1, hExt1, hwfAr7, hBuf7, hCap7, hTop7, hcov7',
        by framecalc using hctx⟩
    · exact absurd rfl hdNz

end

end LeanQbe.T.Examples.Flint.Proofs
