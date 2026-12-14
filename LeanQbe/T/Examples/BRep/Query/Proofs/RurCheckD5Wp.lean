/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.RurCheck
public import LeanQbe.T.Examples.BRep.Query.Spec.RurCheck
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckMath
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckSignWp
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.8 WP Proofs — D5 Dynamic-Splitting Primitive Field Sign (`Fns 4–6`)
  (`BRep/Query/Proofs/RurCheckD5Wp.lean`)

`Γ`-parametric FrameCalc V2.8 (`fperm`, `framecalc using`, `wp_loop_inv`, `c0_grind`,
`set_option framecalc.check true`, `set_option framecalc.foldPk true`, `<= std3`, `0 sorry`)
WP proofs for Functions `4`–`6` of `BRep/Query/Src/RurCheck.lean`:
4. `brep_rur_d5_decide_wp`: adaptive Arb/Acb D5 dynamic-splitting factor decision on `M = Q * D`.
5. `brep_rur_eval_sgn_wp`: certified adaptive Arb/Acb sign evaluation for `a(θ)`.
6. `brep_nf_prim_sgn_wp`: exact `ℚ(θ)` sign with modular reduction (`fmpq_poly_rem`) and
   D5 dynamic splitting (`fmpq_poly_gcd` + `fmpq_poly_divrem` + `brep_rur_d5_decide`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Src.RurCheck
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Function 4: `brep_rur_d5_decide_wp` -/

private theorem rur_decide_early_oom_retire
    {st : PoolState} {ar ar4 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr gPtr qPtr
      gView qView enc ev : BitVec 64}
    {scrCap : Nat} {F : RurFieldModel} {G Qp : FmpqPoly} {dG dQ : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAr4Wf : ar4.Wf) (hArExt4 : ar.Extends ar4) (hScrCapLt : scrCap < 2 ^ 58)
    (hm4 : (FlintArenaAt arenaPtr ar4 ⋆ rurOptRegion ev 80 ⋆ rurOptRegion enc 80 ⋆
      rurOptRegion qView 24 ⋆ rurOptRegion gView 24 ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
      WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R) m4) :
    ∃ ar8 : ArenaState, ar8.Wf ∧ ar.Extends ar8 ∧
      (QqbarCtxAt qctxPtr st ar8 scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R) m4 := by
  obtain ⟨ar5, hW5, hE5, h5⟩ := rur_arena_absorb_optRegion (by decide : 80 ≤ 2 ^ 64) hAr4Wf
    (by framecalc using hm4 : (FlintArenaAt arenaPtr ar4 ⋆ rurOptRegion ev 80 ⋆ _) m4)
  obtain ⟨ar6, hW6, hE6, h6⟩ := rur_arena_absorb_optRegion (by decide : 80 ≤ 2 ^ 64) hW5
    (by framecalc using h5 : (FlintArenaAt arenaPtr ar5 ⋆ rurOptRegion enc 80 ⋆ _) m4)
  obtain ⟨ar7, hW7, hE7, h7⟩ := rur_arena_absorb_optRegion (by decide : 24 ≤ 2 ^ 64) hW6
    (by framecalc using h6 : (FlintArenaAt arenaPtr ar6 ⋆ rurOptRegion qView 24 ⋆ _) m4)
  obtain ⟨ar8, hW8, hE8, h8⟩ := rur_arena_absorb_optRegion (by decide : 24 ≤ 2 ^ 64) hW7
    (by framecalc using h7 : (FlintArenaAt arenaPtr ar7 ⋆ rurOptRegion gView 24 ⋆ _) m4)
  have hCtx := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar8) (m := m4) hScrCapLt
    (by unfold FlintPolyCtxPtrs; framecalc using h8)
  exact ⟨ar8, hW8, ArenaState.Extends.trans hArExt4
    (ArenaState.Extends.trans hE5
      (ArenaState.Extends.trans hE6 (ArenaState.Extends.trans hE7 hE8))),
    by fperm hCtx⟩

private theorem rur_decide_exit_pack
    {st stCur : PoolState} {ar ar4 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr gPtr qPtr
      gView qView enc ev cPtrG hdG cPtrQ hdQ : BitVec 64}
    {scrCap denG allocG denQ allocQ allocPz : Nat}
    {F : RurFieldModel} {G Qp : FmpqPoly} {csG csQ Pz : FmpzPoly} {enc0 : AcbVal}
    {dG dQ dPz : BitVec 64 → Prop} {R : Mem 64 → Prop} {mCur : Mem 64}
    (hAr4Wf : ar4.Wf) (hArExt4 : ar.Extends ar4) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur)
    (hDenGPos : 0 < denG) (hCsGNorm : zPolyIsNormal csG)
    (hCsGZero : csG = [] → denG = 1) (hCsGGcd : csG ≠ [] → Nat.gcd (zPolyContent csG) denG = 1)
    (hGeq : G = qPolyOfZPoly csG denG) (hHdGDen : BigInt.Denotes st hdG (denG : Int))
    (hAllocGPos : 0 < allocG) (hAllocGLt : allocG < 2 ^ 58)
    (hDomGEq : ∀ k, dG k ↔ inRange gPtr 32 k ∨ inRange cPtrG (8 * allocG) k)
    (hDisjG : ∀ k, ¬ (inRange gView 24 k ∧ inRange cPtrG (8 * allocG) k))
    (hDenQPos : 0 < denQ) (hCsQNorm : zPolyIsNormal csQ)
    (hCsQZero : csQ = [] → denQ = 1) (hCsQGcd : csQ ≠ [] → Nat.gcd (zPolyContent csQ) denQ = 1)
    (hQeq : Qp = qPolyOfZPoly csQ denQ) (hHdQDen : BigInt.Denotes st hdQ (denQ : Int))
    (hAllocQPos : 0 < allocQ) (hAllocQLt : allocQ < 2 ^ 58)
    (hDomQEq : ∀ k, dQ k ↔ inRange qPtr 32 k ∨ inRange cPtrQ (8 * allocQ) k)
    (hDisjQ : ∀ k, ¬ (inRange qView 24 k ∧ inRange cPtrQ (8 * allocQ) k))
    (hWf : RurFieldAlgebraWf F) (hPzNe : Pz ≠ [])
    (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
    (hEnc0Con : enc0.contains (F.theta, (0 : CReal)))
    (hEnc0Uniq : ∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) →
      w = (F.theta, (0 : CReal)))
    (hmCur : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆
      AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur gView csG allocG)
        (fun k => inRange gView 24 k ∨ inRange cPtrG (8 * allocG) k) ⋆
      WithDom (FmpzPolyAtCap stCur qView csQ allocQ)
        (fun k => inRange qView 24 k ∨ inRange cPtrQ (8 * allocQ) k) ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar4 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
       BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 gPtr cPtrG ⋆ cell64 (gPtr + 8#64) hdG ⋆
       cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
       cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆
       cell64 qPtr cPtrQ ⋆ cell64 (qPtr + 8#64) hdQ ⋆
       cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
       cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ R)) mCur) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ BrepRurFieldAt stCur nfPtr F ⋆
       WithDom (FmpqPolyAt stCur gPtr G) dG ⋆ WithDom (FmpqPolyAt stCur qPtr Qp) dQ ⋆ R) mCur := by
  have hRestG := rur_restore_num_view_dom (m := mCur) hExtCur hDenGPos hCsGNorm hCsGZero hCsGGcd
    hGeq hHdGDen hAllocGPos hAllocGLt hDomGEq hDisjG (by framecalc using hmCur)
  have hRestQ := rur_restore_num_view_dom (m := mCur) hExtCur hDenQPos hCsQNorm hCsQZero hCsQGcd
    hQeq hHdQDen hAllocQPos hAllocQLt hDomQEq hDisjQ (by framecalc using hRestG)
  have hRet1 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by framecalc using hRestQ : (FlintArenaAt arenaPtr ar4 ⋆ region gView 24 ⋆ _) mCur)
  have hRet2 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by framecalc using hRet1 : (FlintArenaAt arenaPtr _ ⋆ region qView 24 ⋆ _) mCur)
  obtain ⟨arRet, hW, hE, hPack⟩ := rur_arb_nf_repack
    (ar := ar) (arCur := (ar4.retire (inRange gView 24)).retire (inRange qView 24))
    (mCur := mCur) (ArenaState.Wf.retire (ArenaState.Wf.retire hAr4Wf))
    (ArenaState.Extends.trans hArExt4
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))
    hScrCapLt hExtCur hWf hPzNe hPzEv hEnc0Con hEnc0Uniq (by framecalc using hRet2)
  exact ⟨arRet, hW, hE, by fperm hPack⟩

public theorem brep_rur_d5_decide_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hArbNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hEvalAcb : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, brepRurD5DecideSpec xs m Q X → Func.wp Γ brep_rur_d5_decide.body xs m Q X := by
  dsimp [brep_rur_d5_decide]
  rintro ⟨qctxPtr, nfPtr, gPtr, qPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, G, Qp, dG, dQ, R,
     hStWf, hArWf, hScrPos, hScrFit, _hGnorm, _hQnorm, hMulEq, hm, hQ⟩
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hFlatQ⟩ := rur_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  have hFlat0 : (FlintArenaAt arenaPtr ar ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
       BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
       BrepRurFieldAt st nfPtr F ⋆
       WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R)) m := by
    unfold FlintPolyCtxPtrs at hFlatQ; fperm hFlatQ
  let Rbase : Mem 64 → Prop :=
    cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
    cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
    BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
    BrepRurFieldAt st nfPtr F ⋆
    WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R
  have hal24 :
      (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 = 24 := rfl
  have hal80 :
      (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := rfl
  unfold Func.wp brep_rur_d5_decide_body; wp_unfold
  refine ⟨polyPtr, loadVal_cell64 (by framecalc using hFlat0),
    poolPtr, loadVal_cell64 (by framecalc using hFlat0),
    arenaPtr, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar, Rbase, hArWf, by dsimp only [Rbase]; fperm hFlat0, ?_⟩
  dsimp only; intro gView m1 hAl1; rw [hal24] at hAl1
  obtain ⟨ar1, hAr1Wf, hArExt1, hm1⟩ := rur_alloc_opt_step hArWf (ArenaState.Extends.refl ar) hAl1
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar1, rurOptRegion gView 24 ⋆ Rbase, hAr1Wf, by fperm hm1, ?_⟩
  dsimp only; intro qView m2 hAl2; rw [hal24] at hAl2
  obtain ⟨ar2, hAr2Wf, hArExt2, hm2⟩ := rur_alloc_opt_step hAr1Wf hArExt1 hAl2
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar2, rurOptRegion qView 24 ⋆ rurOptRegion gView 24 ⋆ Rbase, hAr2Wf, by fperm hm2, ?_⟩
  dsimp only; intro enc m3 hAl3; rw [hal80] at hAl3
  obtain ⟨ar3, hAr3Wf, hArExt3, hm3⟩ := rur_alloc_opt_step hAr2Wf hArExt2 hAl3
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar3, rurOptRegion enc 80 ⋆ rurOptRegion qView 24 ⋆ rurOptRegion gView 24 ⋆ Rbase,
    hAr3Wf, by fperm hm3, ?_⟩
  dsimp only; intro ev m4 hAl4; rw [hal80] at hAl4
  obtain ⟨ar4, hAr4Wf, hArExt4, hm4⟩ := rur_alloc_opt_step hAr3Wf hArExt3 hAl4
  dsimp only [Rbase] at hm4
  have hEarlyOom : Q (3#64, ()) m4 := by
    obtain ⟨ar8, hAr8Wf, hArExt08, h8⟩ := rur_decide_early_oom_retire
      (gPtr := gPtr) (qPtr := qPtr) (gView := gView) (qView := qView) (enc := enc) (ev := ev)
      (G := G) (Qp := Qp) (dG := dG) (dQ := dQ) hAr4Wf hArExt4 hScrCapLt (by fperm hm4)
    exact hQ 3#64 st ar8 m4 (Or.inr (Or.inr (Or.inr rfl))) hStWf (PoolState.Extends.refl st)
      hAr8Wf hArExt08 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h8
  wp_unfold; refine ⟨fun _ => hEarlyOom, fun hGvNe => ⟨fun _ => hEarlyOom, fun hQvNe =>
    ⟨fun _ => hEarlyOom, fun hEncNe => ⟨fun _ => hEarlyOom, fun hEvNe => ?_⟩⟩⟩⟩
  have hGvNe' : gView ≠ 0#64 := hGvNe
  have hQvNe' : qView ≠ 0#64 := hQvNe
  have hEncNe' : enc ≠ 0#64 := hEncNe
  have hEvNe' : ev ≠ 0#64 := hEvNe
  unfold rurOptRegion at hm4
  simp only [hGvNe', hQvNe', hEncNe', hEvNe', ↓reduceIte] at hm4
  obtain ⟨Pz, enc0, hWf, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hm4Nf⟩ := rur_fieldAt_unpack_full
    (by framecalc using hm4 : (BrepRurFieldAt st nfPtr F ⋆ _) m4)
  obtain ⟨hGne, hQne⟩ := rur_d5_nonzero_of_mul_eq_minPoly hWf hMulEq
  obtain ⟨csG, denG, cPtrG, hdG, hsG, tailG, hDenGPos, hCsGNorm, hCsGZero, hCsGGcd, hGeq,
    hHsGLen, hAllocGLt, hHsGDen, hHdGDen, hDomGEq, hm4G⟩ := rur_unpack_withDom_fmpqAt
      (by framecalc using hm4Nf : (WithDom (FmpqPolyAt st gPtr G) dG ⋆ _) m4)
  obtain ⟨csQ, denQ, cPtrQ, hdQ, hsQ, tailQ, hDenQPos, hCsQNorm, hCsQZero, hCsQGcd, hQeq,
    hHsQLen, hAllocQLt, hHsQDen, hHdQDen, hDomQEq, hm4Q⟩ := rur_unpack_withDom_fmpqAt
      (by framecalc using hm4G : (WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ _) m4)
  let allocG := hsG.length + tailG.length
  let allocQ := hsQ.length + tailQ.length
  have hAllocGPos : 0 < allocG := by
    have hcsNe : csG ≠ [] := fun h0 => by rw [h0] at hGeq; exact hGne hGeq
    cases h : csG with | nil => exact absurd h hcsNe | cons _ _ => simp [h] at hHsGLen; omega
  have hAllocQPos : 0 < allocQ := by
    have hcsNe : csQ ≠ [] := fun h0 => by rw [h0] at hQeq; exact hQne hQeq
    cases h : csQ with | nil => exact absurd h hcsNe | cons _ _ => simp [h] at hHsQLen; omega
  have hLdCptrG : loadVal m4 i64 gPtr = some cPtrG := loadVal_cell64 (by framecalc using hm4Q)
  obtain ⟨hstG0, hLdLenG, hstG1, hLdAlG, hstG2, hDisjG, hm5⟩ :=
    rur_borrow_num_view (allocA := allocG) hCsGNorm hHsGLen rfl hAllocGLt hHsGDen
      (by framecalc using hm4Q : (region gView 24 ⋆ array64 cPtrG (hsG ++ tailG) ⋆
        cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
        cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆ _) m4)
  let m5 := storeMem (storeMem (storeMem m4 i64 gView cPtrG) i64 (gView + 8#64)
    (BitVec.ofNat 64 csG.length)) i64 (gView + 16#64) (BitVec.ofNat 64 allocG)
  have hLdCptrQ : loadVal m5 i64 qPtr = some cPtrQ :=
    loadVal_cell64 (by dsimp only [m5]; framecalc using hm5)
  obtain ⟨hstQ0, hLdLenQ, hstQ1, hLdAlQ, hstQ2, hDisjQ, hm6⟩ :=
    rur_borrow_num_view (allocA := allocQ) hCsQNorm hHsQLen rfl hAllocQLt hHsQDen
      (by dsimp only [m5]; framecalc using hm5 : (region qView 24 ⋆ array64 cPtrQ (hsQ ++ tailQ) ⋆
        cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
        cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ _) m5)
  let m6 := storeMem (storeMem (storeMem m5 i64 qView cPtrQ) i64 (qView + 8#64)
    (BitVec.ofNat 64 csQ.length)) i64 (qView + 16#64) (BitVec.ofNat 64 allocQ)
  let dVG : BitVec 64 → Prop := fun k => inRange gView 24 k ∨ inRange cPtrG (8 * allocG) k
  let dVQ : BitVec 64 → Prop := fun k => inRange qView 24 k ∨ inRange cPtrQ (8 * allocQ) k
  obtain ⟨allocPz, dPz, hmPzDom⟩ := rur_fmpzPolyAt_to_withDom_atCap (by
    dsimp only [m6, dVG, dVQ]; framecalc using hm6 : (FmpzPolyAt st (nfPtr + 32#64) Pz ⋆ _) m6)
  have hmEncSlot := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_region80_to_acbSlot h)
    (by framecalc using hmPzDom : (region enc 80 ⋆ _) m6)
  have hmEvSlot := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_region80_to_acbSlot h)
    (by framecalc using hmEncSlot : (region ev 80 ⋆ _) m6)
  refine ⟨cPtrG, hLdCptrG, hstG0, BitVec.ofNat 64 csG.length, hLdLenG, hstG1,
    BitVec.ofNat 64 allocG, hLdAlG, hstG2,
    cPtrQ, hLdCptrQ, hstQ0, BitVec.ofNat 64 csQ.length, hLdLenQ, hstQ1,
    BitVec.ofNat 64 allocQ, hLdAlQ, hstQ2, ?_⟩
  apply wp_call_of_spec; apply hAcbSet; dsimp only [vals, Arg.val]
  have h56n : nfPtr + 56 = nfPtr + 56#64 := rfl
  refine ⟨st, enc0,
    AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
    FmpqPolyAt st nfPtr F.minPoly ⋆
    BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
    cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
    WithDom (FmpzPolyAtCap st gView csG allocG) dVG ⋆
    WithDom (FmpzPolyAtCap st qView csQ allocQ) dVQ ⋆ FlintArenaAt arenaPtr ar4 ⋆
    cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
    cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
    region scrPtr scrCap ⋆
    cell64 gPtr cPtrG ⋆ cell64 (gPtr + 8#64) hdG ⋆
    cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
    cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆
    cell64 qPtr cPtrQ ⋆ cell64 (qPtr + 8#64) hdQ ⋆
    cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
    cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ R,
    hStWf, by rw [h56n]; fperm hmEvSlot, ?_⟩
  dsimp only; intro m7 hm7; rw [h56n] at hm7
  let tailFrame : Mem 64 → Prop :=
    cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar4 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
    BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
    cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
    cell64 gPtr cPtrG ⋆ cell64 (gPtr + 8#64) hdG ⋆
    cell64 (gPtr + 16#64) (BitVec.ofNat 64 csG.length) ⋆
    cell64 (gPtr + 24#64) (BitVec.ofNat 64 allocG) ⋆
    cell64 qPtr cPtrQ ⋆ cell64 (qPtr + 8#64) hdQ ⋆
    cell64 (qPtr + 16#64) (BitVec.ofNat 64 csQ.length) ⋆
    cell64 (qPtr + 24#64) (BitVec.ofNat 64 allocQ) ⋆ R
  have hm7Pack : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap st gView csG allocG) dVG ⋆
      WithDom (FmpzPolyAtCap st qView csQ allocQ) dVQ ⋆
      WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) m7 := by
    have h0 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆
        (AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
         WithDom (FmpzPolyAtCap st gView csG allocG) dVG ⋆
         WithDom (FmpzPolyAtCap st qView csQ allocQ) dVQ ⋆
         WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
         cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame)) m7 := by
      dsimp only [tailFrame]; fperm hm7
    have h1 := rur_sep_lift_l (P' := ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap)
      (fun _ h => ⟨hScrCapLt, hScrPos, hScrFit, h⟩) h0
    fperm h1
  have hExitPack : ∀ {stCur : PoolState} {mCur : Mem 64}, st.Extends stCur →
      (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
       WithDom (FmpzPolyAtCap stCur gView csG allocG) dVG ⋆
       WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆
       WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
       cell64 (qctxPtr + 8#64) arbPtr ⋆ tailFrame) mCur →
      ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
        (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ BrepRurFieldAt stCur nfPtr F ⋆
         WithDom (FmpqPolyAt stCur gPtr G) dG ⋆ WithDom (FmpqPolyAt stCur qPtr Qp) dQ ⋆ R) mCur :=
    fun hExtCur hmCur => rur_decide_exit_pack hAr4Wf hArExt4 hScrCapLt hExtCur
      hDenGPos hCsGNorm hCsGZero hCsGGcd hGeq hHdGDen hAllocGPos hAllocGLt hDomGEq hDisjG
      hDenQPos hCsQNorm hCsQZero hCsQGcd hQeq hHdQDen hAllocQPos hAllocQLt hDomQEq hDisjQ
      hWf hPzNe hPzEv hEnc0Con hEnc0Uniq hmCur
  have hSplitEval := rur_d5_factor_split_eval hWf hMulEq
  generalize tailFrame = Rtail at hm7Pack hExitPack
  refine wp_join_state_pure (α := BitVec 64) (fun lim => (lim, ()))
    (fun lim => 64 ≤ lim.toNat) (fun _ lim hLimLo => ?_) (fun _ hJLim => ?_)
  · refine wp_join_state_pure (α := BitVec 64) (fun lim' => (lim', ()))
      (fun lim' => 64 ≤ lim'.toNat ∧ lim'.toNat ≤ 2 ^ 62)
      (fun _ lim' ⟨hLimLo', hLimHi'⟩ => ?_) (fun _ hJLim2 => ?_)
    · refine wp_loop_inv
        (fun (prec, ()) ml =>
          0 < prec.toNat ∧ prec.toNat < 2 ^ 63 ∧
          ∃ (stCur : PoolState) (vEnc : AcbVal),
            stCur.Wf ∧ st.Extends stCur ∧ vEnc.contains (F.theta, (0 : CReal)) ∧
            (∀ w : CComplex, vEnc.contains w → evalZPolyC Pz w = (0, 0) →
              w = (F.theta, (0 : CReal))) ∧
            (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbAt stCur enc vEnc ⋆ AcbSlot ev ⋆
             WithDom (FmpzPolyAtCap stCur gView csG allocG) dVG ⋆
             WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆
             WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
             cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail) ml)
        (fun (prec, ()) _ => 2 ^ 63 - prec.toNat)
        (fun _ hJ => by
          wp_unfold; exact hJ (64#64, ()) m7 ⟨by decide, by decide, st, enc0, hStWf,
            PoolState.Extends.refl st, hEnc0Con, hEnc0Uniq, hm7Pack⟩)
        (fun _ ⟨prec, ⟨⟩⟩ ml ⟨hPrecPos, hPrecLt, stCur, vEnc, hStCurWf, hStExtCur,
          hVEncCon, hVEncUniq, hmL⟩ ih => ?_)
      wp_unfold; constructor
      · intro _hPrecLeLim
        refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmL), ?_⟩
        apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, stCur, csG, allocG, dVG, vEnc,
          WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆
          WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
          cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail, hStCurWf, by fperm hmL, ?_⟩
        dsimp only; intro rcEvG st1 vEvG mEvG _ hSt1Wf hStExtG
        have hStExt1 := PoolState.Extends.trans hStExtCur hStExtG
        constructor
        · intro _ hEvGCon hmEvG
          have hEvGVal : vEvG.1.contains (evalZPolyC csG (F.theta, (0 : CReal))).1 :=
            (hEvGCon (F.theta, (0 : CReal)) hVEncCon).1
          have hmEvG1 := rur_withDom_fmpzAtCap_mono_sep hStExtG (by framecalc using hmEvG :
            (WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆ _) mEvG)
          have hmEvG2 := rur_withDom_fmpzAtCap_mono_sep hStExtG (by framecalc using hmEvG1 :
            (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEvG)
          have hEvGReads : ArbReads st1 mEvG ev vEvG.1 := rur_arbReads_of_acbAt_fst
            (by framecalc using hmEvG2 : (AcbAt st1 ev vEvG ⋆ _) mEvG)
          have hmEvGPool := rur_arb_pool_unpack (by framecalc using hmEvG2 :
            (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) mEvG)
          have hRetGNe : evalRatPolyCReal G F.theta ≠ (0 : CReal) → Q (0#64, ()) mEvG := by
            intro hGneEv
            have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
              (by framecalc using hmEvG2 : (AcbAt st1 enc vEnc ⋆ _) mEvG)
            have hSl2 := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_acbAt_to_slot h)
              (by framecalc using hSl1 : (AcbAt st1 ev vEvG ⋆ _) mEvG)
            obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
              hExitPack (mCur := mEvG) hStExt1 (by framecalc using hSl2)
            exact hQ 0#64 st1 arRet mEvG (Or.inl rfl) hSt1Wf hStExt1 hArRetWf hArRetExt
              (fun _ => ⟨hGneEv, hSplitEval.1 hGneEv⟩) (fun h => absurd h (by decide)) hmRet
          wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
          apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
          refine ⟨st1, vEvG.1, _, hSt1Wf, hEvGReads, hmEvGPool, ?_⟩
          intro rcPosG hRcPosG _ hPosGSound; wp_unfold; constructor
          · intro hNz
            have h1 : rcPosG = 1#64 := by rcases hRcPosG with rfl | rfl; exact absurd rfl hNz; rfl
            exact hRetGNe (hGeq ▸ rur_d5_eval_pos_ne_zero hDenGPos (hPosGSound h1 _ hEvGVal))
          · intro _
            apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
            refine ⟨st1, vEvG.1, _, hSt1Wf, hEvGReads, hmEvGPool, ?_⟩
            intro rcNegG hRcNegG _ hNegGSound; wp_unfold; constructor
            · intro hNz
              have h1 : rcNegG = 1#64 := by
                rcases hRcNegG with rfl | rfl; exact absurd rfl hNz; rfl
              exact hRetGNe (hGeq ▸ rur_d5_eval_neg_ne_zero hDenGPos (hNegGSound h1 _ hEvGVal))
            · intro _
              have hmEvSlot1 := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_acbAt_to_slot h)
                (by framecalc using hmEvG2 : (AcbAt st1 ev vEvG ⋆ _) mEvG)
              refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmEvSlot1), ?_⟩
              apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, scrPtr, scrCap, st1, csQ, allocQ, dVQ, vEnc,
                WithDom (FmpzPolyAtCap st1 gView csG allocG) dVG ⋆
                WithDom (FmpzPolyAtCap st1 (nfPtr + 32#64) Pz allocPz) dPz ⋆
                cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail, hSt1Wf, by fperm hmEvSlot1, ?_⟩
              dsimp only; intro rcEvQ st2 vEvQ mEvQ _ hSt2Wf hStExtQ
              have hStExt2 := PoolState.Extends.trans hStExt1 hStExtQ
              constructor
              · intro _ hEvQCon hmEvQ
                have hEvQVal : vEvQ.1.contains (evalZPolyC csQ (F.theta, (0 : CReal))).1 :=
                  (hEvQCon (F.theta, (0 : CReal)) hVEncCon).1
                have hmEvQ1 := rur_withDom_fmpzAtCap_mono_sep hStExtQ (by framecalc using hmEvQ :
                  (WithDom (FmpzPolyAtCap st1 gView csG allocG) dVG ⋆ _) mEvQ)
                have hmEvQ2 := rur_withDom_fmpzAtCap_mono_sep hStExtQ (by framecalc using hmEvQ1 :
                  (WithDom (FmpzPolyAtCap st1 (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEvQ)
                have hEvQReads : ArbReads st2 mEvQ ev vEvQ.1 := rur_arbReads_of_acbAt_fst
                  (by framecalc using hmEvQ2 : (AcbAt st2 ev vEvQ ⋆ _) mEvQ)
                have hmEvQPool := rur_arb_pool_unpack (by framecalc using hmEvQ2 :
                  (ArbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) mEvQ)
                have hRetQNe : evalRatPolyCReal Qp F.theta ≠ (0 : CReal) → Q (1#64, ()) mEvQ := by
                  intro hQneEv
                  have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
                    (by framecalc using hmEvQ2 : (AcbAt st2 enc vEnc ⋆ _) mEvQ)
                  have hSl2 := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_acbAt_to_slot h)
                    (by framecalc using hSl1 : (AcbAt st2 ev vEvQ ⋆ _) mEvQ)
                  obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                    hExitPack (mCur := mEvQ) hStExt2 (by framecalc using hSl2)
                  exact hQ 1#64 st2 arRet mEvQ (Or.inr (Or.inl rfl)) hSt2Wf hStExt2 hArRetWf
                    hArRetExt (fun h => absurd h (by decide))
                    (fun _ => ⟨hQneEv, hSplitEval.2 hQneEv⟩) hmRet
                wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
                refine ⟨st2, vEvQ.1, _, hSt2Wf, hEvQReads, hmEvQPool, ?_⟩
                intro rcPosQ hRcPosQ _ hPosQSound; wp_unfold; constructor
                · intro hNz
                  have h1 : rcPosQ = 1#64 := by
                    rcases hRcPosQ with rfl | rfl; exact absurd rfl hNz; rfl
                  exact hRetQNe (hQeq ▸ rur_d5_eval_pos_ne_zero hDenQPos (hPosQSound h1 _ hEvQVal))
                · intro _
                  apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
                  refine ⟨st2, vEvQ.1, _, hSt2Wf, hEvQReads, hmEvQPool, ?_⟩
                  intro rcNegQ hRcNegQ _ hNegQSound; wp_unfold; constructor
                  · intro hNz
                    have h1 : rcNegQ = 1#64 := by
                      rcases hRcNegQ with rfl | rfl; exact absurd rfl hNz; rfl
                    exact hRetQNe
                      (hQeq ▸ rur_d5_eval_neg_ne_zero hDenQPos (hNegQSound h1 _ hEvQVal))
                  · intro _
                    have hmEvSlot2 := rur_sep_lift_l (P' := AcbSlot ev)
                      (fun _ h => rur_acbAt_to_slot h)
                      (by framecalc using hmEvQ2 : (AcbAt st2 ev vEvQ ⋆ _) mEvQ)
                    constructor
                    · intro _
                      have hSl1 := rur_sep_lift_l (P' := AcbSlot enc)
                        (fun _ h => rur_acbAt_to_slot h)
                        (by framecalc using hmEvSlot2 : (AcbAt st2 enc vEnc ⋆ _) mEvQ)
                      obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                        hExitPack (mCur := mEvQ) hStExt2 (by framecalc using hSl1)
                      exact hQ 2#64 st2 arRet mEvQ (Or.inr (Or.inr (Or.inl rfl))) hSt2Wf hStExt2
                        hArRetWf hArRetExt (fun h => absurd h (by decide))
                        (fun h => absurd h (by decide)) hmRet
                    · intro hNotGt
                      have hNotGtN : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat := by c0_grind
                      obtain ⟨_, hP2Pos, hP2Lt, hDec⟩ :=
                        rur_prec_double_bounds hPrecPos hLimHi' hNotGtN
                      refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmEvSlot2), ?_⟩
                      apply wp_call_of_spec; apply hRefine; dsimp only [vals, Arg.val]
                      have h32n : nfPtr + 32 = nfPtr + 32#64 := rfl
                      refine ⟨poolPtr, scrPtr, scrCap, st2, Pz, allocPz, dPz, vEnc,
                        (F.theta, (0 : CReal)), AcbSlot ev ⋆
                        WithDom (FmpzPolyAtCap st2 gView csG allocG) dVG ⋆
                        WithDom (FmpzPolyAtCap st2 qView csQ allocQ) dVQ ⋆
                        cell64 (qctxPtr + 8#64) arbPtr ⋆ Rtail,
                        hSt2Wf, hPzNe, hPzEv, hVEncCon, hVEncUniq,
                        by rw [h32n]; fperm hmEvSlot2, ?_⟩
                      dsimp only; intro rcRef st3 vEnc' m3 _ hSt3Wf hStExt3
                      have hStExt03 := PoolState.Extends.trans hStExt2 hStExt3
                      constructor
                      · intro _ hCon' hUniq' hm3; rw [h32n] at hm3
                        have hm3a := rur_withDom_fmpzAtCap_mono_sep hStExt3
                          (by framecalc using hm3 :
                            (WithDom (FmpzPolyAtCap st2 gView csG allocG) dVG ⋆ _) m3)
                        have hm3b := rur_withDom_fmpzAtCap_mono_sep hStExt3
                          (by framecalc using hm3a :
                            (WithDom (FmpzPolyAtCap st2 qView csQ allocQ) dVQ ⋆ _) m3)
                        wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                        exact ih (prec <<< (1 : BitVec 64), ()) m3 hDec
                          ⟨hP2Pos, hP2Lt, st3, vEnc', hSt3Wf, hStExt03, hCon', hUniq',
                            by fperm hm3b⟩
                      · intro _ hm3; rw [h32n] at hm3
                        have hm3a := rur_withDom_fmpzAtCap_mono_sep hStExt3
                          (by framecalc using hm3 :
                            (WithDom (FmpzPolyAtCap st2 gView csG allocG) dVG ⋆ _) m3)
                        have hm3b := rur_withDom_fmpzAtCap_mono_sep hStExt3
                          (by framecalc using hm3a :
                            (WithDom (FmpzPolyAtCap st2 qView csQ allocQ) dVQ ⋆ _) m3)
                        wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                        obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                          hExitPack (mCur := m3) hStExt03 (by framecalc using hm3b)
                        exact hQ 3#64 st3 arRet m3 (Or.inr (Or.inr (Or.inr rfl))) hSt3Wf hStExt03
                          hArRetWf hArRetExt (fun h => absurd h (by decide))
                          (fun h => absurd h (by decide)) hmRet
              · intro _ hmEvQ; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                have hmEvQ1 := rur_withDom_fmpzAtCap_mono_sep hStExtQ (by framecalc using hmEvQ :
                  (WithDom (FmpzPolyAtCap st1 gView csG allocG) dVG ⋆ _) mEvQ)
                have hmEvQ2 := rur_withDom_fmpzAtCap_mono_sep hStExtQ (by framecalc using hmEvQ1 :
                  (WithDom (FmpzPolyAtCap st1 (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEvQ)
                have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
                  (by framecalc using hmEvQ2 : (AcbAt st2 enc vEnc ⋆ _) mEvQ)
                obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                  hExitPack (mCur := mEvQ) hStExt2 (by framecalc using hSl1)
                exact hQ 3#64 st2 arRet mEvQ (Or.inr (Or.inr (Or.inr rfl))) hSt2Wf hStExt2
                  hArRetWf hArRetExt (fun h => absurd h (by decide))
                  (fun h => absurd h (by decide)) hmRet
        · intro _ hmEvG; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          have hmEvG1 := rur_withDom_fmpzAtCap_mono_sep hStExtG (by framecalc using hmEvG :
            (WithDom (FmpzPolyAtCap stCur qView csQ allocQ) dVQ ⋆ _) mEvG)
          have hmEvG2 := rur_withDom_fmpzAtCap_mono_sep hStExtG (by framecalc using hmEvG1 :
            (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEvG)
          have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
            (by framecalc using hmEvG2 : (AcbAt st1 enc vEnc ⋆ _) mEvG)
          obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
            hExitPack (mCur := mEvG) hStExt1 (by framecalc using hSl1)
          exact hQ 3#64 st1 arRet mEvG (Or.inr (Or.inr (Or.inr rfl))) hSt1Wf hStExt1 hArRetWf
            hArRetExt (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmRet
      · intro _hPrecGtLim
        have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
          (by framecalc using hmL : (AcbAt stCur enc vEnc ⋆ _) ml)
        obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
          hExitPack (mCur := ml) hStExtCur (by framecalc using hSl1)
        exact hQ 2#64 stCur arRet ml (Or.inr (Or.inr (Or.inl rfl))) hStCurWf hStExtCur hArRetWf
          hArRetExt (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmRet
    · wp_unfold; constructor
      · intro _; exact hJLim2 0x4000000000000000#64 ⟨by decide, by decide⟩
      · intro hLe; exact hJLim2 lim ⟨hLimLo, by c0_grind⟩
  · wp_unfold; constructor
    · intro _; exact hJLim 64#64 (by decide)
    · intro hGe; exact hJLim maxPrec (by c0_grind)

/-! ## 2. Function 5: `brep_rur_eval_sgn_wp` -/

private theorem rur_eval_sgn_early_oom_retire
    {st : PoolState} {ar ar3 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr aPtr
      numView enc ev oldSgn : BitVec 64}
    {scrCap : Nat} {F : RurFieldModel} {A : FmpqPoly} {dA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAr3Wf : ar3.Wf) (hArExt3 : ar.Extends ar3) (hScrCapLt : scrCap < 2 ^ 58)
    (hm3 : (FlintArenaAt arenaPtr ar3 ⋆ rurOptRegion ev 80 ⋆ rurOptRegion enc 80 ⋆
      rurOptRegion numView 24 ⋆
      cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
      cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAt st aPtr A) dA ⋆ R) m3) :
    ∃ ar6 : ArenaState, ar6.Wf ∧ ar.Extends ar6 ∧
      (QqbarCtxAt qctxPtr st ar6 scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAt st aPtr A) dA ⋆ R) m3 := by
  obtain ⟨ar4, hW4, hE4, h4⟩ := rur_arena_absorb_optRegion (by decide : 80 ≤ 2 ^ 64) hAr3Wf
    (by framecalc using hm3 : (FlintArenaAt arenaPtr ar3 ⋆ rurOptRegion ev 80 ⋆ _) m3)
  obtain ⟨ar5, hW5, hE5, h5⟩ := rur_arena_absorb_optRegion (by decide : 80 ≤ 2 ^ 64) hW4
    (by framecalc using h4 : (FlintArenaAt arenaPtr ar4 ⋆ rurOptRegion enc 80 ⋆ _) m3)
  obtain ⟨ar6, hW6, hE6, h6⟩ := rur_arena_absorb_optRegion (by decide : 24 ≤ 2 ^ 64) hW5
    (by framecalc using h5 : (FlintArenaAt arenaPtr ar5 ⋆ rurOptRegion numView 24 ⋆ _) m3)
  have hCtx := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st) (ar := ar6) (m := m3) hScrCapLt
    (by unfold FlintPolyCtxPtrs; framecalc using h6)
  exact ⟨ar6, hW6, ArenaState.Extends.trans hArExt3
    (ArenaState.Extends.trans hE4 (ArenaState.Extends.trans hE5 hE6)), by fperm hCtx⟩

private theorem rur_eval_sgn_exit_pack
    {st stCur : PoolState} {ar ar3 : ArenaState}
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr aPtr
      numView enc ev cPtr hd sgnV : BitVec 64}
    {scrCap den allocA allocPz : Nat}
    {F : RurFieldModel} {A : FmpqPoly} {cs Pz : FmpzPoly} {enc0 : AcbVal}
    {dA dPz : BitVec 64 → Prop} {R : Mem 64 → Prop} {mCur : Mem 64}
    (hAr3Wf : ar3.Wf) (hArExt3 : ar.Extends ar3) (hScrCapLt : scrCap < 2 ^ 58)
    (hExtCur : st.Extends stCur)
    (hDenPos : 0 < den) (hCsNorm : zPolyIsNormal cs)
    (hCsZero : cs = [] → den = 1) (hCsGcd : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hAeq : A = qPolyOfZPoly cs den) (hHdDen : BigInt.Denotes st hd (den : Int))
    (hAllocPos : 0 < allocA) (hAllocLt : allocA < 2 ^ 58)
    (hDomAEq : ∀ k, dA k ↔ inRange aPtr 32 k ∨ inRange cPtr (8 * allocA) k)
    (hDisj : ∀ k, ¬ (inRange numView 24 k ∧ inRange cPtr (8 * allocA) k))
    (hWf : RurFieldAlgebraWf F) (hPzNe : Pz ≠ [])
    (hPzEv : evalZPolyC Pz (F.theta, (0 : CReal)) = (0, 0))
    (hEnc0Con : enc0.contains (F.theta, (0 : CReal)))
    (hEnc0Uniq : ∀ w : CComplex, enc0.contains w → evalZPolyC Pz w = (0, 0) →
      w = (F.theta, (0 : CReal)))
    (hmCur : (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆
      AcbSlot enc ⋆ AcbSlot ev ⋆
      WithDom (FmpzPolyAtCap stCur numView cs allocA)
        (fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k) ⋆
      WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
      cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr sgnV ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar3 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
       BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
       cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R)) mCur) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ BrepRurFieldAt stCur nfPtr F ⋆
       cell64 sgnPtr sgnV ⋆ WithDom (FmpqPolyAt stCur aPtr A) dA ⋆ R) mCur := by
  have hRest := rur_restore_num_view_dom (m := mCur) hExtCur hDenPos hCsNorm hCsZero hCsGcd hAeq
    hHdDen hAllocPos hAllocLt hDomAEq hDisj (by framecalc using hmCur)
  have hRet1 := arena_absorb_region (by decide : 24 ≤ 2 ^ 64)
    (by framecalc using hRest : (FlintArenaAt arenaPtr ar3 ⋆ region numView 24 ⋆ _) mCur)
  obtain ⟨arRet, hW, hE, hPack⟩ := rur_arb_nf_repack
    (ar := ar) (arCur := ar3.retire (inRange numView 24)) (mCur := mCur)
    (ArenaState.Wf.retire hAr3Wf) (ArenaState.Extends.trans hArExt3 (ArenaState.Extends.retire _ _))
    hScrCapLt hExtCur hWf hPzNe hPzEv hEnc0Con hEnc0Uniq (by framecalc using hRet1)
  exact ⟨arRet, hW, hE, by fperm hPack⟩

public theorem brep_rur_eval_sgn_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hArbNeg : Γ.Has "arb_is_negative" arbIsNegativeFullSpec)
    (hEvalAcb : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, brepRurEvalSgnSpec xs m Q X → Func.wp Γ brep_rur_eval_sgn.body xs m Q X := by
  dsimp [brep_rur_eval_sgn]
  rintro ⟨qctxPtr, nfPtr, sgnPtr, aPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, A, dA, oldSgn, R,
     hStWf, hArWf, hScrPos, hScrFit, _hAnorm, hm, hQ⟩
  obtain ⟨hALt, hLdALen⟩ := rur_fmpqPolyAt_load_len
    (withDom_elim (by framecalc using hm : (WithDom (FmpqPolyAt st aPtr A) dA ⋆ _) m))
  have hALenNat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_rur_eval_sgn_body; wp_unfold
  refine ⟨BitVec.ofNat 64 A.length, hLdALen, ?_⟩
  constructor
  · intro hLen0
    have hAnil : A = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hLen0; rwa [hALenNat] at this)
    have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    obtain ⟨hst, hm'⟩ := store_cell64 0#64 (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
    exact ⟨hst, hQ 1#64 0#64 st ar _ (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st) hArWf
      (ArenaState.Extends.refl ar) (fun _ => rur_sgn_tri_zero (by rw [hAnil]; rfl))
      (by rw [hSext0]; fperm hm')⟩
  · intro hLenNe0
    obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hFlatQ⟩ := rur_qqbarCtx_unpack_ptrs
      (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
    have hFlat0 : (FlintArenaAt arenaPtr ar ⋆
        (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
         BrepRurFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
         WithDom (FmpqPolyAt st aPtr A) dA ⋆ R)) m := by
      unfold FlintPolyCtxPtrs at hFlatQ; fperm hFlatQ
    refine ⟨polyPtr, loadVal_cell64 (by framecalc using hFlat0),
      poolPtr, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
    constructor
    · intro hLen1
      have hALen1 : A.length = 1 := by
        have := congrArg BitVec.toNat hLen1
        rw [hALenNat] at this; exact this
      obtain ⟨cs, den, cPtr, hd, hs, tail, hDenPos, hCsNorm, _, _, hAeq, hHsLen, _,
        hHsDen, _, _, hUnpA⟩ := rur_unpack_withDom_fmpqAt
          (by framecalc using hm : (WithDom (FmpqPolyAt st aPtr A) dA ⋆ _) m)
      have hCsLen1 : cs.length = 1 := by
        have hEq := qPolyOfZPoly_length hCsNorm hDenPos; rw [← hAeq, hALen1] at hEq; exact hEq.symm
      match cs, hs, hCsLen1, hHsLen with
      | [c0], [h0], _, _ =>
        have hc0Ne : c0 ≠ 0 := by
          intro h0z; subst h0z; simp [zPolyIsNormal, zPolyNormalise] at hCsNorm
        have hDen0 : BigInt.Denotes st h0 c0 := hHsDen.1
        have hLdCptr : loadVal m i64 aPtr = some cPtr := loadVal_cell64 (by framecalc using hUnpA)
        have hLdH0 : loadVal m i64 (cPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8) = some h0 := by
          have hC0 : cPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8 = cPtr := by
            have h0z : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
            rw [h0z, BitVec.add_zero]
          rw [hC0]
          have hArr : (array64 cPtr ([h0] ++ tail) ⋆
              (cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
               cell64 (aPtr + 16#64) (BitVec.ofNat 64 [c0].length) ⋆
               cell64 (aPtr + 24#64) (BitVec.ofNat 64 ([h0].length + tail.length)) ⋆
               QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
               cell64 sgnPtr oldSgn ⋆ R)) m := by fperm hUnpA
          simp only [List.singleton_append, array64] at hArr
          exact loadVal_cell64 (by framecalc using hArr)
        refine ⟨cPtr, hLdCptr, h0, hLdH0, ?_⟩
        have hConst := rur_sgn_const_of_int (F := F) hDenPos hc0Ne
        rw [← hAeq] at hConst
        refine wp_join_state_pure (α := BitVec 32) (fun v => (v, ()))
          (fun v => if c0 < 0 then v = (-1 : BitVec 32) else v = 1#32)
          (fun _ v hv => ?_) (fun _ hJ => ?_)
        · by_cases hneg : c0 < 0
          · simp only [hneg, ↓reduceIte] at hv; subst hv
            have hSext : BitVec.signExtend 64 (-1 : BitVec 32) = BitVec.ofInt 64 (-1) := by
              decide
            obtain ⟨hst, hm'⟩ := store_cell64 (BitVec.ofInt 64 (-1))
              (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
            wp_unfold
            exact ⟨hst, hQ 1#64 (BitVec.ofInt 64 (-1)) st ar _ (Or.inr (Or.inl rfl)) hStWf
              (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
              (fun _ => rur_sgn_tri_neg (hConst.1 hneg)) (by rw [hSext]; fperm hm')⟩
          · simp only [hneg, ↓reduceIte] at hv; subst hv
            have hSext : BitVec.signExtend 64 (1#32 : BitVec 32) = 1#64 := by decide
            obtain ⟨hst, hm'⟩ := store_cell64 1#64
              (by framecalc using hm : (cell64 sgnPtr oldSgn ⋆ _) m)
            wp_unfold
            exact ⟨hst, hQ 1#64 1#64 st ar _ (Or.inr (Or.inl rfl)) hStWf
              (PoolState.Extends.refl st) hArWf (ArenaState.Extends.refl ar)
              (fun _ => rur_sgn_tri_pos (hConst.2 hneg)) (by rw [hSext]; fperm hm')⟩
        · apply wp_call_of_spec; apply hIsNeg; dsimp only [vals, Arg.val]
          refine ⟨st, c0, _, hStWf, hDen0, by framecalc using hFlat0, ?_⟩
          dsimp only; wp_unfold
          by_cases hneg : c0 < 0
          · simp only [hneg, ↓reduceIte]
            refine ⟨fun _ => hJ (-1 : BitVec 32) (by simp [hneg]),
              fun h0 => absurd h0 (by decide)⟩
          · simp only [hneg, ↓reduceIte]
            refine ⟨fun h0 => absurd h0 (by decide), fun _ => hJ 1#32 (by simp [hneg])⟩
    · intro hLenNe1
      have hALenPos : 0 < A.length := by
        apply Classical.byContradiction; intro h0
        have ha0 : A.length = 0 := by omega
        exact hLenNe0 (by rw [ha0]; rfl)
      let Rbase : Mem 64 → Prop :=
        cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
        BrepRurFieldAt st nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
        WithDom (FmpqPolyAt st aPtr A) dA ⋆ R
      have hal24 :
          (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8
            = 24 := rfl
      have hal80 :
          (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8
            = 80 := rfl
      refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar, Rbase, hArWf, by dsimp only [Rbase]; fperm hFlat0, ?_⟩
      dsimp only; intro numView m1 hAl1; rw [hal24] at hAl1
      obtain ⟨ar1, hAr1Wf, hArExt1, hm1⟩ :=
        rur_alloc_opt_step hArWf (ArenaState.Extends.refl ar) hAl1
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar1, rurOptRegion numView 24 ⋆ Rbase, hAr1Wf, by fperm hm1, ?_⟩
      dsimp only; intro enc m2 hAl2; rw [hal80] at hAl2
      obtain ⟨ar2, hAr2Wf, hArExt2, hm2⟩ := rur_alloc_opt_step hAr1Wf hArExt1 hAl2
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar2, rurOptRegion enc 80 ⋆ rurOptRegion numView 24 ⋆ Rbase, hAr2Wf, by fperm hm2, ?_⟩
      dsimp only; intro ev m3 hAl3; rw [hal80] at hAl3
      obtain ⟨ar3, hAr3Wf, hArExt3, hm3⟩ := rur_alloc_opt_step hAr2Wf hArExt2 hAl3
      dsimp only [Rbase] at hm3
      have hEarlyOom : Q (0#64, ()) m3 := by
        obtain ⟨ar6, hAr6Wf, hArExt06, h6⟩ := rur_eval_sgn_early_oom_retire
          (aPtr := aPtr) (numView := numView) (enc := enc) (ev := ev)
          (A := A) (dA := dA) (sgnPtr := sgnPtr) (oldSgn := oldSgn)
          hAr3Wf hArExt3 hScrCapLt (by fperm hm3)
        exact hQ 0#64 oldSgn st ar6 m3 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
          hAr6Wf hArExt06 (fun h => absurd h (by decide)) h6
      wp_unfold; refine ⟨fun _ => hEarlyOom, fun hNvNe =>
        ⟨fun _ => hEarlyOom, fun hEncNe => ⟨fun _ => hEarlyOom, fun hEvNe => ?_⟩⟩⟩
      have hNvNe' : numView ≠ 0#64 := hNvNe
      have hEncNe' : enc ≠ 0#64 := hEncNe
      have hEvNe' : ev ≠ 0#64 := hEvNe
      unfold rurOptRegion at hm3
      simp only [hNvNe', hEncNe', hEvNe', ↓reduceIte] at hm3
      obtain ⟨Pz, enc0, hWf, hPzNe, hPzEv, hEnc0Con, hEnc0Uniq, hm3Nf⟩ := rur_fieldAt_unpack_full
        (by framecalc using hm3 : (BrepRurFieldAt st nfPtr F ⋆ _) m3)
      obtain ⟨cs, den, cPtr, hd, hs, tail, hDenPos, hCsNorm, hCsZero, hCsGcd, hAeq,
        hHsLen, hAllocLt, hHsDen, hHdDen, hDomAEq, hm3A⟩ := rur_unpack_withDom_fmpqAt
          (by framecalc using hm3Nf : (WithDom (FmpqPolyAt st aPtr A) dA ⋆ _) m3)
      let allocA := hs.length + tail.length
      have hCsLenEq : A.length = cs.length := by rw [hAeq, qPolyOfZPoly_length hCsNorm hDenPos]
      have hAllocPos : 0 < allocA := by omega
      have hLdCptr : loadVal m3 i64 aPtr = some cPtr := loadVal_cell64 (by framecalc using hm3A)
      obtain ⟨hst0, _, hst1, hLdAl, hst2, hDisj, hm4⟩ :=
        rur_borrow_num_view (allocA := allocA) hCsNorm hHsLen rfl hAllocLt hHsDen
          (by framecalc using hm3A : (region numView 24 ⋆ array64 cPtr (hs ++ tail) ⋆
            cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
            cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ _) m3)
      let m4 := storeMem (storeMem (storeMem m3 i64 numView cPtr) i64 (numView + 8#64)
        (BitVec.ofNat 64 cs.length)) i64 (numView + 16#64) (BitVec.ofNat 64 allocA)
      let dV : BitVec 64 → Prop := fun k => inRange numView 24 k ∨ inRange cPtr (8 * allocA) k
      obtain ⟨allocPz, dPz, hmPzDom⟩ := rur_fmpzPolyAt_to_withDom_atCap (by
        dsimp only [m4, dV]; framecalc using hm4 : (FmpzPolyAt st (nfPtr + 32#64) Pz ⋆ _) m4)
      have hmEncSlot := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_region80_to_acbSlot h)
        (by framecalc using hmPzDom : (region enc 80 ⋆ _) m4)
      have hmEvSlot := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_region80_to_acbSlot h)
        (by framecalc using hmEncSlot : (region ev 80 ⋆ _) m4)
      have h56n : nfPtr + 56 = nfPtr + 56#64 := rfl
      refine ⟨cPtr, hLdCptr, hst0, ?_⟩
      rw [hCsLenEq]
      refine ⟨hst1, BitVec.ofNat 64 allocA, hLdAl, hst2, ?_⟩
      apply wp_call_of_spec; apply hAcbSet; dsimp only [vals, Arg.val]
      refine ⟨st, enc0,
        AcbSlot ev ⋆ WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
        FmpqPolyAt st nfPtr F.minPoly ⋆
        BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
        cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        WithDom (FmpzPolyAtCap st numView cs allocA) dV ⋆ FlintArenaAt arenaPtr ar3 ⋆
        cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        region scrPtr scrCap ⋆ cell64 sgnPtr oldSgn ⋆
        cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R,
        hStWf, by rw [h56n]; fperm hmEvSlot, ?_⟩
      dsimp only; intro m5 hm5; rw [h56n] at hm5
      let tailFrame : Mem 64 → Prop :=
        cell64 qctxPtr polyPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
        FlintArenaAt arenaPtr ar3 ⋆ FmpqPolyAt st nfPtr F.minPoly ⋆ AcbAt st (nfPtr + 56#64) enc0 ⋆
        BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
        cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
        cell64 aPtr cPtr ⋆ cell64 (aPtr + 8#64) hd ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆ R
      have hm5Pack : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
          WithDom (FmpzPolyAtCap st numView cs allocA) dV ⋆
          WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
          cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr oldSgn ⋆ tailFrame) m5 := by
        have h0 : ((cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
            BiPool.At poolPtr st ⋆ region scrPtr scrCap) ⋆
            (AcbAt st enc enc0 ⋆ AcbSlot ev ⋆
             WithDom (FmpzPolyAtCap st numView cs allocA) dV ⋆
             WithDom (FmpzPolyAtCap st (nfPtr + 32#64) Pz allocPz) dPz ⋆
             cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr oldSgn ⋆ tailFrame)) m5 := by
          dsimp only [tailFrame]; fperm hm5
        have h1 := rur_sep_lift_l (P' := ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap)
          (fun _ h => ⟨hScrCapLt, hScrPos, hScrFit, h⟩) h0
        fperm h1
      have hExitPack : ∀ {stCur : PoolState} {sgnV : BitVec 64} {mCur : Mem 64},
          st.Extends stCur →
          (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbSlot enc ⋆ AcbSlot ev ⋆
           WithDom (FmpzPolyAtCap stCur numView cs allocA) dV ⋆
           WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
           cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr sgnV ⋆ tailFrame) mCur →
          ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
            (QqbarCtxAt qctxPtr stCur arRet scrPtr scrCap ⋆ BrepRurFieldAt stCur nfPtr F ⋆
             cell64 sgnPtr sgnV ⋆ WithDom (FmpqPolyAt stCur aPtr A) dA ⋆ R) mCur :=
        fun hExtCur hmCur => rur_eval_sgn_exit_pack hAr3Wf hArExt3 hScrCapLt hExtCur
          hDenPos hCsNorm hCsZero hCsGcd hAeq hHdDen hAllocPos hAllocLt hDomAEq hDisj
          hWf hPzNe hPzEv hEnc0Con hEnc0Uniq hmCur
      generalize tailFrame = Rtail at hm5Pack hExitPack
      refine wp_join_state_pure (α := BitVec 64) (fun lim => (lim, ()))
        (fun lim => 64 ≤ lim.toNat) (fun _ lim hLimLo => ?_) (fun _ hJLim => ?_)
      · refine wp_join_state_pure (α := BitVec 64) (fun lim' => (lim', ()))
          (fun lim' => 64 ≤ lim'.toNat ∧ lim'.toNat ≤ 2 ^ 62)
          (fun _ lim' ⟨hLimLo', hLimHi'⟩ => ?_) (fun _ hJLim2 => ?_)
        · refine wp_loop_inv
            (fun (prec, ()) ml =>
              0 < prec.toNat ∧ prec.toNat < 2 ^ 63 ∧
              ∃ (stCur : PoolState) (vEnc : AcbVal),
                stCur.Wf ∧ st.Extends stCur ∧ vEnc.contains (F.theta, (0 : CReal)) ∧
                (∀ w : CComplex, vEnc.contains w → evalZPolyC Pz w = (0, 0) →
                  w = (F.theta, (0 : CReal))) ∧
                (ArbCtxPtrs arbPtr poolPtr stCur scrPtr scrCap ⋆ AcbAt stCur enc vEnc ⋆ AcbSlot ev ⋆
                 WithDom (FmpzPolyAtCap stCur numView cs allocA) dV ⋆
                 WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
                 cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr oldSgn ⋆ Rtail) ml)
            (fun (prec, ()) _ => 2 ^ 63 - prec.toNat)
            (fun _ hJ => by
              wp_unfold; exact hJ (64#64, ()) m5 ⟨by decide, by decide, st, enc0, hStWf,
                PoolState.Extends.refl st, hEnc0Con, hEnc0Uniq, hm5Pack⟩)
            (fun _ ⟨prec, ⟨⟩⟩ ml ⟨hPrecPos, hPrecLt, stCur, vEnc, hStCurWf, hStExtCur,
              hVEncCon, hVEncUniq, hmL⟩ ih => ?_)
          wp_unfold; constructor
          · intro _hPrecLeLim
            refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmL), ?_⟩
            apply wp_call_of_spec; apply hEvalAcb; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, scrPtr, scrCap, stCur, cs, allocA, dV, vEnc,
              WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆
              cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr oldSgn ⋆ Rtail,
              hStCurWf, by fperm hmL, ?_⟩
            dsimp only; intro rcEv st1 vEv mEv _ hSt1Wf hStExt1
            have hStExt01 := PoolState.Extends.trans hStExtCur hStExt1
            constructor
            · intro _ hEvCon hmEv
              have hEvVal : vEv.1.contains (evalZPolyC cs (F.theta, (0 : CReal))).1 :=
                (hEvCon (F.theta, (0 : CReal)) hVEncCon).1
              have hmEv1 := rur_withDom_fmpzAtCap_mono_sep hStExt1 (by framecalc using hmEv :
                (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEv)
              have hEvReads : ArbReads st1 mEv ev vEv.1 := rur_arbReads_of_acbAt_fst
                (by framecalc using hmEv1 : (AcbAt st1 ev vEv ⋆ _) mEv)
              have hmEvPool := rur_arb_pool_unpack (by framecalc using hmEv1 :
                (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) mEv)
              wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
              apply wp_call_of_spec; apply hArbPos; dsimp only [vals, Arg.val]
              refine ⟨st1, vEv.1, _, hSt1Wf, hEvReads, hmEvPool, ?_⟩
              intro rcPos hRcPos _ hPosSound; wp_unfold; constructor
              · intro hNz
                have h1 : rcPos = 1#64 := by rcases hRcPos with rfl | rfl; exact absurd rfl hNz; rfl
                have hPosA : (0 : CReal) < evalRatPolyCReal A F.theta :=
                  hAeq ▸ rur_sgn_of_pos_num hDenPos (hPosSound h1 _ hEvVal)
                have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
                  (by framecalc using hmEv1 : (AcbAt st1 enc vEnc ⋆ _) mEv)
                have hSl2 := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_acbAt_to_slot h)
                  (by framecalc using hSl1 : (AcbAt st1 ev vEv ⋆ _) mEv)
                have hSext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
                obtain ⟨hst, hmS⟩ := store_cell64 1#64
                  (by framecalc using hSl2 : (cell64 sgnPtr oldSgn ⋆ _) mEv)
                obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                  hExitPack (sgnV := 1#64) (mCur := storeMem mEv i64 sgnPtr 1#64) hStExt01
                    (by framecalc using hmS)
                exact ⟨hst, hQ 1#64 1#64 st1 arRet _ (Or.inr (Or.inl rfl)) hSt1Wf hStExt01
                  hArRetWf hArRetExt (fun _ => rur_sgn_tri_pos hPosA) (by rw [hSext1]; exact hmRet)⟩
              · intro _
                apply wp_call_of_spec; apply hArbNeg; dsimp only [vals, Arg.val]
                refine ⟨st1, vEv.1, _, hSt1Wf, hEvReads, hmEvPool, ?_⟩
                intro rcNeg hRcNeg _ hNegSound; wp_unfold; constructor
                · intro hNz
                  have h1 : rcNeg = 1#64 := by
                    rcases hRcNeg with rfl | rfl; exact absurd rfl hNz; rfl
                  have hNegA : evalRatPolyCReal A F.theta < (0 : CReal) :=
                    hAeq ▸ rur_sgn_of_neg_num hDenPos (hNegSound h1 _ hEvVal)
                  have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
                    (by framecalc using hmEv1 : (AcbAt st1 enc vEnc ⋆ _) mEv)
                  have hSl2 := rur_sep_lift_l (P' := AcbSlot ev) (fun _ h => rur_acbAt_to_slot h)
                    (by framecalc using hSl1 : (AcbAt st1 ev vEv ⋆ _) mEv)
                  have hSextM1 : BitVec.signExtend 64 (-1 : BitVec 32) =
                      BitVec.ofInt 64 (-1) := by decide
                  obtain ⟨hst, hmS⟩ := store_cell64 (BitVec.ofInt 64 (-1))
                    (by framecalc using hSl2 : (cell64 sgnPtr oldSgn ⋆ _) mEv)
                  obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                    hExitPack (sgnV := BitVec.ofInt 64 (-1))
                      (mCur := storeMem mEv i64 sgnPtr (BitVec.ofInt 64 (-1))) hStExt01
                      (by framecalc using hmS)
                  exact ⟨hst, hQ 1#64 (BitVec.ofInt 64 (-1)) st1 arRet _ (Or.inr (Or.inl rfl))
                    hSt1Wf hStExt01 hArRetWf hArRetExt (fun _ => rur_sgn_tri_neg hNegA)
                    (by rw [hSextM1]; exact hmRet)⟩
                · intro _
                  have hmEvSlot1 := rur_sep_lift_l (P' := AcbSlot ev)
                    (fun _ h => rur_acbAt_to_slot h)
                    (by framecalc using hmEv1 : (AcbAt st1 ev vEv ⋆ _) mEv)
                  constructor
                  · intro _
                    have hSl1 := rur_sep_lift_l (P' := AcbSlot enc)
                      (fun _ h => rur_acbAt_to_slot h)
                      (by framecalc using hmEvSlot1 : (AcbAt st1 enc vEnc ⋆ _) mEv)
                    obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                      hExitPack (sgnV := oldSgn) (mCur := mEv) hStExt01 (by framecalc using hSl1)
                    exact hQ 2#64 oldSgn st1 arRet mEv (Or.inr (Or.inr rfl)) hSt1Wf hStExt01
                      hArRetWf hArRetExt (fun h => absurd h (by decide)) hmRet
                  · intro hNotGt
                    have hNotGtN : ¬ (lim' >>> (1 : BitVec 64)).toNat < prec.toNat := by c0_grind
                    obtain ⟨_, hP2Pos, hP2Lt, hDec⟩ :=
                      rur_prec_double_bounds hPrecPos hLimHi' hNotGtN
                    refine ⟨arbPtr, loadVal_cell64 (by framecalc using hmEvSlot1), ?_⟩
                    apply wp_call_of_spec; apply hRefine; dsimp only [vals, Arg.val]
                    have h32n : nfPtr + 32 = nfPtr + 32#64 := rfl
                    refine ⟨poolPtr, scrPtr, scrCap, st1, Pz, allocPz, dPz, vEnc,
                      (F.theta, (0 : CReal)), AcbSlot ev ⋆
                      WithDom (FmpzPolyAtCap st1 numView cs allocA) dV ⋆
                      cell64 (qctxPtr + 8#64) arbPtr ⋆ cell64 sgnPtr oldSgn ⋆ Rtail,
                      hSt1Wf, hPzNe, hPzEv, hVEncCon, hVEncUniq,
                      by rw [h32n]; fperm hmEvSlot1, ?_⟩
                    dsimp only; intro rcRef st2 vEnc' m2 _ hSt2Wf hStExt2
                    have hStExt02 := PoolState.Extends.trans hStExt01 hStExt2
                    constructor
                    · intro _ hCon' hUniq' hm2; rw [h32n] at hm2
                      have hm2a := rur_withDom_fmpzAtCap_mono_sep hStExt2
                        (by framecalc using hm2 :
                          (WithDom (FmpzPolyAtCap st1 numView cs allocA) dV ⋆ _) m2)
                      wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                      exact ih (prec <<< (1 : BitVec 64), ()) m2 hDec
                        ⟨hP2Pos, hP2Lt, st2, vEnc', hSt2Wf, hStExt02, hCon', hUniq', by fperm hm2a⟩
                    · intro _ hm2; rw [h32n] at hm2
                      have hm2a := rur_withDom_fmpzAtCap_mono_sep hStExt2
                        (by framecalc using hm2 :
                          (WithDom (FmpzPolyAtCap st1 numView cs allocA) dV ⋆ _) m2)
                      wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                      obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                        hExitPack (sgnV := oldSgn) (mCur := m2) hStExt02 (by framecalc using hm2a)
                      exact hQ 0#64 oldSgn st2 arRet m2 (Or.inl rfl) hSt2Wf hStExt02 hArRetWf
                        hArRetExt (fun h => absurd h (by decide)) hmRet
            · intro _ hmEv; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
              have hmEv1 := rur_withDom_fmpzAtCap_mono_sep hStExt1 (by framecalc using hmEv :
                (WithDom (FmpzPolyAtCap stCur (nfPtr + 32#64) Pz allocPz) dPz ⋆ _) mEv)
              have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
                (by framecalc using hmEv1 : (AcbAt st1 enc vEnc ⋆ _) mEv)
              obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
                hExitPack (sgnV := oldSgn) (mCur := mEv) hStExt01 (by framecalc using hSl1)
              exact hQ 0#64 oldSgn st1 arRet mEv (Or.inl rfl) hSt1Wf hStExt01 hArRetWf hArRetExt
                (fun h => absurd h (by decide)) hmRet
          · intro _hPrecGtLim
            have hSl1 := rur_sep_lift_l (P' := AcbSlot enc) (fun _ h => rur_acbAt_to_slot h)
              (by framecalc using hmL : (AcbAt stCur enc vEnc ⋆ _) ml)
            obtain ⟨arRet, hArRetWf, hArRetExt, hmRet⟩ :=
              hExitPack (sgnV := oldSgn) (mCur := ml) hStExtCur (by framecalc using hSl1)
            exact hQ 2#64 oldSgn stCur arRet ml (Or.inr (Or.inr rfl)) hStCurWf hStExtCur hArRetWf
              hArRetExt (fun h => absurd h (by decide)) hmRet
        · wp_unfold; constructor
          · intro _; exact hJLim2 0x4000000000000000#64 ⟨by decide, by decide⟩
          · intro hLe; exact hJLim2 lim ⟨hLimLo, by c0_grind⟩
      · wp_unfold; constructor
        · intro _; exact hJLim 64#64 (by decide)
        · intro hGe; exact hJLim maxPrec (by c0_grind)

/-! ## 3. Function 6: `brep_nf_prim_sgn_wp` -/

private theorem rur_prim_sgn_repack_ctx
    {qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr nfPtr sgnPtr gPtr : BitVec 64}
    {scrCap allocM allocG : Nat} {st st1 : PoolState} {ar1 : ArenaState}
    {F : RurFieldModel} {Pz : FmpzPoly} {G : FmpqPoly}
    {dM dG : BitVec 64 → Prop} {sgn1 : BitVec 64} {Extra R : Mem 64 → Prop} {m1 : Mem 64}
    (hScrCapLt : scrCap < 2 ^ 58) (hWf : RurFieldAlgebraWf F) (hExt1 : st.Extends st1)
    (hm1 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
      WithDom (FmpqPolyAtCap st1 nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
      cell64 sgnPtr sgn1 ⋆ WithDom (FmpqPolyAtCap st1 gPtr G allocG) dG ⋆
      (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
       cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap) ⋆
      Extra ⋆ R) m1) :
    (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ BrepRurFieldAt st1 nfPtr F ⋆
     cell64 sgnPtr sgn1 ⋆ WithDom (FmpqPolyAt st1 gPtr G) dG ⋆ Extra ⋆ R) m1 := by
  have h1 := rur_qqbarCtx_repack_ptrs (qctxPtr := qctxPtr) (polyPtr := polyPtr)
    (arbPtr := arbPtr) (poolPtr := poolPtr) (arenaPtr := arenaPtr) (scrPtr := scrPtr)
    (st := st1) (ar := ar1) (m := m1) hScrCapLt (by framecalc using hm1)
  have h2 := rur_fieldAt_repack_minPoly hWf hExt1 (m := m1) (by framecalc using h1)
  have h3 := rur_withDom_atCap_to_withDom_at (by framecalc using h2 :
    (WithDom (FmpqPolyAtCap st1 gPtr G allocG) dG ⋆ _) m1)
  fperm h3

public theorem brep_nf_prim_sgn_wp (Γ : Env)
    (hAllocTmp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hIsZero : Γ.Has "fmpq_poly_is_zero" fmpqPolyIsZeroSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdCapSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hDecide : Γ.Has "brep_rur_d5_decide" brepRurD5DecideSpec)
    (hEvalSgn : Γ.Has "brep_rur_eval_sgn" brepRurEvalSgnSpec) :
    ∀ xs m Q X, brepNfPrimSgnSpec xs m Q X → Func.wp Γ brep_nf_prim_sgn.body xs m Q X := by
  dsimp [brep_nf_prim_sgn]
  rintro ⟨qctxPtr, nfPtr, sgnPtr, gPtr, maxPrec, ⟨⟩⟩ m Q X
    ⟨st, ar, scrPtr, scrCap, F, G, dG, oldSgn, R,
     hStWf, hArWf, hScrPos, hScrFit, _hGnorm, hm, hQ⟩
  obtain ⟨polyPtr, arbPtr, poolPtr, arenaPtr, hScrCapLt, hQ1⟩ := rur_qqbarCtx_unpack_ptrs
    (by framecalc using hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨Pz, allocM, dM, hWf, hQ2⟩ := rur_fieldAt_unpack_minPoly
    (by framecalc using hQ1 : (BrepRurFieldAt st nfPtr F ⋆ _) m)
  obtain ⟨allocG, hQ3⟩ := rur_withDom_at_to_atCap
    (by framecalc using hQ2 : (WithDom (FmpqPolyAt st gPtr G) dG ⋆ _) m)
  obtain ⟨hMLt, hLdMLen⟩ := rur_fmpqPolyAtCap_load_len
    (by framecalc using hQ3 : (WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆ _) m)
  have hMGe2 : 2 ≤ F.minPoly.length := hWf.2.1
  have hMLenNat : (BitVec.ofNat 64 F.minPoly.length).toNat = F.minPoly.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let ctxTail : Mem 64 → Prop :=
    cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
    cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
    cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap
  have hRepackCtx : ∀ {st1 : PoolState} {ar1 : ArenaState} {sgn1 : BitVec 64} {m1 : Mem 64}
      {Extra : Mem 64 → Prop}, st.Extends st1 →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
       WithDom (FmpqPolyAtCap st1 nfPtr F.minPoly allocM) dM ⋆
       QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
       BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
       cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
       cell64 sgnPtr sgn1 ⋆ WithDom (FmpqPolyAtCap st1 gPtr G allocG) dG ⋆
       ctxTail ⋆ Extra ⋆ R) m1 →
      (QqbarCtxAt qctxPtr st1 ar1 scrPtr scrCap ⋆ BrepRurFieldAt st1 nfPtr F ⋆
       cell64 sgnPtr sgn1 ⋆ WithDom (FmpqPolyAt st1 gPtr G) dG ⋆ Extra ⋆ R) m1 :=
    fun hExt1 hm1 => rur_prim_sgn_repack_ctx hScrCapLt hWf hExt1 hm1
  have hUnp0 : (FlintArenaAt arenaPtr ar ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpqPolyAtCap st gPtr G allocG) dG ⋆
      WithDom (FmpqPolyAtCap st nfPtr F.minPoly allocM) dM ⋆
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
      cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hQ3; dsimp only [ctxTail]; fperm hQ3
  unfold Func.wp brep_nf_prim_sgn_body; wp_unfold
  refine ⟨polyPtr, loadVal_cell64 (by dsimp only [ctxTail] at hUnp0; framecalc using hUnp0),
    arenaPtr, loadVal_cell64 (by framecalc using hUnp0),
    BitVec.ofNat 64 F.minPoly.length, hLdMLen, ?_⟩
  apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, by omega, by omega, by framecalc using hUnp0, ?_⟩
  dsimp only; intro rPtr ar1 m1 hAr1Wf hArExt1 hAlR
  rcases hAlR with ⟨rfl, _, hm1⟩ | ⟨_, hRne, _, hm1⟩
  · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hPack := hRepackCtx (Extra := emp) (m1 := m1) (PoolState.Extends.refl st)
      (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hm1)
    exact hQ 0#64 oldSgn st ar1 m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hArExt1
      (fun h => absurd h (by decide)) (by fperm hPack)
  · wp_unfold; refine ⟨fun h0 => absurd h0 hRne, fun _ => ?_⟩
    apply wp_call_of_spec; apply hRem; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar1, G, F.minPoly,
      (BitVec.ofNat 64 F.minPoly.length).toNat, allocG, allocM,
      inRange rPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat), dG, dM,
      QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
      BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
      cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
      cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R,
      hStWf, hAr1Wf, hRne,
      by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hm1, ?_⟩
    dsimp only; intro rcRem st2 ar2 alR2 dR2 m2 _ hSt2Wf hStExt2 hAr2Wf hArExt12 _ _
    have hArExt02 := ArenaState.Extends.trans hArExt1 hArExt12
    constructor
    · intro _ Rp ⟨QpR, hDivR⟩ hm2
      obtain ⟨hRnorm, hRevEq⟩ := rur_rem_eval_eq hWf hDivR
      have hCallEvalSgn : ∀ {stE : PoolState} {arE : ArenaState} {mE : Mem 64},
          stE.Wf → st.Extends stE → arE.Wf → ar.Extends arE →
          (QqbarCtxAt qctxPtr stE arE scrPtr scrCap ⋆ BrepRurFieldAt stE nfPtr F ⋆
           cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAt stE gPtr G) dG ⋆
           WithDom (FmpqPolyAt stE rPtr Rp) dR2 ⋆ R) mE →
          wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_rur_eval_sgn"
            (Arg.var qctxPtr, Arg.var nfPtr, Arg.var sgnPtr, Arg.var rPtr, Arg.var maxPrec, ())
            fun p => Expr.ret (Arg.var p.fst, ())) mE := by
        intro stE arE mE hSW hSE hAW hAE hmE
        apply wp_call_of_spec; apply hEvalSgn; dsimp only [vals, Arg.val]
        refine ⟨stE, arE, scrPtr, scrCap, F, Rp, dR2, oldSgn,
          WithDom (FmpqPolyAt stE gPtr G) dG ⋆ R,
          hSW, hAW, hScrPos, hScrFit, hRnorm, by fperm hmE, ?_⟩
        dsimp only; intro rcS sgnS stF arF mF hRcS hSFW hSFE hAFW hAFE hTri hmF
        wp_unfold
        have hGmono := rur_withDom_at_mono_sep hSFE
          (by framecalc using hmF : (WithDom (FmpqPolyAt stE gPtr G) dG ⋆ _) mF)
        have hRetR := rur_qqbarCtx_retire_withDom (by framecalc using hGmono :
          (QqbarCtxAt qctxPtr stF arF scrPtr scrCap ⋆
           WithDom (FmpqPolyAt stF rPtr Rp) dR2 ⋆ _) mF)
        exact hQ rcS sgnS stF (arF.retire dR2) mF hRcS hSFW (PoolState.Extends.trans hSE hSFE)
          (ArenaState.Wf.retire hAFW)
          (ArenaState.Extends.trans (ArenaState.Extends.trans hAE hAFE)
            (ArenaState.Extends.retire arF dR2))
          (fun h1 => by rw [← hRevEq]; exact hTri h1) (by fperm hRetR)
      wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
      apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
      have hm2AtR := rur_withDom_atCap_to_at (by framecalc using hm2 :
        (WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2 ⋆ _) m2)
      refine ⟨st2, Rp, _, hSt2Wf, hm2AtR, ?_⟩
      dsimp only; wp_unfold; constructor
      · intro hZne
        have hRnil : Rp = [] := by
          by_cases h0 : Rp = []
          · exact h0
          · simp [h0] at hZne
        have hG0 : evalRatPolyCReal G F.theta = (0 : CReal) := by
          rw [← hRevEq, hRnil]; rfl
        have hRetR := rur_ctxPtrs_retire_withDom (by framecalc using hm2 :
          (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
           WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2 ⋆ _) m2)
        have hPack := hRepackCtx (Extra := emp) (ar1 := ar2.retire dR2) (sgn1 := oldSgn) (m1 := m2)
          hStExt2 (by dsimp only [ctxTail]; framecalc using hRetR)
        have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
        obtain ⟨hst, hmS⟩ := store_cell64 0#64
          (by framecalc using hPack : (cell64 sgnPtr oldSgn ⋆ _) m2)
        exact ⟨hst, hQ 1#64 0#64 st2 (ar2.retire dR2) _ (Or.inr (Or.inl rfl)) hSt2Wf hStExt2
          (ArenaState.Wf.retire hAr2Wf)
          (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dR2))
          (fun _ => rur_sgn_tri_zero hG0) (by rw [hSext0]; fperm hmS)⟩
      · intro _hZeq
        obtain ⟨hRLt, hLdRLen⟩ := rur_fmpqPolyAtCap_load_len (by framecalc using hm2 :
          (WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2 ⋆ _) m2)
        refine ⟨BitVec.ofNat 64 Rp.length, hLdRLen, ?_⟩
        constructor
        · intro _hRle1
          have hPack := hRepackCtx (Extra := WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2)
            (ar1 := ar2) (sgn1 := oldSgn) (m1 := m2) hStExt2 (by framecalc using hm2)
          have hPack' := rur_withDom_atCap_to_withDom_at (by framecalc using hPack :
            (WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2 ⋆ _) m2)
          exact hCallEvalSgn hSt2Wf hStExt2 hAr2Wf hArExt02 (by fperm hPack')
        · intro _hRgt1
          have hUnp2 : (FlintArenaAt arenaPtr ar2 ⋆
              cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
              WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2 ⋆
              WithDom (FmpqPolyAtCap st2 gPtr G allocG) dG ⋆
              WithDom (FmpqPolyAtCap st2 nfPtr F.minPoly allocM) dM ⋆
              QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
              BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
              cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
              cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R) m2 := by
            unfold FlintPolyCtxPtrs at hm2; fperm hm2
          apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
          refine ⟨ar2, _, hAr2Wf, by omega, by omega, by framecalc using hUnp2, ?_⟩
          dsimp only; intro dPtr ar3 m3 hAr3Wf hArExt23 hAlD
          have hArExt03 := ArenaState.Extends.trans hArExt02 hArExt23
          rcases hAlD with ⟨rfl, _, hm3⟩ | ⟨_, hDne, _, hm3⟩
          · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
            have hRetR := rur_retire_withDom (by framecalc using hm3 :
              (FlintArenaAt arenaPtr ar3 ⋆ WithDom (FmpqPolyAtCap st2 rPtr Rp alR2) dR2 ⋆ _) m3)
            have hPack := hRepackCtx (Extra := emp) (ar1 := ar3.retire dR2) (sgn1 := oldSgn)
              (m1 := m3) hStExt2
              (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hRetR)
            exact hQ 0#64 oldSgn st2 (ar3.retire dR2) m3 (Or.inl rfl) hSt2Wf hStExt2
              (ArenaState.Wf.retire hAr3Wf)
              (ArenaState.Extends.trans hArExt03 (ArenaState.Extends.retire ar3 dR2))
              (fun h => absurd h (by decide)) (by fperm hPack)
          · wp_unfold; refine ⟨fun h0 => absurd h0 hDne, fun _ => ?_⟩
            apply wp_call_of_spec; apply hXgcd; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, st2, ar3, Rp, F.minPoly,
              (BitVec.ofNat 64 F.minPoly.length).toNat, 0, 0, alR2, allocM,
              inRange dPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat),
              (fun _ => False), (fun _ => False), dR2, dM,
              WithDom (FmpqPolyAtCap st2 gPtr G allocG) dG ⋆
              QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
              BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆ BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
              cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
              cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R,
              hSt2Wf, hAr3Wf, ?_, ?_⟩
            · have h0eq : (0 : BitVec 64) = 0#64 := rfl
              unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs
              simp only [hDne, h0eq, ↓reduceIte]; dsimp only [ctxTail]; framecalc using hm3
            · dsimp only; intro rcXg st4 ar4 alD4 _ _ dD4 _ _ m4 _ hSt4Wf hStExt24 hAr4Wf
                hArExt34 _ _
              have hStExt04 := PoolState.Extends.trans hStExt2 hStExt24
              have hArExt04 := ArenaState.Extends.trans hArExt03 hArExt34
              have h0eq : (0 : BitVec 64) = 0#64 := rfl
              constructor
              · intro _ Dp _ _ hXg4 hm4
                unfold FmpqPolyOptAtCap at hm4; simp only [hDne, h0eq, ↓reduceIte] at hm4
                have hG4 := rur_withDom_atCap_mono_sep hStExt24 (by framecalc using hm4 :
                  (WithDom (FmpqPolyAtCap st2 gPtr G allocG) dG ⋆ _) m4)
                obtain ⟨hDLt, hLdDLen⟩ := rur_fmpqPolyAtCap_load_len (by framecalc using hG4 :
                  (WithDom (FmpqPolyAtCap st4 dPtr Dp alD4) dD4 ⋆ _) m4)
                have hDLenNat : (BitVec.ofNat 64 Dp.length).toNat = Dp.length := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hDmon : qPolyIsMonic Dp :=
                  rur_gcd_monic_of_right_ne (by rw [← hWf.1.1]; exact hWf.1.2.1) hXg4.1
                wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ =>
                  ⟨BitVec.ofNat 64 Dp.length, hLdDLen, ?_⟩⟩
                constructor
                · intro hDgeM
                  have hGe : F.minPoly.length ≤ Dp.length := by
                    have h1 : (BitVec.ofNat 64 F.minPoly.length).toNat ≤
                        (BitVec.ofNat 64 Dp.length).toNat := by c0_grind
                    rw [hMLenNat, hDLenNat] at h1; omega
                  have hR0 : evalRatPolyCReal Rp F.theta = (0 : CReal) :=
                    rur_gcd_full_eval_zero hWf hXg4.1 hGe
                  have hG0 : evalRatPolyCReal G F.theta = (0 : CReal) := by rwa [← hRevEq]
                  have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hG4 :
                    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar4 ⋆
                     WithDom (FmpqPolyAtCap st4 dPtr Dp alD4) dD4 ⋆ _) m4)
                  have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
                    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 _ ⋆
                     WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆ _) m4)
                  have hPack := hRepackCtx (Extra := emp) (ar1 := (ar4.retire dD4).retire dR2)
                    (sgn1 := oldSgn) (m1 := m4) hStExt04
                    (by dsimp only [ctxTail]; framecalc using hRet2)
                  have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
                  obtain ⟨hst, hmS⟩ := store_cell64 0#64
                    (by framecalc using hPack : (cell64 sgnPtr oldSgn ⋆ _) m4)
                  exact ⟨hst, hQ 1#64 0#64 st4 ((ar4.retire dD4).retire dR2) _
                    (Or.inr (Or.inl rfl)) hSt4Wf hStExt04
                    (ArenaState.Wf.retire (ArenaState.Wf.retire hAr4Wf))
                    (ArenaState.Extends.trans hArExt04 (ArenaState.Extends.trans
                      (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))
                    (fun _ => rur_sgn_tri_zero hG0) (by rw [hSext0]; fperm hmS)⟩
                · intro _hDltM
                  refine ⟨BitVec.ofNat 64 Dp.length, hLdDLen, ?_⟩
                  constructor
                  · intro _hDle1
                    have hRetD := rur_ctxPtrs_retire_withDom (by framecalc using hG4 :
                      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar4 ⋆
                       WithDom (FmpqPolyAtCap st4 dPtr Dp alD4) dD4 ⋆ _) m4)
                    have hPack := hRepackCtx
                      (Extra := WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2)
                      (ar1 := ar4.retire dD4) (sgn1 := oldSgn) (m1 := m4) hStExt04
                      (by dsimp only [ctxTail]; framecalc using hRetD)
                    have hPack' := rur_withDom_atCap_to_withDom_at (by framecalc using hPack :
                      (WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆ _) m4)
                    exact hCallEvalSgn hSt4Wf hStExt04 (ArenaState.Wf.retire hAr4Wf)
                      (ArenaState.Extends.trans hArExt04 (ArenaState.Extends.retire ar4 dD4))
                      (by fperm hPack')
                  · intro _hDgt1
                    have hUnp4 : (FlintArenaAt arenaPtr ar4 ⋆
                        cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                        BiPool.At poolPtr st4 ⋆
                        WithDom (FmpqPolyAtCap st4 dPtr Dp alD4) dD4 ⋆
                        WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆
                        WithDom (FmpqPolyAtCap st4 gPtr G allocG) dG ⋆
                        WithDom (FmpqPolyAtCap st4 nfPtr F.minPoly allocM) dM ⋆
                        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                        BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆
                        BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
                        cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                        cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R) m4 := by
                      unfold FlintPolyCtxPtrs at hG4; fperm hG4
                    apply wp_call_of_spec; apply hAllocTmp; dsimp only [vals, Arg.val]
                    refine ⟨ar4, _, hAr4Wf, by omega, by omega, by framecalc using hUnp4, ?_⟩
                    dsimp only; intro qPtr ar5 m5 hAr5Wf hArExt45 hAlQ
                    have hArExt05 := ArenaState.Extends.trans hArExt04 hArExt45
                    rcases hAlQ with ⟨rfl, _, hm5⟩ | ⟨_, hQne, _, hm5⟩
                    · wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                      have hRet1 := rur_retire_withDom (by framecalc using hm5 :
                        (FlintArenaAt arenaPtr ar5 ⋆
                         WithDom (FmpqPolyAtCap st4 dPtr Dp alD4) dD4 ⋆ _) m5)
                      have hRet2 := rur_retire_withDom (by framecalc using hRet1 :
                        (FlintArenaAt arenaPtr _ ⋆
                         WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆ _) m5)
                      have hPack := hRepackCtx (Extra := emp) (ar1 := (ar5.retire dD4).retire dR2)
                        (sgn1 := oldSgn) (m1 := m5) hStExt04
                        (by unfold FlintPolyCtxPtrs; dsimp only [ctxTail]; framecalc using hRet2)
                      exact hQ 0#64 oldSgn st4 ((ar5.retire dD4).retire dR2) m5 (Or.inl rfl) hSt4Wf
                        hStExt04 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr5Wf))
                        (ArenaState.Extends.trans hArExt05 (ArenaState.Extends.trans
                          (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))
                        (fun h => absurd h (by decide)) (by fperm hPack)
                    · wp_unfold; refine ⟨fun h0 => absurd h0 hQne, fun _ => ?_⟩
                      apply wp_call_of_spec; apply hDivrem; dsimp only [vals, Arg.val]
                      refine ⟨poolPtr, arenaPtr, st4, ar5, F.minPoly, Dp,
                        (BitVec.ofNat 64 F.minPoly.length).toNat, 0, allocM, alD4,
                        inRange qPtr (32 + 8 * (BitVec.ofNat 64 F.minPoly.length).toNat),
                        (fun _ => False), dM, dD4,
                        WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆
                        WithDom (FmpqPolyAtCap st4 gPtr G allocG) dG ⋆
                        QqbarIsoAt st (nfPtr + 32#64) Pz (F.theta, (0 : CReal)) ⋆
                        BigRat.AtRat st (nfPtr + 136#64) F.lo ⋆
                        BigRat.AtRat st (nfPtr + 152#64) F.hi ⋆
                        cell64 (nfPtr + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1)) ⋆
                        cell64 sgnPtr oldSgn ⋆ ctxTail ⋆ R, hSt4Wf, hAr5Wf, ?_, ?_⟩
                      · unfold FmpqPolyOptSlotCap FlintPolyCtxPtrs
                        simp only [hQne, h0eq, ↓reduceIte]
                        dsimp only [ctxTail]; framecalc using hm5
                      · dsimp only; intro rcD st6 ar6 alQ6 _ dQ6 _ m6 _ hSt6Wf hStExt46 hAr6Wf
                          hArExt56 _ _
                        have hStExt06 := PoolState.Extends.trans hStExt04 hStExt46
                        have hArExt06 := ArenaState.Extends.trans hArExt05 hArExt56
                        constructor
                        · intro _ Qp _ hDiv6 hm6
                          unfold FmpqPolyOptAtCap at hm6; simp only [hQne, h0eq, ↓reduceIte] at hm6
                          obtain ⟨_, hMmulEq⟩ := rur_d5_cofactor_exact hWf.1.1 hDmon.1
                            hXg4.1.2.2.2.1 hDiv6
                          have hR6 := rur_withDom_atCap_mono_sep hStExt46 (by framecalc using hm6 :
                            (WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆ _) m6)
                          have hG6 := rur_withDom_atCap_mono_sep hStExt46 (by framecalc using hR6 :
                            (WithDom (FmpqPolyAtCap st4 gPtr G allocG) dG ⋆ _) m6)
                          have hPack6 := hRepackCtx
                            (Extra := WithDom (FmpqPolyAtCap st6 dPtr Dp alD4) dD4 ⋆
                              WithDom (FmpqPolyAtCap st6 qPtr Qp alQ6) dQ6 ⋆
                              WithDom (FmpqPolyAtCap st6 rPtr Rp alR2) dR2)
                            (ar1 := ar6) (sgn1 := oldSgn) (m1 := m6) hStExt06
                            (by dsimp only [ctxTail]; framecalc using hG6)
                          have hDw6 := rur_withDom_atCap_to_withDom_at (by framecalc using hPack6 :
                            (WithDom (FmpqPolyAtCap st6 dPtr Dp alD4) dD4 ⋆ _) m6)
                          have hQw6 := rur_withDom_atCap_to_withDom_at (by framecalc using hDw6 :
                            (WithDom (FmpqPolyAtCap st6 qPtr Qp alQ6) dQ6 ⋆ _) m6)
                          have hRw6 := rur_withDom_atCap_to_withDom_at (by framecalc using hQw6 :
                            (WithDom (FmpqPolyAtCap st6 rPtr Rp alR2) dR2 ⋆ _) m6)
                          wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
                          apply wp_call_of_spec; apply hDecide; dsimp only [vals, Arg.val]
                          refine ⟨st6, ar6, scrPtr, scrCap, F, Dp, Qp, dD4, dQ6,
                            cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAt st6 gPtr G) dG ⋆
                            WithDom (FmpqPolyAt st6 rPtr Rp) dR2 ⋆ R,
                            hSt6Wf, hAr6Wf, hScrPos, hScrFit, hDmon.1, hDiv6.2.1, hMmulEq.symm,
                            by fperm hRw6, ?_⟩
                          dsimp only; intro rcD5 st7 ar7 m7 _ hSt7Wf hStExt67 hAr7Wf hArExt67
                            _ hD51 hm7
                          have hStExt07 := PoolState.Extends.trans hStExt06 hStExt67
                          have hArExt07 := ArenaState.Extends.trans hArExt06 hArExt67
                          have hG7 := rur_withDom_at_mono_sep hStExt67 (by framecalc using hm7 :
                            (WithDom (FmpqPolyAt st6 gPtr G) dG ⋆ _) m7)
                          have hR7 := rur_withDom_at_mono_sep hStExt67 (by framecalc using hG7 :
                            (WithDom (FmpqPolyAt st6 rPtr Rp) dR2 ⋆ _) m7)
                          have hRetD7 := rur_qqbarCtx_retire_withDom (by framecalc using hR7 :
                            (QqbarCtxAt qctxPtr st7 ar7 scrPtr scrCap ⋆
                             WithDom (FmpqPolyAt st7 dPtr Dp) dD4 ⋆ _) m7)
                          have hRetQ7 := rur_qqbarCtx_retire_withDom (by framecalc using hRetD7 :
                            (QqbarCtxAt qctxPtr st7 _ scrPtr scrCap ⋆
                             WithDom (FmpqPolyAt st7 qPtr Qp) dQ6 ⋆ _) m7)
                          let arRetDQ := (ar7.retire dD4).retire dQ6
                          have hArRetDQWf : arRetDQ.Wf :=
                            ArenaState.Wf.retire (ArenaState.Wf.retire hAr7Wf)
                          have hArRetDQExt : ar.Extends arRetDQ := ArenaState.Extends.trans hArExt07
                            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                              (ArenaState.Extends.retire _ _))
                          have hRetAll :
                              (QqbarCtxAt qctxPtr st7 (arRetDQ.retire dR2) scrPtr scrCap ⋆
                              BrepRurFieldAt st7 nfPtr F ⋆ cell64 sgnPtr oldSgn ⋆
                              WithDom (FmpqPolyAt st7 gPtr G) dG ⋆ R) m7 := by
                            have h1 := rur_qqbarCtx_retire_withDom (by framecalc using hRetQ7 :
                              (QqbarCtxAt qctxPtr st7 arRetDQ scrPtr scrCap ⋆
                               WithDom (FmpqPolyAt st7 rPtr Rp) dR2 ⋆ _) m7)
                            fperm h1
                          wp_unfold; constructor
                          · intro hEq1
                            have hR0 : evalRatPolyCReal Rp F.theta = (0 : CReal) :=
                              rur_eval_zero_of_dvd hXg4.1.2.2.1 (hD51 hEq1).2
                            have hG0 : evalRatPolyCReal G F.theta = (0 : CReal) := by
                              rwa [← hRevEq]
                            have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
                            obtain ⟨hst, hmS⟩ := store_cell64 0#64
                              (by framecalc using hRetAll : (cell64 sgnPtr oldSgn ⋆ _) m7)
                            exact ⟨hst, hQ 1#64 0#64 st7 (arRetDQ.retire dR2) _
                              (Or.inr (Or.inl rfl)) hSt7Wf hStExt07
                              (ArenaState.Wf.retire hArRetDQWf)
                              (ArenaState.Extends.trans hArRetDQExt (ArenaState.Extends.retire _ _))
                              (fun _ => rur_sgn_tri_zero hG0) (by rw [hSext0]; fperm hmS)⟩
                          · intro _; constructor
                            · intro _
                              exact hQ 2#64 oldSgn st7 (arRetDQ.retire dR2) m7 (Or.inr (Or.inr rfl))
                                hSt7Wf hStExt07 (ArenaState.Wf.retire hArRetDQWf)
                                (ArenaState.Extends.trans hArRetDQExt
                                  (ArenaState.Extends.retire _ _))
                                (fun h => absurd h (by decide)) hRetAll
                            · intro _; constructor
                              · intro _
                                exact hQ 0#64 oldSgn st7 (arRetDQ.retire dR2) m7 (Or.inl rfl) hSt7Wf
                                  hStExt07 (ArenaState.Wf.retire hArRetDQWf)
                                  (ArenaState.Extends.trans hArRetDQExt
                                    (ArenaState.Extends.retire _ _))
                                  (fun h => absurd h (by decide)) hRetAll
                              · intro _
                                exact hCallEvalSgn hSt7Wf hStExt07 hArRetDQWf hArRetDQExt
                                  (by fperm hRetQ7)
                        · intro _ hm6; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                          unfold FmpqPolyOptSlotCap at hm6
                          simp only [hQne, h0eq, ↓reduceIte] at hm6
                          have hR6 := rur_withDom_atCap_mono_sep hStExt46 (by framecalc using hm6 :
                            (WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆ _) m6)
                          have hG6 := rur_withDom_atCap_mono_sep hStExt46 (by framecalc using hR6 :
                            (WithDom (FmpqPolyAtCap st4 gPtr G allocG) dG ⋆ _) m6)
                          have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hG6 :
                            (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st6 ar6 ⋆
                             WithDom (FmpqPolySlotCap qPtr alQ6) dQ6 ⋆ _) m6)
                          have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
                            (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st6 _ ⋆
                             WithDom (FmpqPolyAtCap st6 dPtr Dp alD4) dD4 ⋆ _) m6)
                          have hRet3 := rur_ctxPtrs_retire_withDom (by framecalc using hRet2 :
                            (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st6 _ ⋆
                             WithDom (FmpqPolyAtCap st6 rPtr Rp alR2) dR2 ⋆ _) m6)
                          have hPack := hRepackCtx (Extra := emp)
                            (ar1 := ((ar6.retire dQ6).retire dD4).retire dR2)
                            (sgn1 := oldSgn) (m1 := m6) hStExt06
                            (by dsimp only [ctxTail]; framecalc using hRet3)
                          exact hQ 0#64 oldSgn st6 (((ar6.retire dQ6).retire dD4).retire dR2) m6
                            (Or.inl rfl) hSt6Wf hStExt06
                            (ArenaState.Wf.retire
                              (ArenaState.Wf.retire (ArenaState.Wf.retire hAr6Wf)))
                            (ArenaState.Extends.trans hArExt06 (ArenaState.Extends.trans
                              (ArenaState.Extends.retire _ _) (ArenaState.Extends.trans
                                (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))))
                            (fun h => absurd h (by decide)) (by fperm hPack)
              · intro _ hm4; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
                unfold FmpqPolyOptSlotCap at hm4; simp only [hDne, h0eq, ↓reduceIte] at hm4
                have hG4 := rur_withDom_atCap_mono_sep hStExt24 (by framecalc using hm4 :
                  (WithDom (FmpqPolyAtCap st2 gPtr G allocG) dG ⋆ _) m4)
                have hRet1 := rur_ctxPtrs_retire_withDom (by framecalc using hG4 :
                  (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 ar4 ⋆
                   WithDom (FmpqPolySlotCap dPtr alD4) dD4 ⋆ _) m4)
                have hRet2 := rur_ctxPtrs_retire_withDom (by framecalc using hRet1 :
                  (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st4 _ ⋆
                   WithDom (FmpqPolyAtCap st4 rPtr Rp alR2) dR2 ⋆ _) m4)
                have hPack := hRepackCtx (Extra := emp) (ar1 := (ar4.retire dD4).retire dR2)
                    (sgn1 := oldSgn) (m1 := m4) hStExt04
                    (by dsimp only [ctxTail]; framecalc using hRet2)
                exact hQ 0#64 oldSgn st4 ((ar4.retire dD4).retire dR2) m4 (Or.inl rfl) hSt4Wf
                  hStExt04 (ArenaState.Wf.retire (ArenaState.Wf.retire hAr4Wf))
                  (ArenaState.Extends.trans hArExt04 (ArenaState.Extends.trans
                    (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)))
                  (fun h => absurd h (by decide)) (by fperm hPack)
    · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hRetR := rur_ctxPtrs_retire_withDom (by framecalc using hm2 :
        (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st2 ar2 ⋆
         WithDom (FmpqPolySlotCap rPtr alR2) dR2 ⋆ _) m2)
      have hPack := hRepackCtx (Extra := emp) (ar1 := ar2.retire dR2) (sgn1 := oldSgn) (m1 := m2)
        hStExt2 (by dsimp only [ctxTail]; framecalc using hRetR)
      exact hQ 0#64 oldSgn st2 (ar2.retire dR2) m2 (Or.inl rfl) hSt2Wf hStExt2
        (ArenaState.Wf.retire hAr2Wf)
        (ArenaState.Extends.trans hArExt02 (ArenaState.Extends.retire ar2 dR2))
        (fun h => absurd h (by decide)) (by fperm hPack)

#assert_std3 brep_rur_d5_decide_wp
#assert_std3 brep_rur_eval_sgn_wp
#assert_std3 brep_nf_prim_sgn_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
