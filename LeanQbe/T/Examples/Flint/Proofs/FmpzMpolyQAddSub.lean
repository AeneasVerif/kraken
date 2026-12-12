/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQMulDivInv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Addition & Subtraction WP Proofs (`38`, `39`, `40`)

Weakest-precondition proofs (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `38` `fmpz_mpoly_q_addsub` — aliasing-safe exact rational-function `A ± B` with common-denominator
  and exact-divisibility fast paths.
* `39` `fmpz_mpoly_q_add` — dual-mode (disjoint ∨ aliasing-safe) wrapper.
* `40` `fmpz_mpoly_q_sub` — dual-mode (disjoint ∨ aliasing-safe) wrapper.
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
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `fmpz_mpoly_q_addsub` (`38`) WP Proof -/

private theorem fmpzMpolyBinCapPre_disj3 {st : PoolState} {r a b : BitVec 64} {A B : FmpzMpoly}
    {alR alA alB : Nat} {dR dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : r ≠ a) (h2 : r ≠ b) (h3 : a ≠ b)
    (hm : (WithDom (FmpzMpolySlotCap r alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
      WithDom (FmpzMpolyAtCap st b B alB) dB ⋆ R) m) :
    (FmpzMpolyBinCapPre st r a b A B alR alA alB dR dA dB ⋆ R) m := by
  unfold FmpzMpolyBinCapPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm

private theorem fmpzMpolySlotCap_atCap_ne {st : PoolState} {p q : BitVec 64} {A : FmpzMpoly}
    {alP alQ : Nat} {dP dQ : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap p alP) dP ⋆ WithDom (FmpzMpolyAtCap st q A alQ) dQ ⋆ R) m) :
    p ≠ q := by
  have h0 := sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap p alP) dP) (P' := FmpzMpolySlot p)
    (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hm)
  have h1 :=
    sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st q A alQ) dQ) (P' := FmpzMpolyAt st q A)
    (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
  exact fmpzMpolySlot_at_ne (m := m) (by framecalc using h1)

private def qAddsubRaw (A B : FmpzMpolyQ) (isSub : BitVec 64) : FmpzMpolyQ :=
  if isSub = 0#64 then
    ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
  else
    ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩

private def qAddsubOutRawPost (ctx pool arena resPtr aPtr bPtr out isSub : BitVec 64)
    (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ) (dRes : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (mR : Mem 64) : Prop :=
  ∃ (stR : PoolState) (arR : ArenaState) (OutRaw : FmpzMpolyQ) (dOutR : BitVec 64 → Prop),
    stR.Wf ∧ st.Extends stR ∧ arR.Wf ∧ ar.Extends arR ∧
    ar.Conserves arR dRes (fun k => dRes k ∨ dOutR k) ∧
    mpolyQEquiv OutRaw (qAddsubRaw A B isSub) ∧
    (MpolyCtxPtrs ctx pool arena stR arR ⋆
     WithDom (FmpzMpolyQRawAt stR out OutRaw) dOutR ⋆
     FmpzMpolyQBinPre stR resPtr aPtr bPtr A B dRes ⋆ R) mR

private theorem q_addsub_fail_t12 {ctx pool arena resPtr aPtr bPtr : BitVec 64}
    {st stF : PoolState} {ar arF : ArenaState} {A B : FmpzMpolyQ}
    {dRes dT1F dT2F dONF dODF : BitVec 64 → Prop}
    {PT1 PT2 PON POD R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (_hwfSF : stF.Wf) (_hExtSF : st.Extends stF) (hwfAF : arF.Wf) (hExtAF : ar.Extends arF)
    (hConsF : ar.Conserves arF dRes (fun k => dRes k ∨ dT2F k ∨ dT1F k ∨ dONF k ∨ dODF k))
    (hmF : (MpolyCtxPtrs ctx pool arena stF arF ⋆
      WithDom PT2 dT2F ⋆ WithDom PT1 dT1F ⋆ WithDom PON dONF ⋆ WithDom POD dODF ⋆
      FmpzMpolyQBinPre stF resPtr aPtr bPtr A B dRes ⋆ R) mF)
    (hQ0 : ∀ (ar' : ArenaState), ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes →
      (FlintPolyCtxAt ctx stF ar' ⋆ FmpzMpolyQBinFail stF resPtr aPtr bPtr A B dRes ⋆ R) mF →
      Q (0#64, ()) mF) :
    Q (0#64, ()) mF := by
  have hM1 :=
    withDom_sep_merge (by framecalc using hmF : (WithDom PON dONF ⋆ WithDom POD dODF ⋆ _) mF)
  have hM2 :=
    withDom_sep_merge (by framecalc using hM1 : (WithDom PT1 dT1F ⋆ WithDom (PON ⋆ POD) _ ⋆ _) mF)
  have hM3 :=
    withDom_sep_merge (by framecalc using hM2 : (WithDom PT2 dT2F ⋆ WithDom (PT1 ⋆ PON ⋆ POD) _ ⋆
          _) mF)
  obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
    fmpzMpolyQ_retire_dom (m := mF) hwfAF hExtAF hConsF (by framecalc using hM3)
  have hFail := fmpzMpolyQBinPre_to_fail (by framecalc using hm' :
    (FmpzMpolyQBinPre stF resPtr aPtr bPtr A B dRes ⋆ _) mF)
  exact hQ0 ar' hwf' hExt' hCons' (by framecalc using hFail)

private theorem q_addsub_retire_t12 {ctx pool arena resPtr aPtr bPtr out isSub : BitVec 64}
    {st stR : PoolState} {ar arR : ArenaState} {A B OutRaw : FmpzMpolyQ}
    {dRes dT1R dT2R dONR dODR : BitVec 64 → Prop}
    {PT1 PT2 R : Mem 64 → Prop} {mR : Mem 64}
    (hwfSR : stR.Wf) (hExtSR : st.Extends stR) (hwfAR : arR.Wf) (hExtAR : ar.Extends arR)
    (hConsR : ar.Conserves arR dRes (fun k => dRes k ∨ dT2R k ∨ dT1R k ∨ dONR k ∨ dODR k))
    (hEqR : mpolyQEquiv OutRaw (qAddsubRaw A B isSub))
    (hmR : (MpolyCtxPtrs ctx pool arena stR arR ⋆
      WithDom PT2 dT2R ⋆ WithDom PT1 dT1R ⋆
      WithDom (FmpzMpolyQRawAt stR out OutRaw) (fun k => dONR k ∨ dODR k) ⋆
      FmpzMpolyQBinPre stR resPtr aPtr bPtr A B dRes ⋆ R) mR) :
    qAddsubOutRawPost ctx pool arena resPtr aPtr bPtr out isSub st ar A B dRes R mR := by
  have hUnp :=
    mpolyCtxPtrs_unpack (by framecalc using hmR : (MpolyCtxPtrs ctx pool arena stR arR ⋆ _) mR)
  have hD1 := withDom_sep_to_memDom (by framecalc using hUnp : (WithDom PT1 dT1R ⋆ _) mR)
  have hD2 := withDom_sep_to_memDom (by framecalc using hD1 : (WithDom PT2 dT2R ⋆ _) mR)
  have hAbs1 :=
    arena_absorb_memDom (by framecalc using hD2 : (FlintArenaAt arena arR ⋆ MemDom dT1R ⋆ _) mR)
  have hAbs2 :=
    arena_absorb_memDom (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ MemDom dT2R ⋆ _) mR)
  have hCtxR := mpolyCtxPtrs_pack (m := mR) (by framecalc using hAbs2)
  have hConsR' := arena_conserves_q_retire2 hConsR
  exact ⟨stR, (arR.retire dT1R).retire dT2R, OutRaw, fun k => dONR k ∨ dODR k, hwfSR, hExtSR,
    ArenaState.Wf.retire (ArenaState.Wf.retire hwfAR),
    ArenaState.Extends.trans hExtAR
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _)),
    hConsR', hEqR, by framecalc using hCtxR⟩

private theorem q_addsub_opt_fail {ctx pool arena resPtr aPtr bPtr out t1 t2 : BitVec 64}
    {st : PoolState} {ar ar3 : ArenaState} {A B : FmpzMpolyQ}
    {dRes dT1 dT2 dON dOD : BitVec 64 → Prop} {P1 P2 R : Mem 64 → Prop}
    {m3 : Mem 64} {Q : Post [i64]}
    (hwf3 : ar3.Wf) (hExt03 : ar.Extends ar3)
    (hCons3 : ar.Conserves ar3 dRes (fun k => dRes k ∨ dT2 k ∨ dT1 k ∨ dON k ∨ dOD k))
    (hm3O : (OptDom t1 P1 dT1 ⋆ OptDom t2 P2 dT2 ⋆
      WithDom (FmpzMpolySlotCap out 0) dON ⋆ WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
      FlintArenaAt arena ar3 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m3)
    (hQ0 : ∀ (ar' : ArenaState), ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes →
      (FlintPolyCtxAt ctx st ar' ⋆ FmpzMpolyQBinFail st resPtr aPtr bPtr A B dRes ⋆ R) m3 →
      Q (0#64, ()) m3) :
    Q (0#64, ()) m3 := by
  have h1 := optDom_sep_to_memDom (by framecalc using hm3O : (OptDom t1 _ dT1 ⋆ _) m3)
  have h2 := optDom_sep_to_memDom (by framecalc using h1 : (OptDom t2 _ dT2 ⋆ _) m3)
  have h3 :=
    withDom_sep_to_memDom (by framecalc using h2 : (WithDom (FmpzMpolySlotCap out 0) dON ⋆ _) m3)
  have h4 :=
    withDom_sep_to_memDom (by framecalc using h3 : (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
          _) m3)
  have hmA := memDom_merge (by framecalc using h4 : (MemDom dON ⋆ MemDom dOD ⋆ _) m3)
  have hmB :=
    memDom_merge (by framecalc using hmA : (MemDom dT1 ⋆ MemDom (fun k => dON k ∨ dOD k) ⋆ _) m3)
  have hmC :=
    memDom_merge (by framecalc using hmB : (MemDom dT2 ⋆ MemDom (fun k =>
          dT1 k ∨ dON k ∨ dOD k) ⋆ _) m3)
  have hAbs :=
    arena_absorb_memDom (by framecalc using hmC : (FlintArenaAt arena ar3 ⋆ MemDom _ ⋆ _) m3)
  have hCtx3 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m3) (by framecalc using hAbs))
  have hFail := fmpzMpolyQBinPre_to_fail (by framecalc using hCtx3 :
    (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m3)
  exact hQ0 (ar3.retire (fun k => dT2 k ∨ dT1 k ∨ dON k ∨ dOD k))
    (ArenaState.Wf.retire hwf3)
    (ArenaState.Extends.trans hExt03 (ArenaState.Extends.retire _ _))
    (arena_conserves_retire_tmp hCons3) (by framecalc using hFail)

private abbrev qAddsubTailExpr (ctx arena resPtr out : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_canonicalise"
    (Arg.var ctx, Arg.var out, ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_q_set"
          (Arg.var arena, Arg.var resPtr, Arg.var out, ()) fun p =>
          Expr.ret (Arg.var p.fst, ()))

private theorem q_addsub_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec)
    {ctx pool arena resPtr aPtr bPtr out isSub : Val i64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzMpolyQ}
    {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR : Mem 64}
    (hRawOk : mpolyExpLenOk (qAddsubRaw A B isSub).num ∧
      mpolyExpLenOk (qAddsubRaw A B isSub).den ∧
      (qAddsubRaw A B isSub).num.nvars = (qAddsubRaw A B isSub).den.nvars)
    (hOutR : qAddsubOutRawPost ctx pool arena resPtr aPtr bPtr out isSub st ar A B dRes R mR)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → ∀ (Out : FmpzMpolyQ), mpolyQEquiv Out (qAddsubRaw A B isSub) →
          (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Out dRes' ⋆
            R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R) m' →
          Q (0#64, ()) m')) :
    wp Γ Q X (qAddsubTailExpr ctx arena resPtr out) mR := by
  dsimp only [qAddsubTailExpr]
  rcases hOutR with ⟨stR, arR, OutRaw, dOutR, hwfStR, hExtStR, hwfArR, hExtArR, hConsR,
    hEqRaw, hmR⟩
  have hOutRawCan : mpolyExpLenOk OutRaw.num ∧ mpolyIsCanonical OutRaw.den ∧
      OutRaw.num.nvars = OutRaw.den.nvars ∧ OutRaw.den.terms ≠ [] := by
    rcases sep_iff.mp (by framecalc using hmR : (WithDom (FmpzMpolyQRawAt stR out OutRaw) dOutR ⋆
          _) mR)
      with ⟨_, _, _, _, ⟨⟨hnv, hne, hND⟩, _⟩, _⟩
    rcases sep_iff.mp hND with ⟨_, _, _, _, hN, hD⟩
    rcases hN with ⟨_, _, _, _, _, hcanN, _⟩
    rcases hD with ⟨_, _, _, _, _, hcanD, _⟩
    exact ⟨fun t ht => (hcanN.1 t ht).2, hcanD, hnv, hne⟩
  refine wp_call_spec hQCanon ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, stR, arR, OutRaw, dOutR, _, hwfStR, hwfArR, by framecalc using hmR, ?_⟩
  dsimp only; intro rc1 st4 ar4 dOut4 m4 _ hwfSt4 hExtSt34 hwfAr4 hExtAr34 hCons34
  have hExtSt04 := PoolState.Extends.trans hExtStR hExtSt34
  have hExtAr04 := ArenaState.Extends.trans hExtArR hExtAr34
  have hCons04 : ar.Conserves ar4 dRes (fun k => dRes k ∨ dOut4 k) :=
    arena_conserves_trans_dom hExtArR hExtAr34 hwfAr4 hConsR (arena_conserves_pair_right hCons34)
  refine ⟨fun h1 Out hEqOut hm4 => ?_, fun h0 hm4 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hOutCan : mpolyQIsCanonical Out := by
      rcases sep_iff.mp (by framecalc using hm4 : (WithDom (FmpzMpolyQAt st4 out Out) dOut4 ⋆ _) m4)
        with ⟨_, _, _, _, ⟨ho, _⟩, _⟩; exact ho.1
    have hEqFull : mpolyQEquiv Out (qAddsubRaw A B isSub) :=
      mpolyQEquiv_trans (fun t ht => (hOutCan.2.1.1 t ht).2)
        (fun t ht => (hOutCan.2.2.1.1 t ht).2) hOutCan.1
        hOutRawCan.1 hOutRawCan.2.1 hOutRawCan.2.2.1 hOutRawCan.2.2.2
        hRawOk.1 hRawOk.2.1 hRawOk.2.2 hEqOut hEqRaw
    have hUnp4 :=
      mpolyCtxPtrs_unpack (by framecalc using hm4 : (MpolyCtxPtrs ctx pool arena st4 ar4 ⋆ _) m4)
    have hBin4 := sep_mono (M := m4) (P := FmpzMpolyQBinPre stR resPtr aPtr bPtr A B dRes)
      (P' := FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes)
      (fun _ hb => FmpzMpolyQBinPre.mono hExtSt34 hb) (by framecalc using hUnp4)
    have hExtR4 := fmpzMpolyQBinPre_extract_res (by framecalc using hBin4 :
      (FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes ⋆ _) m4)
    have hNeRO : resPtr ≠ out := fmpzMpolyQSlot_at_ne (m := m4) (by
      have h0 :=
        sep_mono (M := m4) (P := WithDom (FmpzMpolyQSlot resPtr) dRes) (P' := FmpzMpolyQSlot resPtr)
        (fun _ hw => hw.1) (by framecalc using hExtR4)
      have h1 :=
        sep_mono (M := m4) (P := WithDom (FmpzMpolyQAt st4 out Out) dOut4) (P' :=
          FmpzMpolyQAt st4 out Out)
        (fun _ hw => hw.1) (by framecalc using h0)
      framecalc using h1)
    have hSetPre : (FmpzMpolyQUnaryPre st4 resPtr out Out dRes dOut4 ⋆
        (FlintArenaAt arena ar4 ⋆ FmpzMpolyQBinRest st4 resPtr aPtr bPtr A B ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆ R)) m4 := by
      unfold FmpzMpolyQUnaryPre; simp only [hNeRO, ↓reduceIte]; framecalc using hExtR4
    refine wp_call_spec hQSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, ar4, Out, dRes, dOut4, _, hwfSt4, hwfAr4, by framecalc using hSetPre, ?_⟩
    dsimp only; intro rc2 ar5 dRes5 m5 _ hwfAr5 hExtAr45 hCons45
    have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
    have hCons05 : ar.Conserves ar5 dRes (fun k => dRes5 k ∨ dOut4 k) :=
      arena_conserves_trans_dom hExtAr04 hExtAr45 hwfAr5 hCons04 (arena_conserves_pair_left hCons45)
    refine ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩
    · subst h1
      unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm5; simp only [hNeRO, ↓reduceIte] at hm5
      obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
        fmpzMpolyQ_retire_arena_dom (m := m5) hwfAr5 hExtAr05 hCons05 (by framecalc using hm5)
      have hPost : (FlintPolyCtxAt ctx st4 ar' ⋆
          FmpzMpolyQBinPost st4 resPtr aPtr bPtr A B Out dRes5 ⋆ R) m5 := by
        unfold FmpzMpolyQBinPost; framecalc using hm'
      exact (hQ 1#64 st4 ar' dRes5 m5 (Or.inr rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').1
        rfl Out hEqFull hPost
    · subst h0
      unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm5; simp only [hNeRO, ↓reduceIte] at hm5
      obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
        fmpzMpolyQ_retire_arena_dom (m := m5) hwfAr5 hExtAr05 hCons05 (by framecalc using hm5)
      have hFail : (FlintPolyCtxAt ctx st4 ar' ⋆
          FmpzMpolyQBinFail st4 resPtr aPtr bPtr A B dRes5 ⋆ R) m5 := by
        unfold FmpzMpolyQBinFail; framecalc using hm'
      exact (hQ 0#64 st4 ar' dRes5 m5 (Or.inl rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').2
        rfl hFail
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hBin4 := sep_mono (M := m4) (P := FmpzMpolyQBinPre stR resPtr aPtr bPtr A B dRes)
      (P' := FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes)
      (fun _ hb => FmpzMpolyQBinPre.mono hExtSt34 hb) (by framecalc using hm4)
    obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
      fmpzMpolyQ_retire_dom (m := m4) hwfAr4 hExtAr04 hCons04 (by framecalc using hBin4)
    have hFail := fmpzMpolyQBinPre_to_fail (by framecalc using hm' :
      (FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes ⋆ _) m4)
    exact (hQ 0#64 st4 ar' dRes m4 (Or.inl rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').2
      rfl (by framecalc using hFail)

private abbrev qAddsubTry1Expr (ctx arena aPtr bPtr isSub out t1 t2 : Val i64)
    (J1 : Cont []) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
    (Arg.var ctx, Arg.var t2, Arg.var aPtr, Arg.var t1, ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_addsub"
          (Arg.var ctx, Arg.var out, Arg.var t2, Arg.var bPtr, Arg.var isSub, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0,
            ())) fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var out, Arg.imm 40, ())) fun p =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ())) fun p_1 =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_set"
                    (Arg.var arena, Arg.var p.fst, Arg.var p_1.fst, ()) fun p =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                      (Arg.var p.fst, Arg.imm 0, ())) fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J1 ())))

private theorem q_addsub_try1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctx pool arena resPtr aPtr bPtr isSub out t1 t2 : Val i64} {J1 : Cont []}
    {st st4 : PoolState} {ar ar4 : ArenaState} {A B : FmpzMpolyQ} {Q1 : FmpzMpoly}
    {alT1_4 alT2 : Nat} {dRes dT1_4 dT2 dON dOD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B) (hnvEq : A.num.nvars = B.num.nvars)
    (hQ1Nv : Q1.nvars = B.den.nvars) (hQ1Div : mpolyMul Q1 A.den = B.den)
    (hwfSt4 : st4.Wf) (hExtSt04 : st.Extends st4) (hwfAr4 : ar4.Wf) (hExtAr04 : ar.Extends ar4)
    (hCons4 : ar.Conserves ar4 dRes (fun k => dRes k ∨ dT2 k ∨ dT1_4 k ∨ dON k ∨ dOD k))
    (hP4 : (MpolyCtxPtrs ctx pool arena st4 ar4 ⋆
      WithDom (FmpzMpolyAtCap st4 t1 Q1 alT1_4) dT1_4 ⋆
      WithDom (FmpzMpolySlotCap t2 alT2) dT2 ⋆
      WithDom (FmpzMpolySlotCap out 0) dON ⋆ WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
      FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes ⋆ R) m4)
    (hJ1 : ∀ mR, qAddsubOutRawPost ctx pool arena resPtr aPtr bPtr out isSub st ar A B dRes R mR →
      J1 () mR)
    (hQ0 : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes →
      (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (qAddsubTry1Expr ctx arena aPtr bPtr isSub out t1 t2 J1) m4 := by
  dsimp only [qAddsubTry1Expr]
  have hQ1Can : mpolyIsCanonical Q1 := by
    rcases sep_iff.mp (by framecalc using hP4 : (WithDom (FmpzMpolyAtCap st4 t1 Q1 alT1_4) dT1_4 ⋆
          _) m4)
      with ⟨_, _, _, _, ⟨hq, _⟩, _⟩; exact hq.1
  obtain ⟨alAN, dAN, FAN, hFAN, hFANm, hRestAN⟩ := fmpzMpolyQBinPre_single_num_a
    (by framecalc using hP4 : (FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes ⋆ _) m4)
  have hNe1 : t2 ≠ aPtr := fmpzMpolySlotCap_atCap_ne (m := m4) (by framecalc using hFAN)
  have hNe2 : t2 ≠ t1 := fmpzMpolySlotCap_atCap_ne (m := m4) (by framecalc using hFAN)
  have hNe3 : aPtr ≠ t1 := fmpzMpolyAtCap_withDom_disj_ne (m := m4) (by framecalc using hFAN)
  have hMulPre := fmpzMpolyBinCapPre_disj3 hNe1 hNe2 hNe3 (by framecalc using hFAN :
    (WithDom (FmpzMpolySlotCap t2 alT2) dT2 ⋆ WithDom (FmpzMpolyAtCap st4 aPtr A.num alAN) dAN ⋆
     WithDom (FmpzMpolyAtCap st4 t1 Q1 alT1_4) dT1_4 ⋆ _) m4)
  refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st4, ar4, A.num, Q1, alT2, alAN, alT1_4, dT2, dAN, dT1_4, _,
    hwfSt4, hwfAr4, by rw [hQ1Nv, ← hcanB.1, hnvEq], by framecalc using hMulPre, ?_⟩
  dsimp only; intro rcM st5 ar5 alT2_5 dT2_5 m5 _ hwfSt5 hExtSt45 hwfAr5 hExtAr45 hCons45
  have hExtSt05 := PoolState.Extends.trans hExtSt04 hExtSt45
  have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
  have hCons5 := arena_conserves_q_upd5_2 hExtAr04 hExtAr45 hwfAr5 hCons4 hCons45
  refine ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm5;
    simp only [hNe1, hNe2, hNe3, ↓reduceIte] at hm5
    have hFAN5 :=
      sep_mono (M := m5) (P := FAN st4) (P' := FAN st5) (fun _ h => hFANm st4 st5 _ hExtSt45 h)
      (by framecalc using hm5)
    have hBin5 := hRestAN st5 m5 _ hExtSt45 (by framecalc using hFAN5)
    have hSw5 := fmpzMpolyQBinPre_swap_ab (by framecalc using hBin5 :
      (FmpzMpolyQBinPre st5 resPtr aPtr bPtr A B dRes ⋆ _) m5)
    obtain ⟨alBN, dBN, FBN, hFBN, hFBNm, hRestBN⟩ := fmpzMpolyQBinPre_single_num_a
      (by framecalc using hSw5 : (FmpzMpolyQBinPre st5 resPtr bPtr aPtr B A dRes ⋆ _) m5)
    have hNe4 : out ≠ t2 := fmpzMpolySlotCap_atCap_ne (m := m5) (by framecalc using hFBN)
    have hNe5 : out ≠ bPtr := fmpzMpolySlotCap_atCap_ne (m := m5) (by framecalc using hFBN)
    have hNe6 : t2 ≠ bPtr := fmpzMpolyAtCap_withDom_disj_ne (m := m5) (by framecalc using hFBN)
    have hAddPre := fmpzMpolyBinCapPre_disj3 hNe4 hNe5 hNe6 (by framecalc using hFBN :
      (WithDom (FmpzMpolySlotCap out 0) dON ⋆
        WithDom (FmpzMpolyAtCap st5 t2 (mpolyMul A.num Q1) alT2_5) dT2_5 ⋆
       WithDom (FmpzMpolyAtCap st5 bPtr B.num alBN) dBN ⋆ _) m5)
    refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st5, ar5, mpolyMul A.num Q1, B.num, 0, alT2_5, alBN, dON, dT2_5, dBN, _,
      hwfSt5, hwfAr5, hnvEq, by framecalc using hAddPre, ?_⟩
    dsimp only; intro rcA st6 ar6 alON6 dON6 m6 _ hwfSt6 hExtSt56 hwfAr6 hExtAr56 hCons56
    have hExtSt06 := PoolState.Extends.trans hExtSt05 hExtSt56
    have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
    have hCons6 := arena_conserves_q_upd5_4 hExtAr05 hExtAr56 hwfAr6 hCons5 hCons56
    let NOut :=
      if isSub =
        0#64 then mpolyAdd (mpolyMul A.num Q1) B.num else mpolySub (mpolyMul A.num Q1) B.num
    refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm6;
      simp only [hNe4, hNe5, hNe6, ↓reduceIte] at hm6
      have hFBN6 :=
        sep_mono (M := m6) (P := FBN st5) (P' := FBN st6) (fun _ h => hFBNm st5 st6 _ hExtSt56 h)
        (by framecalc using hm6)
      have hBin6Sw := hRestBN st6 m6 _ hExtSt56 (by framecalc using hFBN6)
      have hUnp6 :=
        mpolyCtxPtrs_unpack (by framecalc using hBin6Sw : (MpolyCtxPtrs ctx pool arena st6 ar6 ⋆
              _) m6)
      obtain ⟨alBD, dBD, FBD, hFBD, _, hRestBD⟩ := fmpzMpolyQBinPre_single_den_a
        (by framecalc using hUnp6 : (FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆ _) m6)
      obtain ⟨nvOD, hODNv⟩ :=
        fmpzMpolySlotCap_withDom_to_nv (by framecalc using hFBD : (WithDom (FmpzMpolySlotCap (out +
          40#64) 0) dOD ⋆ _) m6)
      have hNeOB : out + 40#64 ≠ bPtr + 40#64 :=
        fmpzMpolySlotCapNv_atCap_ne (m := m6) (by framecalc using hODNv)
      have hSetPre := fmpzMpolyUnaryCapPre_disj_pub hNeOB
        (by framecalc using hODNv :
          (WithDom (FmpzMpolySlotCapNv (out + 40#64) nvOD 0) dOD ⋆
           WithDom (FmpzMpolyAtCap st6 (bPtr + 40#64) B.den alBD) dBD ⋆ _) m6)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st6, ar6, B.den, nvOD, 0, alBD, dOD, dBD, _, hwfSt6, hwfAr6,
        by framecalc using hSetPre, ?_⟩
      dsimp only; intro rcS ar7 alOD7 dOD7 m7 _ hwfAr7 hExtAr67 hCons67 _
      have hExtAr07 := ArenaState.Extends.trans hExtAr06 hExtAr67
      have hCons7 := arena_conserves_q_upd5_5 hExtAr06 hExtAr67 hwfAr7 hCons6 hCons67
      refine ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hNeOB' : out + 40 ≠ bPtr + 40 := hNeOB
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm7;
        simp only [hNeOB', ↓reduceIte] at hm7
        have hBin7Sw := hRestBD st6 m7 _ (PoolState.Extends.refl st6) (by framecalc using hm7)
        have hBin7 := fmpzMpolyQBinPre_swap_ab (by framecalc using hBin7Sw :
          (FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆ _) m7)
        have hN7 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hBin7 : (WithDom (FmpzMpolyAtCap st6 out NOut alON6) dON6 ⋆ _) m7)
        have hD7 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hN7 : (WithDom (FmpzMpolyAtCap st6 (out + 40#64) B.den alOD7) dOD7 ⋆
                _) m7)
        have hOM := withDom_sep_merge (by framecalc using hD7 :
          (WithDom (FmpzMpolyAt st6 out NOut) dON6 ⋆
            WithDom (FmpzMpolyAt st6 (out + 40#64) B.den) dOD7 ⋆ _) m7)
        have hRawO := withDom_mono_pred (P' := FmpzMpolyQRawAt st6 out ⟨NOut, B.den⟩)
          (fun _ h => ⟨by dsimp [NOut]; split <;> exact hnvEq.trans hcanB.1, hcanB.2.2.2.1, h⟩) hOM
        have hCtx7 := mpolyCtxPtrs_pack (m := m7) (by framecalc using hRawO)
        exact hJ1 m7 (q_addsub_retire_t12 (mR := m7)
          (PT1 := FmpzMpolyAtCap st5 t1 Q1 alT1_4)
          (PT2 := FmpzMpolyAtCap st6 t2 (mpolyMul A.num Q1) alT2_5)
          hwfSt6 hExtSt06 hwfAr7 hExtAr07 hCons7
          (mpolyQEquiv_addsub_div_b hcanA hcanB hnvEq hQ1Can
            (by rw [hQ1Nv, ← hcanB.1, hnvEq]) hQ1Div)
          (by framecalc using hCtx7))
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hNeOB' : out + 40 ≠ bPtr + 40 := hNeOB
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm7;
        simp only [hNeOB', ↓reduceIte] at hm7
        have hBin7Sw := hRestBD st6 m7 _ (PoolState.Extends.refl st6) (by framecalc using hm7)
        have hBin7 := fmpzMpolyQBinPre_swap_ab (by framecalc using hBin7Sw :
          (FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆ _) m7)
        have hCtx7 := mpolyCtxPtrs_pack (m := m7) (by framecalc using hBin7)
        exact q_addsub_fail_t12 (mF := m7)
          (PT1 := FmpzMpolyAtCap st5 t1 Q1 alT1_4)
          (PT2 := FmpzMpolyAtCap st6 t2 (mpolyMul A.num Q1) alT2_5)
          (PON := FmpzMpolyAtCap st6 out NOut alON6)
          (POD := FmpzMpolySlotCap (out + 40#64) alOD7)
          hwfSt6 hExtSt06 hwfAr7 hExtAr07 hCons7 (by framecalc using hCtx7)
          (fun ar' hwf' hExt' hCons' => hQ0 st6 ar' m7 hwfSt6 hExtSt06 hwf' hExt' hCons')
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm6;
      simp only [hNe4, hNe5, hNe6, ↓reduceIte] at hm6
      have hFBN6 :=
        sep_mono (M := m6) (P := FBN st5) (P' := FBN st6) (fun _ h => hFBNm st5 st6 _ hExtSt56 h)
        (by framecalc using hm6)
      have hBin6Sw := hRestBN st6 m6 _ hExtSt56 (by framecalc using hFBN6)
      have hBin6 := fmpzMpolyQBinPre_swap_ab (by framecalc using hBin6Sw :
        (FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆ _) m6)
      exact q_addsub_fail_t12 (mF := m6)
        (PT1 := FmpzMpolyAtCap st5 t1 Q1 alT1_4)
        (PT2 := FmpzMpolyAtCap st6 t2 (mpolyMul A.num Q1) alT2_5)
        (PON := FmpzMpolySlotCap out alON6) (POD := FmpzMpolySlotCap (out + 40#64) 0)
        hwfSt6 hExtSt06 hwfAr6 hExtAr06 hCons6 (by framecalc using hBin6)
        (fun ar' hwf' hExt' hCons' => hQ0 st6 ar' m6 hwfSt6 hExtSt06 hwf' hExt' hCons')
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm5;
    simp only [hNe1, hNe2, hNe3, ↓reduceIte] at hm5
    have hFAN5 :=
      sep_mono (M := m5) (P := FAN st4) (P' := FAN st5) (fun _ h => hFANm st4 st5 _ hExtSt45 h)
      (by framecalc using hm5)
    have hBin5 := hRestAN st5 m5 _ hExtSt45 (by framecalc using hFAN5)
    exact q_addsub_fail_t12 (mF := m5)
      (PT1 := FmpzMpolyAtCap st5 t1 Q1 alT1_4) (PT2 := FmpzMpolySlotCap t2 alT2_5)
      (PON := FmpzMpolySlotCap out 0) (POD := FmpzMpolySlotCap (out + 40#64) 0)
      hwfSt5 hExtSt05 hwfAr5 hExtAr05 hCons5 (by framecalc using hBin5)
      (fun ar' hwf' hExt' hCons' => hQ0 st5 ar' m5 hwfSt5 hExtSt05 hwf' hExt' hCons')

private abbrev qAddsubTry2Expr (ctx arena aPtr bPtr isSub out t1 t2 : Val i64)
    (J2 : Cont []) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
    (Arg.var ctx, Arg.var t2, Arg.var bPtr, Arg.var t1, ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_addsub"
          (Arg.var ctx, Arg.var out, Arg.var aPtr, Arg.var t2, Arg.var isSub, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0,
            ())) fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var out, Arg.imm 40, ())) fun p =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p_1 =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_set"
                    (Arg.var arena, Arg.var p.fst, Arg.var p_1.fst, ()) fun p =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                      (Arg.var p.fst, Arg.imm 0, ())) fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J2 ())))

private theorem q_addsub_try2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctx pool arena resPtr aPtr bPtr isSub out t1 t2 : Val i64} {J2 : Cont []}
    {st st5 : PoolState} {ar ar5 : ArenaState} {A B : FmpzMpolyQ} {Q1 : FmpzMpoly}
    {alT1_5 alT2 : Nat} {dRes dT1_5 dT2 dON dOD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B) (hnvEq : A.num.nvars = B.num.nvars)
    (hQ1Nv : Q1.nvars = A.den.nvars) (hQ1Div : mpolyMul Q1 B.den = A.den)
    (hwfSt5 : st5.Wf) (hExtSt05 : st.Extends st5) (hwfAr5 : ar5.Wf) (hExtAr05 : ar.Extends ar5)
    (hCons5 : ar.Conserves ar5 dRes (fun k => dRes k ∨ dT2 k ∨ dT1_5 k ∨ dON k ∨ dOD k))
    (hP5 : (MpolyCtxPtrs ctx pool arena st5 ar5 ⋆
      WithDom (FmpzMpolyAtCap st5 t1 Q1 alT1_5) dT1_5 ⋆
      WithDom (FmpzMpolySlotCap t2 alT2) dT2 ⋆
      WithDom (FmpzMpolySlotCap out 0) dON ⋆ WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
      FmpzMpolyQBinPre st5 resPtr aPtr bPtr A B dRes ⋆ R) m5)
    (hJ2 : ∀ mR, qAddsubOutRawPost ctx pool arena resPtr aPtr bPtr out isSub st ar A B dRes R mR →
      J2 () mR)
    (hQ0 : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes →
      (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (qAddsubTry2Expr ctx arena aPtr bPtr isSub out t1 t2 J2) m5 := by
  dsimp only [qAddsubTry2Expr]
  have hQ1Can : mpolyIsCanonical Q1 := by
    rcases sep_iff.mp (by framecalc using hP5 : (WithDom (FmpzMpolyAtCap st5 t1 Q1 alT1_5) dT1_5 ⋆
          _) m5)
      with ⟨_, _, _, _, ⟨hq, _⟩, _⟩; exact hq.1
  have hSw5 := fmpzMpolyQBinPre_swap_ab (by framecalc using hP5 :
    (FmpzMpolyQBinPre st5 resPtr aPtr bPtr A B dRes ⋆ _) m5)
  obtain ⟨alBN, dBN, FBN, hFBN, hFBNm, hRestBN⟩ := fmpzMpolyQBinPre_single_num_a
    (by framecalc using hSw5 : (FmpzMpolyQBinPre st5 resPtr bPtr aPtr B A dRes ⋆ _) m5)
  have hNe1 : t2 ≠ bPtr := fmpzMpolySlotCap_atCap_ne (m := m5) (by framecalc using hFBN)
  have hNe2 : t2 ≠ t1 := fmpzMpolySlotCap_atCap_ne (m := m5) (by framecalc using hFBN)
  have hNe3 : bPtr ≠ t1 := fmpzMpolyAtCap_withDom_disj_ne (m := m5) (by framecalc using hFBN)
  have hMulPre := fmpzMpolyBinCapPre_disj3 hNe1 hNe2 hNe3 (by framecalc using hFBN :
    (WithDom (FmpzMpolySlotCap t2 alT2) dT2 ⋆ WithDom (FmpzMpolyAtCap st5 bPtr B.num alBN) dBN ⋆
     WithDom (FmpzMpolyAtCap st5 t1 Q1 alT1_5) dT1_5 ⋆ _) m5)
  refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st5, ar5, B.num, Q1, alT2, alBN, alT1_5, dT2, dBN, dT1_5, _,
    hwfSt5, hwfAr5, by rw [hQ1Nv, ← hcanA.1, hnvEq], by framecalc using hMulPre, ?_⟩
  dsimp only; intro rcM st6 ar6 alT2_6 dT2_6 m6 _ hwfSt6 hExtSt56 hwfAr6 hExtAr56 hCons56
  have hExtSt06 := PoolState.Extends.trans hExtSt05 hExtSt56
  have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
  have hCons6 := arena_conserves_q_upd5_2 hExtAr05 hExtAr56 hwfAr6 hCons5 hCons56
  refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm6;
    simp only [hNe1, hNe2, hNe3, ↓reduceIte] at hm6
    have hFBN6 :=
      sep_mono (M := m6) (P := FBN st5) (P' := FBN st6) (fun _ h => hFBNm st5 st6 _ hExtSt56 h)
      (by framecalc using hm6)
    have hBin6Sw := hRestBN st6 m6 _ hExtSt56 (by framecalc using hFBN6)
    have hBin6 := fmpzMpolyQBinPre_swap_ab (by framecalc using hBin6Sw :
      (FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆ _) m6)
    obtain ⟨alAN, dAN, FAN, hFAN, hFANm, hRestAN⟩ := fmpzMpolyQBinPre_single_num_a
      (by framecalc using hBin6 : (FmpzMpolyQBinPre st6 resPtr aPtr bPtr A B dRes ⋆ _) m6)
    have hNe4 : out ≠ aPtr := fmpzMpolySlotCap_atCap_ne (m := m6) (by framecalc using hFAN)
    have hNe5 : out ≠ t2 := fmpzMpolySlotCap_atCap_ne (m := m6) (by framecalc using hFAN)
    have hNe6 : aPtr ≠ t2 := fmpzMpolyAtCap_withDom_disj_ne (m := m6) (by framecalc using hFAN)
    have hAddPre := fmpzMpolyBinCapPre_disj3 hNe4 hNe5 hNe6 (by framecalc using hFAN :
      (WithDom (FmpzMpolySlotCap out 0) dON ⋆ WithDom (FmpzMpolyAtCap st6 aPtr A.num alAN) dAN ⋆
       WithDom (FmpzMpolyAtCap st6 t2 (mpolyMul B.num Q1) alT2_6) dT2_6 ⋆ _) m6)
    refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st6, ar6, A.num, mpolyMul B.num Q1, 0, alAN, alT2_6, dON, dAN, dT2_6, _,
      hwfSt6, hwfAr6, hnvEq, by framecalc using hAddPre, ?_⟩
    dsimp only; intro rcA st7 ar7 alON7 dON7 m7 _ hwfSt7 hExtSt67 hwfAr7 hExtAr67 hCons67
    have hExtSt07 := PoolState.Extends.trans hExtSt06 hExtSt67
    have hExtAr07 := ArenaState.Extends.trans hExtAr06 hExtAr67
    have hCons7 := arena_conserves_q_upd5_4 hExtAr06 hExtAr67 hwfAr7 hCons6 hCons67
    let NOut :=
      if isSub =
        0#64 then mpolyAdd A.num (mpolyMul B.num Q1) else mpolySub A.num (mpolyMul B.num Q1)
    refine ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm7;
      simp only [hNe4, hNe5, hNe6, ↓reduceIte] at hm7
      have hFAN7 :=
        sep_mono (M := m7) (P := FAN st6) (P' := FAN st7) (fun _ h => hFANm st6 st7 _ hExtSt67 h)
        (by framecalc using hm7)
      have hBin7 := hRestAN st7 m7 _ hExtSt67 (by framecalc using hFAN7)
      have hUnp7 :=
        mpolyCtxPtrs_unpack (by framecalc using hBin7 : (MpolyCtxPtrs ctx pool arena st7 ar7 ⋆
              _) m7)
      obtain ⟨alAD, dAD, FAD, hFAD, _, hRestAD⟩ := fmpzMpolyQBinPre_single_den_a
        (by framecalc using hUnp7 : (FmpzMpolyQBinPre st7 resPtr aPtr bPtr A B dRes ⋆ _) m7)
      obtain ⟨nvOD, hODNv⟩ :=
        fmpzMpolySlotCap_withDom_to_nv (by framecalc using hFAD : (WithDom (FmpzMpolySlotCap (out +
          40#64) 0) dOD ⋆ _) m7)
      have hNeOA : out + 40#64 ≠ aPtr + 40#64 :=
        fmpzMpolySlotCapNv_atCap_ne (m := m7) (by framecalc using hODNv)
      have hSetPre := fmpzMpolyUnaryCapPre_disj_pub hNeOA
        (by framecalc using hODNv :
          (WithDom (FmpzMpolySlotCapNv (out + 40#64) nvOD 0) dOD ⋆
           WithDom (FmpzMpolyAtCap st7 (aPtr + 40#64) A.den alAD) dAD ⋆ _) m7)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st7, ar7, A.den, nvOD, 0, alAD, dOD, dAD, _, hwfSt7, hwfAr7,
        by framecalc using hSetPre, ?_⟩
      dsimp only; intro rcS ar8 alOD8 dOD8 m8 _ hwfAr8 hExtAr78 hCons78 _
      have hExtAr08 := ArenaState.Extends.trans hExtAr07 hExtAr78
      have hCons8 := arena_conserves_q_upd5_5 hExtAr07 hExtAr78 hwfAr8 hCons7 hCons78
      refine ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hNeOA' : out + 40 ≠ aPtr + 40 := hNeOA
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm8;
        simp only [hNeOA', ↓reduceIte] at hm8
        have hBin8 := hRestAD st7 m8 _ (PoolState.Extends.refl st7) (by framecalc using hm8)
        have hN8 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hBin8 : (WithDom (FmpzMpolyAtCap st7 out NOut alON7) dON7 ⋆ _) m8)
        have hD8 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hN8 : (WithDom (FmpzMpolyAtCap st7 (out + 40#64) A.den alOD8) dOD8 ⋆
                _) m8)
        have hOM := withDom_sep_merge (by framecalc using hD8 :
          (WithDom (FmpzMpolyAt st7 out NOut) dON7 ⋆
            WithDom (FmpzMpolyAt st7 (out + 40#64) A.den) dOD8 ⋆ _) m8)
        have hRawO := withDom_mono_pred (P' := FmpzMpolyQRawAt st7 out ⟨NOut, A.den⟩)
          (fun _ h => ⟨by dsimp [NOut]; split <;> exact hcanA.1, hcanA.2.2.2.1, h⟩) hOM
        have hCtx8 := mpolyCtxPtrs_pack (m := m8) (by framecalc using hRawO)
        exact hJ2 m8 (q_addsub_retire_t12 (mR := m8)
          (PT1 := FmpzMpolyAtCap st6 t1 Q1 alT1_5)
          (PT2 := FmpzMpolyAtCap st7 t2 (mpolyMul B.num Q1) alT2_6)
          hwfSt7 hExtSt07 hwfAr8 hExtAr08 hCons8
          (mpolyQEquiv_addsub_div_a hcanA hcanB hnvEq hQ1Can (by rw [hQ1Nv, ← hcanA.1]) hQ1Div)
          (by framecalc using hCtx8))
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hNeOA' : out + 40 ≠ aPtr + 40 := hNeOA
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm8;
        simp only [hNeOA', ↓reduceIte] at hm8
        have hBin8 := hRestAD st7 m8 _ (PoolState.Extends.refl st7) (by framecalc using hm8)
        have hCtx8 := mpolyCtxPtrs_pack (m := m8) (by framecalc using hBin8)
        exact q_addsub_fail_t12 (mF := m8)
          (PT1 := FmpzMpolyAtCap st6 t1 Q1 alT1_5)
          (PT2 := FmpzMpolyAtCap st7 t2 (mpolyMul B.num Q1) alT2_6)
          (PON := FmpzMpolyAtCap st7 out NOut alON7)
          (POD := FmpzMpolySlotCap (out + 40#64) alOD8)
          hwfSt7 hExtSt07 hwfAr8 hExtAr08 hCons8 (by framecalc using hCtx8)
          (fun ar' hwf' hExt' hCons' => hQ0 st7 ar' m8 hwfSt7 hExtSt07 hwf' hExt' hCons')
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm7;
      simp only [hNe4, hNe5, hNe6, ↓reduceIte] at hm7
      have hFAN7 :=
        sep_mono (M := m7) (P := FAN st6) (P' := FAN st7) (fun _ h => hFANm st6 st7 _ hExtSt67 h)
        (by framecalc using hm7)
      have hBin7 := hRestAN st7 m7 _ hExtSt67 (by framecalc using hFAN7)
      exact q_addsub_fail_t12 (mF := m7)
        (PT1 := FmpzMpolyAtCap st6 t1 Q1 alT1_5)
        (PT2 := FmpzMpolyAtCap st7 t2 (mpolyMul B.num Q1) alT2_6)
        (PON := FmpzMpolySlotCap out alON7) (POD := FmpzMpolySlotCap (out + 40#64) 0)
        hwfSt7 hExtSt07 hwfAr7 hExtAr07 hCons7 (by framecalc using hBin7)
        (fun ar' hwf' hExt' hCons' => hQ0 st7 ar' m7 hwfSt7 hExtSt07 hwf' hExt' hCons')
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm6;
    simp only [hNe1, hNe2, hNe3, ↓reduceIte] at hm6
    have hFBN6 :=
      sep_mono (M := m6) (P := FBN st5) (P' := FBN st6) (fun _ h => hFBNm st5 st6 _ hExtSt56 h)
      (by framecalc using hm6)
    have hBin6Sw := hRestBN st6 m6 _ hExtSt56 (by framecalc using hFBN6)
    have hBin6 := fmpzMpolyQBinPre_swap_ab (by framecalc using hBin6Sw :
      (FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆ _) m6)
    exact q_addsub_fail_t12 (mF := m6)
      (PT1 := FmpzMpolyAtCap st6 t1 Q1 alT1_5) (PT2 := FmpzMpolySlotCap t2 alT2_6)
      (PON := FmpzMpolySlotCap out 0) (POD := FmpzMpolySlotCap (out + 40#64) 0)
      hwfSt6 hExtSt06 hwfAr6 hExtAr06 hCons6 (by framecalc using hBin6)
      (fun ar' hwf' hExt' hCons' => hQ0 st6 ar' m6 hwfSt6 hExtSt06 hwf' hExt' hCons')

private abbrev qAddsubGenExpr (ctx aPtr bPtr isSub out t1 t2 : Val i64)
    (J2 : Cont []) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
    (Arg.var ctx, Arg.var t1, Arg.var aPtr, Arg.var (bPtr + 40#64), ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
            (Arg.var ctx, Arg.var t2, Arg.var bPtr, Arg.var p.fst, ()) fun p =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0,
              ())) fun p =>
              Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_addsub"
                  (Arg.var ctx, Arg.var out, Arg.var t1, Arg.var t2, Arg.var isSub, ()) fun p =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var p.fst, Arg.imm 0, ())) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var out, Arg.imm 40, ())) fun p =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p_1 =>
                          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40,
                                ())) fun p_2 =>
                            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
                              (Arg.var ctx, Arg.var p.fst, Arg.var p_1.fst, Arg.var p_2.fst,
                                ()) fun p =>
                              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                (Arg.var p.fst, Arg.imm 0, ())) fun p =>
                                Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                                  (Expr.jump J2 ()))))

private theorem q_addsub_gen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec)
    {ctx pool arena resPtr aPtr bPtr isSub out t1 t2 : Val i64} {J2 : Cont []}
    {st st5 : PoolState} {ar ar5 : ArenaState} {A B : FmpzMpolyQ}
    {alT1_5 alT2 : Nat} {dRes dT1_5 dT2 dON dOD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B) (hnvEq : A.num.nvars = B.num.nvars)
    (hRawNv : (qAddsubRaw A B isSub).num.nvars = (qAddsubRaw A B isSub).den.nvars)
    (hwfSt5 : st5.Wf) (hExtSt05 : st.Extends st5) (hwfAr5 : ar5.Wf) (hExtAr05 : ar.Extends ar5)
    (hCons5 : ar.Conserves ar5 dRes (fun k => dRes k ∨ dT2 k ∨ dT1_5 k ∨ dON k ∨ dOD k))
    (hF5 : (MpolyCtxPtrs ctx pool arena st5 ar5 ⋆
      WithDom (FmpzMpolySlotCap t1 alT1_5) dT1_5 ⋆
      WithDom (FmpzMpolySlotCap t2 alT2) dT2 ⋆
      WithDom (FmpzMpolySlotCap out 0) dON ⋆ WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
      FmpzMpolyQBinPre st5 resPtr aPtr bPtr A B dRes ⋆ R) m5)
    (hJ2 : ∀ mR, qAddsubOutRawPost ctx pool arena resPtr aPtr bPtr out isSub st ar A B dRes R mR →
      J2 () mR)
    (hQ0 : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes →
      (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (qAddsubGenExpr ctx aPtr bPtr isSub out t1 t2 J2) m5 := by
  dsimp only [qAddsubGenExpr]
  obtain ⟨al5, al6, d5, d6, FM1, hPreM1, hFM1m, hPostM1, hFailM1⟩ :=
    fmpzMpolyQBinPre_pair_numA_denB (by framecalc using hF5 :
      (WithDom (FmpzMpolySlotCap t1 alT1_5) dT1_5 ⋆ FmpzMpolyQBinPre st5 resPtr aPtr bPtr A B dRes ⋆
        _) m5)
  refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val, lift2]
  refine ⟨pool, arena, st5, ar5, A.num, B.den, alT1_5, al5, al6, dT1_5, d5, d6, _,
    hwfSt5, hwfAr5, by rw [← hcanB.1, hnvEq], by framecalc using hPreM1, ?_⟩
  dsimp only; intro rcM1 st6 ar6 alT1_6 dT1_6 m6 _ hwfSt6 hExtSt56 hwfAr6 hExtAr56 hCons56
  have hExtSt06 := PoolState.Extends.trans hExtSt05 hExtSt56
  have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
  have hCons6 := arena_conserves_q_upd5_3 hExtAr05 hExtAr56 hwfAr6 hCons5 hCons56
  refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hFM1 :=
      sep_mono (M := m6) (P := FM1 st5) (P' := FM1 st6) (fun _ h => hFM1m st5 st6 _ hExtSt56 h)
      (by framecalc using hm6)
    have hP6 :=
      hPostM1 st6 (mpolyMul A.num B.den) alT1_6 dT1_6 m6 _ hExtSt56 (by framecalc using hFM1)
    have hSw6 := fmpzMpolyQBinPre_swap_ab (by framecalc using hP6 :
      (FmpzMpolyQBinPre st6 resPtr aPtr bPtr A B dRes ⋆ _) m6)
    obtain ⟨al7, al8, d7, d8, FM2, hPreM2, hFM2m, hPostM2, hFailM2⟩ :=
      fmpzMpolyQBinPre_pair_numA_denB (by framecalc using hSw6 :
        (WithDom (FmpzMpolySlotCap t2 alT2) dT2 ⋆ FmpzMpolyQBinPre st6 resPtr bPtr aPtr B A dRes ⋆
          _) m6)
    refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨pool, arena, st6, ar6, B.num, A.den, alT2, al7, al8, dT2, d7, d8, _,
      hwfSt6, hwfAr6, by rw [← hcanA.1, hnvEq], by framecalc using hPreM2, ?_⟩
    dsimp only; intro rcM2 st7 ar7 alT2_7 dT2_7 m7 _ hwfSt7 hExtSt67 hwfAr7 hExtAr67 hCons67
    have hExtSt07 := PoolState.Extends.trans hExtSt06 hExtSt67
    have hExtAr07 := ArenaState.Extends.trans hExtAr06 hExtAr67
    have hCons7 := arena_conserves_q_upd5_2 hExtAr06 hExtAr67 hwfAr7 hCons6 hCons67
    refine ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hFM2 :=
        sep_mono (M := m7) (P := FM2 st6) (P' := FM2 st7) (fun _ h => hFM2m st6 st7 _ hExtSt67 h)
        (by framecalc using hm7)
      have hP7Sw :=
        hPostM2 st7 (mpolyMul B.num A.den) alT2_7 dT2_7 m7 _ hExtSt67 (by framecalc using hFM2)
      have hP7 := fmpzMpolyQBinPre_swap_ab (by framecalc using hP7Sw :
        (FmpzMpolyQBinPre st7 resPtr bPtr aPtr B A dRes ⋆ _) m7)
      have hT1M :=
        sep_mono (M := m7) (P :=
              WithDom (FmpzMpolyAtCap st6 t1 (mpolyMul A.num B.den) alT1_6) dT1_6)
        (P' := WithDom (FmpzMpolyAtCap st7 t1 (mpolyMul A.num B.den) alT1_6) dT1_6)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtSt67 hw.1, hw.2⟩) (by framecalc using hP7)
      have hNe1 : out ≠ t1 := fmpzMpolySlotCap_atCap_ne (m := m7) (by framecalc using hT1M)
      have hNe2 : out ≠ t2 := fmpzMpolySlotCap_atCap_ne (m := m7) (by framecalc using hT1M)
      have hNe3 : t1 ≠ t2 := fmpzMpolyAtCap_withDom_disj_ne (m := m7) (by framecalc using hT1M)
      have hAddPre := fmpzMpolyBinCapPre_disj3 hNe1 hNe2 hNe3 (by framecalc using hT1M :
        (WithDom (FmpzMpolySlotCap out 0) dON ⋆
         WithDom (FmpzMpolyAtCap st7 t1 (mpolyMul A.num B.den) alT1_6) dT1_6 ⋆
         WithDom (FmpzMpolyAtCap st7 t2 (mpolyMul B.num A.den) alT2_7) dT2_7 ⋆ _) m7)
      refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st7, ar7, mpolyMul A.num B.den, mpolyMul B.num A.den, 0, alT1_6, alT2_7,
        dON, dT1_6, dT2_7, _, hwfSt7, hwfAr7, hnvEq, by framecalc using hAddPre, ?_⟩
      dsimp only; intro rcA st8 ar8 alON8 dON8 m8 _ hwfSt8 hExtSt78 hwfAr8 hExtAr78 hCons78
      have hExtSt08 := PoolState.Extends.trans hExtSt07 hExtSt78
      have hExtAr08 := ArenaState.Extends.trans hExtAr07 hExtAr78
      have hCons8 := arena_conserves_q_upd5_4 hExtAr07 hExtAr78 hwfAr8 hCons7 hCons78
      refine ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm8;
        simp only [hNe1, hNe2, hNe3, ↓reduceIte] at hm8
        have hBin8 := sep_mono (M := m8) (P := FmpzMpolyQBinPre st7 resPtr aPtr bPtr A B dRes)
          (P' := FmpzMpolyQBinPre st8 resPtr aPtr bPtr A B dRes)
          (fun _ hb => FmpzMpolyQBinPre.mono hExtSt78 hb) (by framecalc using hm8)
        obtain ⟨al9, al10, d9, d10, FM3, hPreM3, hFM3m, hPostM3, hFailM3⟩ :=
          fmpzMpolyQBinPre_pair_den (by framecalc using hBin8 :
            (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
             FmpzMpolyQBinPre st8 resPtr aPtr bPtr A B dRes ⋆ _) m8)
        refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, arena, st8, ar8, A.den, B.den, 0, al9, al10, dOD, d9, d10, _,
          hwfSt8, hwfAr8, by rw [← hcanA.1, ← hcanB.1, hnvEq], by framecalc using hPreM3, ?_⟩
        dsimp only; intro rcM3 st9 ar9 alOD9 dOD9 m9 _ hwfSt9 hExtSt89 hwfAr9 hExtAr89 hCons89
        have hExtSt09 := PoolState.Extends.trans hExtSt08 hExtSt89
        have hExtAr09 := ArenaState.Extends.trans hExtAr08 hExtAr89
        have hCons9 := arena_conserves_q_upd5_5 hExtAr08 hExtAr89 hwfAr9 hCons8 hCons89
        refine ⟨fun h1 hm9 => ?_, fun h0 hm9 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hFM3 :=
            sep_mono (M := m9) (P := FM3 st8) (P' :=
                  FM3 st9) (fun _ h => hFM3m st8 st9 _ hExtSt89 h)
            (by framecalc using hm9)
          have hP9 :=
            hPostM3 st9 (mpolyMul A.den B.den) alOD9 dOD9 m9 _ hExtSt89 (by framecalc using hFM3)
          have hON9 :=
            sep_mono (M := m9) (P :=
                  WithDom (FmpzMpolyAtCap st8 out (qAddsubRaw A B isSub).num alON8) dON8)
            (P' := WithDom (FmpzMpolyAt st9 out (qAddsubRaw A B isSub).num) dON8)
            (fun _ hw => ⟨fmpzMpolyAtCap_to_at (FmpzMpolyAtCap.mono hExtSt89 hw.1), hw.2⟩)
            (by dsimp [qAddsubRaw]; split <;> framecalc using hP9)
          have hOD9 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
            (by framecalc using hON9 : (WithDom (FmpzMpolyAtCap st9 (out +
              40#64) (mpolyMul A.den B.den) alOD9) dOD9 ⋆ _) m9)
          have hOM := withDom_sep_merge (by framecalc using hOD9 :
            (WithDom (FmpzMpolyAt st9 out (qAddsubRaw A B isSub).num) dON8 ⋆
             WithDom (FmpzMpolyAt st9 (out + 40#64) (mpolyMul A.den B.den)) dOD9 ⋆ _) m9)
          have hDenNe : (mpolyMul A.den B.den).terms ≠ [] :=
            mpolyMul_ne_zero hcanA.2.2.1 hcanB.2.2.1 (by rw [← hcanA.1, ← hcanB.1, hnvEq])
              hcanA.2.2.2.1 hcanB.2.2.2.1
          have hRawO := withDom_mono_pred (P' := FmpzMpolyQRawAt st9 out (qAddsubRaw A B isSub))
            (fun _ h => ⟨hRawNv, by dsimp [qAddsubRaw]; split <;> exact hDenNe,
              by dsimp [qAddsubRaw] at h ⊢
                 by_cases h0 : isSub = 0#64 <;> simp only [h0, ↓reduceIte] at h ⊢ <;> exact h⟩) hOM
          exact hJ2 m9 (q_addsub_retire_t12 (mR := m9)
            (PT1 := FmpzMpolyAtCap st8 t1 (mpolyMul A.num B.den) alT1_6)
            (PT2 := FmpzMpolyAtCap st8 t2 (mpolyMul B.num A.den) alT2_7)
            hwfSt9 hExtSt09 hwfAr9 hExtAr09 hCons9 (mpolyQEquiv_refl _)
            (by framecalc using hRawO))
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hFM3 :=
            sep_mono (M := m9) (P := FM3 st8) (P' :=
                  FM3 st9) (fun _ h => hFM3m st8 st9 _ hExtSt89 h)
            (by framecalc using hm9)
          have hF9 := hFailM3 st9 alOD9 dOD9 m9 _ hExtSt89 (by framecalc using hFM3)
          exact q_addsub_fail_t12 (mF := m9)
            (PT1 := FmpzMpolyAtCap st8 t1 (mpolyMul A.num B.den) alT1_6)
            (PT2 := FmpzMpolyAtCap st8 t2 (mpolyMul B.num A.den) alT2_7)
            (PON := FmpzMpolyAtCap st8 out (qAddsubRaw A B isSub).num alON8)
            (POD := FmpzMpolySlotCap (out + 40#64) alOD9)
            hwfSt9 hExtSt09 hwfAr9 hExtAr09 hCons9
            (by dsimp [qAddsubRaw]; split <;> framecalc using hF9)
            (fun ar' hwf' hExt' hCons' => hQ0 st9 ar' m9 hwfSt9 hExtSt09 hwf' hExt' hCons')
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm8;
        simp only [hNe1, hNe2, hNe3, ↓reduceIte] at hm8
        have hBin8 := sep_mono (M := m8) (P := FmpzMpolyQBinPre st7 resPtr aPtr bPtr A B dRes)
          (P' := FmpzMpolyQBinPre st8 resPtr aPtr bPtr A B dRes)
          (fun _ hb => FmpzMpolyQBinPre.mono hExtSt78 hb) (by framecalc using hm8)
        exact q_addsub_fail_t12 (mF := m8)
          (PT1 := FmpzMpolyAtCap st8 t1 (mpolyMul A.num B.den) alT1_6)
          (PT2 := FmpzMpolyAtCap st8 t2 (mpolyMul B.num A.den) alT2_7)
          (PON := FmpzMpolySlotCap out alON8) (POD := FmpzMpolySlotCap (out + 40#64) 0)
          hwfSt8 hExtSt08 hwfAr8 hExtAr08 hCons8 (by framecalc using hBin8)
          (fun ar' hwf' hExt' hCons' => hQ0 st8 ar' m8 hwfSt8 hExtSt08 hwf' hExt' hCons')
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hFM2 :=
        sep_mono (M := m7) (P := FM2 st6) (P' := FM2 st7) (fun _ h => hFM2m st6 st7 _ hExtSt67 h)
        (by framecalc using hm7)
      have hF7Sw := hFailM2 st7 alT2_7 dT2_7 m7 _ hExtSt67 (by framecalc using hFM2)
      have hF7 := fmpzMpolyQBinPre_swap_ab (by framecalc using hF7Sw :
        (FmpzMpolyQBinPre st7 resPtr bPtr aPtr B A dRes ⋆ _) m7)
      exact q_addsub_fail_t12 (mF := m7)
        (PT1 := FmpzMpolyAtCap st6 t1 (mpolyMul A.num B.den) alT1_6)
        (PT2 := FmpzMpolySlotCap t2 alT2_7)
        (PON := FmpzMpolySlotCap out 0) (POD := FmpzMpolySlotCap (out + 40#64) 0)
        hwfSt7 hExtSt07 hwfAr7 hExtAr07 hCons7 (by framecalc using hF7)
        (fun ar' hwf' hExt' hCons' => hQ0 st7 ar' m7 hwfSt7 hExtSt07 hwf' hExt' hCons')
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hFM1 :=
      sep_mono (M := m6) (P := FM1 st5) (P' := FM1 st6) (fun _ h => hFM1m st5 st6 _ hExtSt56 h)
      (by framecalc using hm6)
    have hF6 := hFailM1 st6 alT1_6 dT1_6 m6 _ hExtSt56 (by framecalc using hFM1)
    exact q_addsub_fail_t12 (mF := m6)
      (PT1 := FmpzMpolySlotCap t1 alT1_6) (PT2 := FmpzMpolySlotCap t2 alT2)
      (PON := FmpzMpolySlotCap out 0) (POD := FmpzMpolySlotCap (out + 40#64) 0)
      hwfSt6 hExtSt06 hwfAr6 hExtAr06 hCons6 (by framecalc using hF6)
      (fun ar' hwf' hExt' hCons' => hQ0 st6 ar' m6 hwfSt6 hExtSt06 hwf' hExt' hCons')

private theorem q_addsub_raw_ok {A B : FmpzMpolyQ} {isSub : BitVec 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B) (hnvEq :
          A.num.nvars = B.num.nvars) :
    mpolyExpLenOk (qAddsubRaw A B isSub).num ∧ mpolyExpLenOk (qAddsubRaw A B isSub).den ∧
      (qAddsubRaw A B isSub).num.nvars = (qAddsubRaw A B isSub).den.nvars := by
  have h1 : mpolyExpLenOk A.num := fun t ht => (hcanA.2.1.1 t ht).2
  have h2 : mpolyExpLenOk A.den := fun t ht => (hcanA.2.2.1.1 t ht).2
  have h3 : mpolyExpLenOk B.num := fun t ht => (hcanB.2.1.1 t ht).2
  have h4 : mpolyExpLenOk B.den := fun t ht => (hcanB.2.2.1.1 t ht).2
  have hABd : mpolyExpLenOk (mpolyMul A.num B.den) :=
    fun t ht => ((mpolyMul_isCanonical h1 h4 (hnvEq.trans hcanB.1)).1 t ht).2
  have hBAd : mpolyExpLenOk (mpolyMul B.num A.den) :=
    fun t ht => ((mpolyMul_isCanonical h3 h2 (hnvEq.symm.trans hcanA.1)).1 t ht).2
  have hDD : mpolyExpLenOk (mpolyMul A.den B.den) :=
    fun t ht => ((mpolyMul_isCanonical h2 h4 (hcanA.1.symm.trans (hnvEq.trans hcanB.1))).1 t ht).2
  dsimp only [qAddsubRaw]; split
  · exact ⟨fun t ht => ((mpolyAdd_isCanonical hABd hBAd hnvEq).1 t ht).2, hDD, hcanA.1⟩
  · exact ⟨fun t ht => ((mpolySub_isCanonical hABd hBAd hnvEq).1 t ht).2, hDD, hcanA.1⟩

private theorem q_addsub_binRest_mono {st st2 : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {m' : Mem 64} {R' : Mem 64 → Prop} (hExt : st.Extends st2)
    (hm' : (FmpzMpolyQBinRest st resPtr aPtr bPtr A B ⋆ R') m') :
    (FmpzMpolyQBinRest st2 resPtr aPtr bPtr A B ⋆ R') m' := by
  refine sep_mono (P := FmpzMpolyQBinRest st resPtr aPtr bPtr A B)
    (P' := FmpzMpolyQBinRest st2 resPtr aPtr bPtr A B) (fun _ hr => ?_) hm'
  unfold FmpzMpolyQBinRest at hr ⊢
  by_cases h1 : resPtr = aPtr
  · subst h1; simp only [↓reduceIte] at hr ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hr ⊢; exact hr
    · simp only [h2, ↓reduceIte] at hr ⊢; exact fmpzMpolyQAt_mono hExt hr
  · simp only [h1, ↓reduceIte] at hr ⊢
    by_cases h2 : resPtr = bPtr
    · simp only [h2, ↓reduceIte] at hr ⊢; exact fmpzMpolyQAt_mono hExt hr
    · simp only [h2, ↓reduceIte] at hr ⊢
      by_cases h3 : aPtr = bPtr
      · simp only [h3, ↓reduceIte] at hr ⊢; exact fmpzMpolyQAt_mono hExt hr
      · simp only [h3, ↓reduceIte] at hr ⊢
        exact sep_mono2_mp (fun _ h => fmpzMpolyQAt_mono hExt h)
          (fun _ h => fmpzMpolyQAt_mono hExt h) hr

set_option maxHeartbeats 1200000 in
/-- `fmpz_mpoly_q_addsub(ctx, res, a, b, is_sub) -> {0, 1}`: aliasing-safe exact `A ± B`. -/
theorem fmpz_mpoly_q_addsub_wp (Γ : Env)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hEqual : Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualSpec)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec) :
    ∀ xs m Q X, fmpzMpolyQAddsubSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_addsub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, isSub, ⟨⟩⟩ m Q X
    ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  let raw : FmpzMpolyQ :=
    if isSub = 0#64 then
      ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
    else
      ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
  obtain ⟨pool, arena,
        hCtx⟩ := mpolyCtxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hUnpCtx := mpolyCtxPtrs_unpack hCtx
  obtain ⟨hcanA, hnvALt, hANLt, hADLt, hldNvA, hldAN, hldAD⟩ :=
    fmpzMpolyQBinPre_read_a (m := m) (by framecalc using hUnpCtx)
  obtain ⟨hcanB, hnvBLt, hBNLt, hBDLt, hldNvB, hldBN, hldBD⟩ :=
    fmpzMpolyQBinPre_read_b (m := m) (by framecalc using hUnpCtx)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hUnpCtx)
  have hnvANat : (BitVec.ofNat 64 A.num.nvars).toNat = A.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hANNat : (BitVec.ofNat 64 A.num.terms.length).toNat = A.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNNat : (BitVec.ofNat 64 B.num.terms.length).toNat = B.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hBDNe0 : BitVec.ofNat 64 B.den.terms.length ≠ 0#64 := fun h => hcanB.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hRawOk := q_addsub_raw_ok (isSub := isSub) hcanA hcanB hnvEq
  have hABEq : aPtr = bPtr → A = B := fmpzMpolyQBinPre_a_eq_b (by framecalc using hUnpCtx :
    (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
  have hpA56 : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hpB56 : bPtr + 40#64 + 16#64 = bPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpA56] at hldAD; rw [hpB56] at hldBD
  dsimp only [Func.wp, fmpz_mpoly_q_addsub, fmpz_mpoly_q_addsub_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, BitVec.ofNat 64 B.num.nvars, hldNvB,
    fun h => absurd (by rw [hnvEq] : BitVec.ofNat 64 A.num.nvars = BitVec.ofNat 64 B.num.nvars) h,
    fun _ => ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, fun h => absurd h hADNe0,
      fun _ => ⟨BitVec.ofNat 64 B.den.terms.length, hldBD, fun h => absurd h hBDNe0, fun _ => ?_⟩⟩⟩
  refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 A.num.nvars, hldNvA,
    BitVec.ofNat 64 B.num.terms.length, hldBN, ?_⟩
  fbranch hB0 hBNz
  · -- b->num == 0 -> return q_set(arena, res, a)
    have hBNil : B.num.terms = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hB0; rw [hBNNat] at this; exact this)
    obtain ⟨dA', FA, hUA, _, hPostA, hFailA⟩ := fmpzMpolyQBinPre_to_unary_a
      (by framecalc using hUnpCtx : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
    refine wp_call_spec hQSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, dRes, dA', _, hwfSt, hwfAr, by framecalc using hUA, ?_⟩
    dsimp only; intro rc ar1 dRes1 m1 _ hwf1 hExt1 hCons1
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1
      have hB1 := hPostA st A dRes1 m1 _ (PoolState.Extends.refl st) (by framecalc using hm1)
      have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m1) (by framecalc using hB1))
      exact (hQ 1#64 st ar1 dRes1 m1 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
        hwf1 hExt1 hCons1).1 rfl A (mpolyQEquiv_addsub_zero_right hcanA hcanB hnvEq hBNil)
        (by framecalc using hCtx1)
    · subst h0
      have hB1 := hFailA st dRes1 m1 _ (PoolState.Extends.refl st) (by framecalc using hm1)
      have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m1) (by framecalc using hB1))
      exact (hQ 0#64 st ar1 dRes1 m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
        hwf1 hExt1 hCons1).2 rfl (by framecalc using hCtx1)
  · refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
    fbranch hA0 hANz
    · -- a->num == 0 -> q_set(arena, res, b); return is_sub ? neg(ctx, &res->num, &res->num) : 1
      have hANil : A.num.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hA0; rw [hANNat] at this; exact this)
      have hSw := fmpzMpolyQBinPre_swap_ab (by framecalc using hUnpCtx :
        (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
      obtain ⟨dB', FB, hUB, hFBm, hPostB, hFailB⟩ := fmpzMpolyQBinPre_to_unary_a
        (by framecalc using hSw : (FmpzMpolyQBinPre st resPtr bPtr aPtr B A dRes ⋆ _) m)
      refine wp_call_spec hQSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, B, dRes, dB', _, hwfSt, hwfAr, by framecalc using hUB, ?_⟩
      dsimp only; intro rc1 ar1 dRes1 m1 _ hwf1 hExt01 hCons01
      refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        fjoin_vars (inv := fun rc2 m2 =>
          ∃ (st2 : PoolState) (ar2 : ArenaState) (dRes2 : BitVec 64 → Prop),
            (rc2 = 0#64 ∨ rc2 = 1#64) ∧ st2.Wf ∧ st.Extends st2 ∧
            ar2.Wf ∧ ar.Extends ar2 ∧ ar.Conserves ar2 dRes dRes2 ∧
            (rc2 = 1#64 →
              let Out : FmpzMpolyQ := if isSub = 0#64 then B else ⟨mpolyNeg B.num, B.den⟩
              (FlintPolyCtxAt ctx st2 ar2 ⋆ FmpzMpolyQBinPost st2 resPtr aPtr bPtr A B Out dRes2 ⋆
                R) m2) ∧
            (rc2 = 0#64 →
              (FlintPolyCtxAt ctx st2 ar2 ⋆ FmpzMpolyQBinFail st2 resPtr aPtr bPtr A B dRes2 ⋆
                R) m2))
        · rintro ⟨st2, ar2, dRes2, hrc2, hwfSt2, hExtSt2, hwfAr2, hExtAr2, hCons2, hOk2, hFl2⟩
          rcases hrc2 with rfl | rfl
          · exact (hQ 0#64 st2 ar2 dRes2 m2 (Or.inl rfl) hwfSt2 hExtSt2 hwfAr2 hExtAr2 hCons2).2
              rfl (hFl2 rfl)
          · exact (hQ 1#64 st2 ar2 dRes2 m2 (Or.inr rfl) hwfSt2 hExtSt2 hwfAr2 hExtAr2 hCons2).1
              rfl _ (mpolyQEquiv_addsub_zero_left hcanA hcanB hnvEq hANil) (hOk2 rfl)
        · fbranch hSubNz hSubZ
          · have hSubNe0 : isSub ≠ 0#64 := hSubNz
            have hB1 := hPostB st B dRes1 m1 _ (PoolState.Extends.refl st) (by framecalc using hm1)
            unfold FmpzMpolyQBinPost at hB1
            have hRestSw := fmpzMpolyQBinRest_swap_ab hABEq (by framecalc using hB1 :
              (FmpzMpolyQBinRest st resPtr bPtr aPtr B A ⋆ _) m1)
            obtain ⟨dRN, dRD, hdREq, hSpR⟩ := withDom_sep_split (withDom_mono_pred
              (P' := FmpzMpolyAt st resPtr B.num ⋆
                FmpzMpolyAt st (resPtr + 40#64) B.den) (fun _ h => h.2)
              (by framecalc using hRestSw : (WithDom (FmpzMpolyQAt st resPtr B) dRes1 ⋆ _) m1))
            obtain ⟨alRN, hRNC⟩ :=
              fmpzMpolyAt_withDom_to_cap hnvBLt
                (by framecalc using hSpR : (WithDom (FmpzMpolyAt st resPtr B.num) dRN ⋆ _) m1)
            have hCtx1 := mpolyCtxPtrs_pack (m := m1) (by framecalc using hRNC)
            have hNegPre := sep_mono (M := m1)
              (P' := FmpzMpolyUnaryCapPre st resPtr resPtr B.num B.num.nvars alRN alRN dRN dRN)
              (fun _ h => by unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]; exact ⟨trivial,
                h⟩)
              (by framecalc using hCtx1 : (WithDom (FmpzMpolyAtCap st resPtr B.num alRN) dRN ⋆
                    _) m1)
            refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st, ar1, B.num, B.num.nvars, alRN, alRN, dRN, dRN, _,
              hwfSt, hwf1, by framecalc using hNegPre, ?_⟩
            dsimp only; intro rc2 st2 ar2 alRN2 dRN2 m2 _ hwfSt2 hExtSt12 hwfAr2 hExtAr12 hCons12 _
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
            have hCons02 : ar.Conserves ar2 dRes (fun k => dRN2 k ∨ dRD k) :=
              arena_conserves_trans_dom hExt01 hExtAr12 hwfAr2
                (arena_conserves_dom_iff (fun _ =>
                      Iff.rfl) hdREq hCons01) (arena_conserves_pair_left hCons12)
            have hRestMono : ∀ (m' : Mem 64) (R' : Mem 64 → Prop),
                (FmpzMpolyQBinRest st resPtr aPtr bPtr A B ⋆ R') m' →
                (FmpzMpolyQBinRest st2 resPtr aPtr bPtr A B ⋆ R') m' :=
              fun _ _ => q_addsub_binRest_mono hExtSt12
            refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
            · subst h1
              unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm2;
              simp only [↓reduceIte] at hm2
              have hN2 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
                (by framecalc using hm2 : (WithDom
                      (FmpzMpolyAtCap st2 resPtr (mpolyNeg B.num) alRN2) dRN2 ⋆ _) m2)
              have hD2 :=
                sep_mono (M := m2) (P := WithDom (FmpzMpolyAt st (resPtr + 40#64) B.den) dRD)
                (P' := WithDom (FmpzMpolyAt st2 (resPtr + 40#64) B.den) dRD)
                (fun _ hw => ⟨FmpzMpolyAt.mono hExtSt12 hw.1, hw.2⟩) (by framecalc using hN2)
              have hR2 := hRestMono m2 _ (by framecalc using hD2)
              have hCtx2 :=
                mpolyCtxPtrs_to_at (by framecalc using hR2 : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆
                      _) m2)
              have hM2 := withDom_sep_merge (by framecalc using hCtx2 :
                (WithDom (FmpzMpolyAt st2 resPtr (mpolyNeg B.num)) dRN2 ⋆
                 WithDom (FmpzMpolyAt st2 (resPtr + 40#64) B.den) dRD ⋆ _) m2)
              have hOutCan : mpolyQIsCanonical ⟨mpolyNeg B.num, B.den⟩ :=
                ⟨by dsimp [mpolyNeg, mpolyCanon]; exact hcanB.1,
                 mpolyNeg_isCanonical (fun t ht => (hcanB.2.1.1 t ht).2),
                 hcanB.2.2.1, hcanB.2.2.2.1,
                 fun h =>
                   by rw [mpolyNeg_direct hcanB.2.1] at h; exact hcanB.2.2.2.2.1 (by simpa using h),
                 hcanB.2.2.2.2.2⟩
              have hQAt2 := withDom_mono_pred (P' := FmpzMpolyQAt st2 resPtr ⟨mpolyNeg B.num,
                B.den⟩)
                (fun _ h => ⟨hOutCan, h⟩) hM2
              exact hJ 1#64 m2 ⟨st2, ar2, fun k => dRN2 k ∨ dRD k, Or.inr rfl, hwfSt2, hExtSt12,
                hwfAr2, hExtAr02, hCons02, fun _ => by
                  dsimp only; simp only [hSubNe0, ↓reduceIte]; unfold FmpzMpolyQBinPost;
                  framecalc using hQAt2,
                fun h => absurd h (by decide)⟩
            · subst h0
              unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm2;
              simp only [↓reduceIte] at hm2
              have hN2 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
                (by framecalc using hm2 : (WithDom (FmpzMpolySlotCap resPtr alRN2) dRN2 ⋆ _) m2)
              have hD2 :=
                sep_mono (M := m2) (P := WithDom (FmpzMpolyAt st (resPtr + 40#64) B.den) dRD)
                (P' := WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD)
                (fun _ hw => ⟨fmpzMpolyAt_to_slot hw.1, hw.2⟩) (by framecalc using hN2)
              have hR2 := hRestMono m2 _ (by framecalc using hD2)
              have hCtx2 :=
                mpolyCtxPtrs_to_at (by framecalc using hR2 : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆
                      _) m2)
              have hM2 := withDom_sep_merge (by framecalc using hCtx2 :
                (WithDom (FmpzMpolySlot resPtr) dRN2 ⋆
                  WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆ _) m2)
              exact hJ 0#64 m2 ⟨st2, ar2, fun k => dRN2 k ∨ dRD k, Or.inl rfl, hwfSt2, hExtSt12,
                hwfAr2, hExtAr02, hCons02, fun h => absurd h (by decide), fun _ => by
                  unfold FmpzMpolyQBinFail FmpzMpolyQSlot; framecalc using hM2⟩
          · have hSubEq0 : isSub = 0#64 := hSubZ
            have hB1 := hPostB st B dRes1 m1 _ (PoolState.Extends.refl st) (by framecalc using hm1)
            unfold FmpzMpolyQBinPost at hB1
            have hRestSw := fmpzMpolyQBinRest_swap_ab hABEq (by framecalc using hB1 :
              (FmpzMpolyQBinRest st resPtr bPtr aPtr B A ⋆ _) m1)
            have hCtx1 :=
              mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m1) (by framecalc using hRestSw))
            exact hJ 1#64 m1 ⟨st, ar1, dRes1, Or.inr rfl, hwfSt, PoolState.Extends.refl st,
              hwf1, hExt01, hCons01, fun _ => by
                dsimp only; simp only [hSubEq0, ↓reduceIte]; unfold FmpzMpolyQBinPost;
                framecalc using hCtx1,
              fun h => absurd h (by decide)⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hB1 := hFailB st dRes1 m1 _ (PoolState.Extends.refl st) (by framecalc using hm1)
        unfold FmpzMpolyQBinFail at hB1
        have hRestSw := fmpzMpolyQBinRest_swap_ab hABEq (by framecalc using hB1 :
          (FmpzMpolyQBinRest st resPtr bPtr aPtr B A ⋆ _) m1)
        have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m1) (by framecalc using hRestSw))
        have hFail : (FlintPolyCtxAt ctx st ar1 ⋆ FmpzMpolyQBinFail st resPtr aPtr bPtr A B dRes1 ⋆
              R) m1 := by
          unfold FmpzMpolyQBinFail; framecalc using hCtx1
        exact (hQ 0#64 st ar1 dRes1 m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          hwf1 hExt01 hCons01).2 rfl hFail
    · -- Main case: both a->num and b->num nonzero; allocate `out = q_alloc_temp(arena, nv)`
      refine wp_call_spec hQAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, _, hwfAr, by framecalc using hUnpCtx, ?_⟩
      dsimp only; intro out ar1 dOut m1 hwf1 hExt01
      refine ⟨fun h0 harEq hm1 => ?_, fun hnz hConsOut hm1 => ?_⟩
      · subst h0; rcases harEq.symm with rfl; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m1) (by framecalc using hm1))
        have hFail1 := fmpzMpolyQBinPre_to_fail (by framecalc using hCtx1 :
          (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m1)
        exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
          (by framecalc using hFail1)
      · wp_unfold; refine ⟨fun h => absurd h hnz, fun _ => ?_⟩
        rw [hnvANat] at hm1
        obtain ⟨dON, dOD, hdOEq, hOSp⟩ := fmpzMpolyQEmptySlotNv_split
          (by framecalc using hm1 : (WithDom (FmpzMpolyQEmptySlotNv out A.num.nvars) dOut ⋆ _) m1)
        have hCons1 := arena_conserves_q_init (dRes := dRes) hExt01 hConsOut hdOEq
        let OutRawPost :=
          qAddsubOutRawPost ctx pool arena resPtr aPtr bPtr out isSub st ar A B dRes R
        refine wp_join0 OutRawPost (fun _ mR hOutR => ?_) (fun Jout hJout => ?_)
        · simp only [Blocks.get]
          exact q_addsub_tail_wp hQCanon hQSet hRawOk hOutR hQ
        · -- Dispatch on `fmpz_mpoly_equal(pool, &a->den, &b->den)`
          refine wp_call_spec hEqual ?_; dsimp only [vals, Arg.val, lift2]
          refine fmpzMpolyQBinPre_equal_den hwfSt (by framecalc using hOSp) ?_
          fbranch hEqDenNz hEqDenZ
          -- Branch 1: `A.den = B.den` -> `addsub(&out->num, &a->num, &b->num, is_sub);
          -- set(&out->den, &a->den)`
          ·
            have hDenEq : A.den = B.den := by
              by_cases h : A.den = B.den
              · exact h
              · simp [h] at hEqDenNz
            obtain ⟨al1, al2, d1, d2, F1, hPre1, hF1m, hPost1, hFail1⟩ :=
              fmpzMpolyQBinPre_pair_num (by framecalc using hOSp :
                (WithDom (FmpzMpolySlotCap out 0) dON ⋆
                  FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m1)
            have hCtx1 := mpolyCtxPtrs_pack (m := m1) (by framecalc using hPre1)
            refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st, ar1, A.num, B.num, 0, al1, al2, dON, d1, d2, _,
              hwfSt, hwf1, hnvEq, by framecalc using hCtx1, ?_⟩
            dsimp only; intro rc1 st2 ar2 alON2 dON2 m2 _ hwfSt2 hExtSt12 hwfAr2 hExtAr12 hCons12
            have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
            have hCons02 : ar.Conserves ar2 dRes (fun k => dRes k ∨ dON2 k ∨ dOD k) :=
              arena_conserves_trans_dom hExt01 hExtAr12 hwfAr2 hCons1
                (arena_conserves_pair_right (arena_conserves_pair_left hCons12))
            let N1 := if isSub = 0#64 then mpolyAdd A.num B.num else mpolySub A.num B.num
            refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hF1 :=
                sep_mono (M := m2) (P := F1 st) (P' := F1 st2) (fun _ h => hF1m st st2 _ hExtSt12 h)
                (by framecalc using hm2)
              have hRest1 := hPost1 st2 N1 alON2 dON2 m2 _ hExtSt12 (by framecalc using hF1)
              have hUnp2 :=
                mpolyCtxPtrs_unpack
                  (by framecalc using hRest1 : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ _) m2)
              obtain ⟨alAD, dAD, FA, hFA, _,
                    hRestFA⟩ := fmpzMpolyQBinPre_single_den_a (by framecalc using hUnp2 :
                (FmpzMpolyQBinPre st2 resPtr aPtr bPtr A B dRes ⋆ _) m2)
              obtain ⟨nvOD, hODNv⟩ :=
                fmpzMpolySlotCap_withDom_to_nv
                  (by framecalc using hFA : (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆ _) m2)
              have hNeOA : out + 40#64 ≠ aPtr + 40#64 :=
                fmpzMpolySlotCapNv_atCap_ne (m := m2) (by framecalc using hODNv)
              have hSetPre := fmpzMpolyUnaryCapPre_disj_pub hNeOA
                (by framecalc using hODNv :
                  (WithDom (FmpzMpolySlotCapNv (out + 40#64) nvOD 0) dOD ⋆
                   WithDom (FmpzMpolyAtCap st2 (aPtr + 40#64) A.den alAD) dAD ⋆ _) m2)
              refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
              refine ⟨st2, ar2, A.den, nvOD, 0, alAD, dOD, dAD, _, hwfSt2, hwfAr2,
                    by framecalc using hSetPre, ?_⟩
              dsimp only; intro rc2 ar3 alOD3 dOD3 m3 _ hwfAr3 hExtAr23 hCons23 _
              have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
              have hCons03 : ar.Conserves ar3 dRes (fun k => dRes k ∨ dON2 k ∨ dOD3 k) :=
                arena_conserves_trans_dom hExtAr02 hExtAr23 hwfAr3 hCons02
                  (arena_conserves_pair_right (arena_conserves_pair_right hCons23))
              refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
              · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                have hNeOA' : out + 40 ≠ aPtr + 40 := hNeOA
                unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm3;
                simp only [hNeOA', ↓reduceIte] at hm3
                have hBin3 := hRestFA st2 m3 _ (PoolState.Extends.refl st2) (by framecalc using hm3)
                have hN3 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
                  (by framecalc using hBin3 : (WithDom (FmpzMpolyAtCap st2 out N1 alON2) dON2 ⋆
                        _) m3)
                have hD3 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
                  (by framecalc using hN3 : (WithDom (FmpzMpolyAtCap st2 (out +
                    40#64) A.den alOD3) dOD3 ⋆ _) m3)
                have hOM := withDom_sep_merge (by framecalc using hD3 :
                  (WithDom (FmpzMpolyAt st2 out N1) dON2 ⋆
                    WithDom (FmpzMpolyAt st2 (out + 40#64) A.den) dOD3 ⋆ _) m3)
                have hRawO := withDom_mono_pred (P' := FmpzMpolyQRawAt st2 out ⟨N1, A.den⟩)
                  (fun _ h => ⟨by dsimp [N1]; split <;> exact hcanA.1, hcanA.2.2.2.1, h⟩) hOM
                have hCtx3 := mpolyCtxPtrs_pack (m := m3) (by framecalc using hRawO)
                exact hJout m3 ⟨st2, ar3, ⟨N1, A.den⟩, fun k => dON2 k ∨ dOD3 k, hwfSt2, hExtSt12,
                  hwfAr3, hExtAr03, hCons03, mpolyQEquiv_addsub_eq_den hcanA hcanB hnvEq hDenEq,
                  by framecalc using hCtx3⟩
              · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hNeOA' : out + 40 ≠ aPtr + 40 := hNeOA
                unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm3;
                simp only [hNeOA', ↓reduceIte] at hm3
                have hBin3 := hRestFA st2 m3 _ (PoolState.Extends.refl st2) (by framecalc using hm3)
                have hCtx3 := mpolyCtxPtrs_pack (m := m3) (by framecalc using hBin3)
                obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                  fmpzMpolyQ_retire_two_dom (m :=
                        m3) hwfAr3 hExtAr03 hCons03 (by framecalc using hCtx3)
                have hFail := fmpzMpolyQBinPre_to_fail (by framecalc using hm' :
                  (FmpzMpolyQBinPre st2 resPtr aPtr bPtr A B dRes ⋆ _) m3)
                exact (hQ 0#64 st2 ar' dRes m3 (Or.inl rfl) hwfSt2 hExtSt12 hwf' hExt' hCons').2
                  rfl (by framecalc using hFail)
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hF1 :=
                sep_mono (M := m2) (P := F1 st) (P' := F1 st2) (fun _ h => hF1m st st2 _ hExtSt12 h)
                (by framecalc using hm2)
              have hRest1 := hFail1 st2 alON2 dON2 m2 _ hExtSt12 (by framecalc using hF1)
              obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                fmpzMpolyQ_retire_two_dom (m :=
                      m2) hwfAr2 hExtAr02 hCons02 (by framecalc using hRest1)
              have hFail := fmpzMpolyQBinPre_to_fail (by framecalc using hm' :
                (FmpzMpolyQBinPre st2 resPtr aPtr bPtr A B dRes ⋆ _) m2)
              exact (hQ 0#64 st2 ar' dRes m2 (Or.inl rfl) hwfSt2 hExtSt12 hwf' hExt' hCons').2
                rfl (by framecalc using hFail)
          -- Else branch: allocate t1, t2 and try divexact(b->den, a->den), divexact(a->den,
          -- b->den), general
          ·
            refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
            refine fmpzMpolyAllocTempSpec_opt hwf1 (by framecalc using hOSp)
              fun t1 ar2 dT1 alT1 m2 hwf2 hExt12 hCons12 hm2O => ?_
            rw [hnvANat] at hm2O
            have hExt02 := ArenaState.Extends.trans hExt01 hExt12
            have hCons2 := arena_conserves_q_add1 hExt01 hExt12 hwf2 hCons1 hCons12
            refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
            refine fmpzMpolyAllocTempSpec_opt hwf2 (by framecalc using hm2O)
              fun t2 ar3 dT2 alT2 m3 hwf3 hExt23 hCons23 hm3O => ?_
            rw [hnvANat] at hm3O
            have hExt03 := ArenaState.Extends.trans hExt02 hExt23
            have hCons3 := arena_conserves_q_add1 hExt02 hExt23 hwf3 hCons2 hCons23
            have hQ0Fn : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
                st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes →
                (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes ⋆
                  R) m' →
                Q (0#64, ()) m' :=
              fun st' ar' m' h1 h2 h3 h4 h5 =>
                (hQ 0#64 st' ar' dRes m' (Or.inl rfl) h1 h2 h3 h4 h5).2 rfl
            fbranch ht10 ht1Nz
            · exact q_addsub_opt_fail (m3 := m3) hwf3 hExt03 hCons3 (by framecalc using hm3O)
                (fun ar' hwf' hExt' hCons' =>
                  hQ0Fn st ar' m3 hwfSt (PoolState.Extends.refl st) hwf' hExt' hCons')
            · fbranch ht20 ht2Nz
              · exact q_addsub_opt_fail (m3 := m3) hwf3 hExt03 hCons3 (by framecalc using hm3O)
                  (fun ar' hwf' hExt' hCons' =>
                    hQ0Fn st ar' m3 hwfSt (PoolState.Extends.refl st) hwf' hExt' hCons')
              · have hT1U :=
                  optDom_unwrap ht1Nz (by framecalc using hm3O : (OptDom t1 _ dT1 ⋆ _) m3)
                have hT2U :=
                  optDom_unwrap ht2Nz (by framecalc using hT1U : (OptDom t2 _ dT2 ⋆ _) m3)
                have hT1Sl := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
                  (by framecalc using hT2U : (WithDom (FmpzMpolySlotCapNv t1 A.num.nvars alT1) dT1 ⋆
                        _) m3)
                have hT2Sl := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
                  (by framecalc using hT1Sl : (WithDom
                        (FmpzMpolySlotCapNv t2 A.num.nvars alT2) dT2 ⋆ _) m3)
                refine wp_join0 OutRawPost (fun _ m' hm' =>
                      by wp_unfold; exact hJout m' hm') (fun J1 hJ1 => ?_)
                wp_unfold
                have hSw3 := fmpzMpolyQBinPre_swap_ab (by framecalc using hT2Sl :
                  (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m3)
                obtain ⟨al1, al2, d1, d2, FD1, hPreD1, hFD1m, hPostD1, hFailD1⟩ :=
                  fmpzMpolyQBinPre_pair_den (by framecalc using hSw3 :
                    (WithDom (FmpzMpolySlotCap t1 alT1) dT1 ⋆
                      FmpzMpolyQBinPre st resPtr bPtr aPtr B A dRes ⋆ _) m3)
                have hCtx3 := mpolyCtxPtrs_pack (m := m3) (by framecalc using hPreD1)
                refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨pool, arena, st, ar3, B.den, A.den, alT1, al1, al2, dT1, d1, d2, _,
                  hwfSt, hwf3, by rw [← hcanB.1, ← hcanA.1, hnvEq], by framecalc using hCtx3, ?_⟩
                dsimp only;
                intro rcD1 st4 ar4 alT1_4 dT1_4 m4 _ hwfSt4 hExtSt04 hwfAr4 hExtAr34 hCons34
                have hExtAr04 := ArenaState.Extends.trans hExt03 hExtAr34
                have hCons4 := arena_conserves_q_upd5_3 hExt03 hExtAr34 hwfAr4 hCons3 hCons34
                refine ⟨fun h1 Q1 _ hQ1Nv hQ1Div hm4 => ?_, fun h0 hm4 => ?_⟩
                · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  have hFD1 :=
                    sep_mono (M := m4) (P := FD1 st) (P' :=
                          FD1 st4) (fun _ h => hFD1m st st4 _ hExtSt04 h)
                    (by framecalc using hm4)
                  have hP4Sw := hPostD1 st4 Q1 alT1_4 dT1_4 m4 _ hExtSt04 (by framecalc using hFD1)
                  have hP4 := fmpzMpolyQBinPre_swap_ab (by framecalc using hP4Sw :
                    (FmpzMpolyQBinPre st4 resPtr bPtr aPtr B A dRes ⋆ _) m4)
                  exact q_addsub_try1_wp (m4 := m4) hMulCap hAddsub hSet hcanA hcanB hnvEq hQ1Nv
                    hQ1Div hwfSt4 hExtSt04 hwfAr4 hExtAr04 hCons4 (by framecalc using hP4) hJ1 hQ0Fn
                · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  refine wp_join0 OutRawPost (fun _ m' hm' =>
                        by wp_unfold; exact hJ1 m' hm') (fun J2 hJ2 => ?_)
                  wp_unfold
                  have hFD1 :=
                    sep_mono (M := m4) (P := FD1 st) (P' :=
                          FD1 st4) (fun _ h => hFD1m st st4 _ hExtSt04 h)
                    (by framecalc using hm4)
                  have hF4Sw := hFailD1 st4 alT1_4 dT1_4 m4 _ hExtSt04 (by framecalc using hFD1)
                  have hF4 := fmpzMpolyQBinPre_swap_ab (by framecalc using hF4Sw :
                    (FmpzMpolyQBinPre st4 resPtr bPtr aPtr B A dRes ⋆ _) m4)
                  obtain ⟨al3, al4, d3, d4, FD2, hPreD2, hFD2m, hPostD2, hFailD2⟩ :=
                    fmpzMpolyQBinPre_pair_den (by framecalc using hF4 :
                      (WithDom (FmpzMpolySlotCap t1 alT1_4) dT1_4 ⋆
                        FmpzMpolyQBinPre st4 resPtr aPtr bPtr A B dRes ⋆ _) m4)
                  refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val, lift2]
                  refine ⟨pool, arena, st4, ar4, A.den, B.den, alT1_4, al3, al4, dT1_4, d3, d4, _,
                    hwfSt4, hwfAr4, by rw [← hcanA.1, ← hcanB.1, hnvEq], by framecalc using hPreD2,
                      ?_⟩
                  dsimp only;
                  intro rcD2 st5 ar5 alT1_5 dT1_5 m5 _ hwfSt5 hExtSt45 hwfAr5 hExtAr45 hCons45
                  have hExtSt05 := PoolState.Extends.trans hExtSt04 hExtSt45
                  have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
                  have hCons5 := arena_conserves_q_upd5_3 hExtAr04 hExtAr45 hwfAr5 hCons4 hCons45
                  refine ⟨fun h1 Q1 _ hQ1Nv hQ1Div hm5 => ?_, fun h0 hm5 => ?_⟩
                  · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                    have hFD2 :=
                      sep_mono (M := m5) (P := FD2 st4) (P' :=
                            FD2 st5) (fun _ h => hFD2m st4 st5 _ hExtSt45 h)
                      (by framecalc using hm5)
                    have hP5 := hPostD2 st5 Q1 alT1_5 dT1_5 m5 _ hExtSt45 (by framecalc using hFD2)
                    exact q_addsub_try2_wp (m5 := m5) hMulCap hAddsub hSet hcanA hcanB hnvEq hQ1Nv
                      hQ1Div hwfSt5 hExtSt05 hwfAr5 hExtAr05 hCons5 (by framecalc using hP5) hJ2
                      hQ0Fn
                  · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                    have hFD2 :=
                      sep_mono (M := m5) (P := FD2 st4) (P' :=
                            FD2 st5) (fun _ h => hFD2m st4 st5 _ hExtSt45 h)
                      (by framecalc using hm5)
                    have hF5 := hFailD2 st5 alT1_5 dT1_5 m5 _ hExtSt45 (by framecalc using hFD2)
                    exact q_addsub_gen_wp (m5 := m5) hMulCap hAddsub hcanA hcanB hnvEq hRawOk.2.2
                      hwfSt5 hExtSt05 hwfAr5 hExtAr05 hCons5 (by framecalc using hF5) hJ2 hQ0Fn

/-! ## 2. `fmpz_mpoly_q_add` (`39`) & `fmpz_mpoly_q_sub` (`40`) WP Proofs -/

private theorem fmpz_mpoly_q_add_alias_wp (Γ : Env)
    (hQAddsub : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyQAddAliasSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_q_add, fmpz_mpoly_q_add_body]
  refine wp_call_spec hQAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, ?_⟩
  simpa using hQ

/-- `fmpz_mpoly_q_add(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe). -/
theorem fmpz_mpoly_q_add_wp (Γ : Env)
    (hQAddsub : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyQAddFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_add.body xs m Q X := by
  intro xs m Q X h
  rcases h with hDisj | hAlias
  · rcases xs with ⟨ctx, res, a, b, ⟨⟩⟩
    rcases hDisj with ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
    obtain ⟨hNeRA, hNeRB, hNeAB, hPre⟩ := fmpzMpolyQBinPre_of_disj (by framecalc using hm :
      (WithDom (FmpzMpolyQSlot res) dRes ⋆ FmpzMpolyQAt st a A ⋆ FmpzMpolyQAt st b B ⋆ _) m)
    refine fmpz_mpoly_q_add_alias_wp Γ hQAddsub _ m Q X
      ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, by framecalc using hPre, ?_⟩
    dsimp only; intro rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Out hEq hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyQBinPost FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1 Out hEq
        (by framecalc using hm')
    · unfold FmpzMpolyQBinFail FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
        (by framecalc using hm')
  · exact fmpz_mpoly_q_add_alias_wp Γ hQAddsub xs m Q X hAlias

private theorem fmpz_mpoly_q_sub_alias_wp (Γ : Env)
    (hQAddsub : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyQSubAliasSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_q_sub, fmpz_mpoly_q_sub_body]
  refine wp_call_spec hQAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, ?_⟩
  simpa using hQ

/-- `fmpz_mpoly_q_sub(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe). -/
theorem fmpz_mpoly_q_sub_wp (Γ : Env)
    (hQAddsub : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyQSubFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_sub.body xs m Q X := by
  intro xs m Q X h
  rcases h with hDisj | hAlias
  · rcases xs with ⟨ctx, res, a, b, ⟨⟩⟩
    rcases hDisj with ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
    obtain ⟨hNeRA, hNeRB, hNeAB, hPre⟩ := fmpzMpolyQBinPre_of_disj (by framecalc using hm :
      (WithDom (FmpzMpolyQSlot res) dRes ⋆ FmpzMpolyQAt st a A ⋆ FmpzMpolyQAt st b B ⋆ _) m)
    refine fmpz_mpoly_q_sub_alias_wp Γ hQAddsub _ m Q X
      ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, by framecalc using hPre, ?_⟩
    dsimp only; intro rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Out hEq hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyQBinPost FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1 Out hEq
        (by framecalc using hm')
    · unfold FmpzMpolyQBinFail FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
        (by framecalc using hm')
  · exact fmpz_mpoly_q_sub_alias_wp Γ hQAddsub xs m Q X hAlias

end

end LeanQbe.T.Examples.Flint.Proofs
