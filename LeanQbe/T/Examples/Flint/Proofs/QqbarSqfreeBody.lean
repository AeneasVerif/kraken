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
# Helper Definitions & Lemmas for `qqbar_select_sqfree_factor` (Fn `41`)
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

/-! ## 1. CPS Call Wrappers (Zero-Realloc Arena Discipline + Clean Framing) -/

theorem sq_call_deriv_wp {rs : List Ty} {Γ : Env}
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    {polyPtr poolPtr arenaPtr dstPtr pPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P : FmpzPoly} {allocD allocP : Nat} {dD dP : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m)
    (hfit : P.length - 1 ≤ allocD)
    (hOk : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolyAtCap st' dstPtr (zPolyDeriv P) allocD) dD ⋆
       WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
       WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_derivative"
      (Arg.var polyPtr, Arg.var dstPtr, Arg.var pPtr, ()) k) m := by
  have hne : dstPtr ≠ pPtr := sq_slot_at_ne (m := m) (by framecalc using hm)
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, P, allocD, allocP, dD, dP, R, hwf, hwfAr,
    by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' m' hwf' hExt' (by framecalc using hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (by framecalc using hm')

theorem sq_call_gcd_wp {rs : List Ty} {Γ : Env}
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    {polyPtr poolPtr arenaPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {allocD allocA allocB : Nat} {dD dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
      WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m)
    (hfit : (if A = [] then B.length else if B = [] then A.length else min A.length B.length) ≤
      allocD)
    (hOk : ∀ (st' : PoolState) (G : FmpzPoly) (m' : Mem 64),
      st'.Wf → st.Extends st' → zPolyIsGcd G A B →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolyAtCap st' dstPtr G allocD) dD ⋆
       WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
       WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_gcd"
      (Arg.var polyPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hBin⟩ := q_factor_binCapPre_disj (by framecalc using hm :
    (WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
     WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ _) m)
  refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocD, allocA, allocB, dD, dA, dB, R, hwf, hwfAr,
    by framecalc using hBin,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1G G hG hm' => ?_, fun h0G hm' => ?_⟩⟩
  · subst h1G; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' G m' hwf' hExt' hG (by framecalc using hm')
  · subst h0G; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (by framecalc using hm')

theorem sq_call_prim_wp {rs : List Ty} {Γ : Env}
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    {polyPtr poolPtr arenaPtr pPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m)
    (hOk : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolyAtCap st' pPtr (zPolyPrimitivePart P) allocP) dP ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolySlotCap pPtr allocP) dP ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
      (Arg.var polyPtr, Arg.var pPtr, Arg.var pPtr, ()) k) m := by
  have hPLe : P.length ≤ allocP := (q_sq_poly_info (by framecalc using hm :
    (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)).2.1
  refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, P, allocP, allocP, dP, dP, R, hwf, hwfAr,
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [↓reduceIte] at hm'
    have hnr := hNoRe hPLe; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' m' hwf' hExt' (by framecalc using hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [↓reduceIte] at hm'
    have hnr := hNoRe hPLe; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (by framecalc using hm')

theorem sq_call_divex_disj_wp {rs : List Ty} {Γ : Env}
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    {polyPtr poolPtr arenaPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {allocD allocA allocB : Nat} {dD dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
      WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m)
    (hfit : (if A = [] then 0 else A.length - B.length + 1) ≤ allocD)
    (hOk : ∀ (st' : PoolState) (Qp : FmpzPoly) (m' : Mem 64),
      st'.Wf → st.Extends st' → B ≠ [] → zPolyMul Qp B = A →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolyAtCap st' dstPtr Qp allocD) dD ⋆
       WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
       WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
      (Arg.var polyPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hBin⟩ := q_factor_binCapPre_disj (by framecalc using hm :
    (WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
     WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ _) m)
  refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocD, allocA, allocB, dD, dA, dB, R, hwf, hwfAr,
    by framecalc using hBin,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1D Qp hBne hMul hm' => ?_, fun h0D hm' => ?_⟩⟩
  · subst h1D; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' Qp m' hwf' hExt' hBne hMul (by framecalc using hm')
  · subst h0D; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (by framecalc using hm')

theorem sq_call_divex_inplace_wp {rs : List Ty} {Γ : Env}
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    {polyPtr poolPtr arenaPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {allocA allocB : Nat} {dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf) (hne : aPtr ≠ bPtr)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m)
    (hfit : (if A = [] then 0 else A.length - B.length + 1) ≤ allocA)
    (hOk : ∀ (st' : PoolState) (Qp : FmpzPoly) (m' : Mem 64),
      st'.Wf → st.Extends st' → B ≠ [] → zPolyMul Qp B = A →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolyAtCap st' aPtr Qp allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st' ar ⋆
       WithDom (FmpzPolySlotCap aPtr allocA) dA ⋆
       WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
      (Arg.var polyPtr, Arg.var aPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocA, allocA, allocB, dA, dA, dB, R, hwf, hwfAr,
    by unfold FmpzPolyBinCapPre; simp only [↓reduceIte, hne]; framecalc using hm,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1D Qp hBne hMul hm' => ?_, fun h0D hm' => ?_⟩⟩
  · subst h1D; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [↓reduceIte, hne] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' Qp m' hwf' hExt' hBne hMul (by framecalc using hm')
  · subst h0D; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [↓reduceIte, hne] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (by framecalc using hm')

theorem sq_call_set_wp {rs : List Ty} {Γ : Env}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    {arenaPtr dstPtr srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {allocD allocA : Nat} {dD dA : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆
      WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
      WithDom (FmpzPolyAtCap st srcPtr A allocA) dA ⋆ R) m)
    (hfit : A.length ≤ allocD)
    (hOk : ∀ (m' : Mem 64),
      (FlintArenaAt arenaPtr ar ⋆
       WithDom (FmpzPolyAtCap st dstPtr A allocD) dD ⋆
       WithDom (FmpzPolyAtCap st srcPtr A allocA) dA ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (m' : Mem 64),
      (FlintArenaAt arenaPtr ar ⋆
       WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆
       WithDom (FmpzPolyAtCap st srcPtr A allocA) dA ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
      (Arg.var arenaPtr, Arg.var dstPtr, Arg.var srcPtr, ()) k) m := by
  have hne : dstPtr ≠ srcPtr := sq_slot_at_ne (m := m) (by framecalc using hm)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, allocD, allocA, dD, dA, R, hwf, hwfAr,
    by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm,
    fun rc ar' alloc' d' m' _ _ _ _ hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk m' (by framecalc using hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail m' (by framecalc using hm')

/-- Bundles the live working memory inside the Musser / selection loops so monotonicity and
framing across every `PoolState.Extends` step is a single 1-line lemma! -/
@[expose] def SqLoopMem (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr
    fkPtr facsPtr : BitVec 64) (scrCap pAlloc PLen : Nat) (st : PoolState) (ar : ArenaState)
    (P Rad WL GL : FmpzPoly) (Fs : List FmpzPoly) (vz : AcbVal)
    (dP' dDp dG dRad dW dY dFk dFs dRet : BitVec 64 → Prop) (OutRest R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
  MemDom dDp ⋆ MemDom dRet ⋆
  WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆
  WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆
  WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆
  WithDom (FmpzPolySlotCap yPtr PLen) dY ⋆
  WithDom (FmpzPolySlotCap fkPtr PLen) dFk ⋆
  FacsArrayAt st facsPtr Fs dFs ⋆
  region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (PLen - Fs.length)) ⋆
  WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt st zPtr vz ⋆ R

theorem sqLoopMem_mono_polys {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr
    radPtr wPtr yPtr fkPtr facsPtr : BitVec 64} {scrCap pAlloc PLen : Nat}
    {st st' : PoolState} {ar : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {dP' dDp dG dRad dW dY dFk dFs dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
      MemDom dDp ⋆ MemDom dRet ⋆
      WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆
      WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆
      WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆
      WithDom (FmpzPolySlotCap yPtr PLen) dY ⋆
      WithDom (FmpzPolySlotCap fkPtr PLen) dFk ⋆
      FacsArrayAt st facsPtr Fs dFs ⋆
      region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (PLen - Fs.length)) ⋆
      WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt st' zPtr vz ⋆ R) m) :
    SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
      facsPtr scrCap pAlloc PLen st' ar P Rad WL GL Fs vz dP' dDp dG dRad dW dY dFk dFs dRet
      OutRest R m := by
  have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap st' gPtr GL PLen) dG)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) (by framecalc using hm :
      (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) m)
  have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap st' radPtr Rad PLen) dRad)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) (by framecalc using h1 :
      (WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆ _) m)
  have h3 := sep_mono (P' := WithDom (FmpzPolyAtCap st' wPtr WL PLen) dW)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) (by framecalc using h2 :
      (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) m)
  have h4 := sep_mono (P' := FacsArrayAt st' facsPtr Fs dFs)
    (fun _ h => facsArrayAt_mono hExt h) (by framecalc using h3 :
      (FacsArrayAt st facsPtr Fs dFs ⋆ _) m)
  have h5 := sep_mono (P' := WithDom (FmpzPolyAtCap st' pPtr P pAlloc) dP')
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) (by framecalc using h4 :
      (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) m)
  unfold SqLoopMem; framecalc using h5

@[expose] def SqOutRest (outPtr pPtr : BitVec 64) (allocOut : Nat) (dOut : BitVec 64 → Prop) :
    Mem 64 → Prop :=
  if outPtr = pPtr then emp else WithDom (FmpzPolySlotCap outPtr allocOut) dOut

theorem sq_outRest_extract {st : PoolState} {outPtr pPtr : BitVec 64} {P : FmpzPoly}
    {allocOut allocP : Nat} {dOut dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆ SqOutRest outPtr pPtr allocOut dOut ⋆ R) m := by
  unfold SqOutRest; exact sq_unaryCapPre_extract_p hm

theorem sq_outRest_repack {st : PoolState} {outPtr pPtr : BitVec 64} {P : FmpzPoly}
    {allocOut allocP : Nat} {dOut dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆ SqOutRest outPtr pPtr allocOut dOut ⋆ R) m) :
    (FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆ R) m := by
  unfold SqOutRest at hm; exact sq_unaryCapPre_repack_p hm

theorem sq_commit_fac_idx_prep {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr pPtr
    zPtr gPtr radPtr wPtr yPtr fkPtr facsPtr : BitVec 64} {scrCap allocOut allocP PLen idx : Nat}
    {st : PoolState} {ar arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {dOut dP dDp dG dRad dW dY dFk dFs : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hP58 : PLen < 2 ^ 58) (hFsLe : Fs.length ≤ PLen) (hidx : idx < Fs.length)
    (hcov : ∀ k, (((((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨ dFs k) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (PLen - Fs.length)) k) ∨
      arB.retired k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k)
    (hm : SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr
      fkPtr facsPtr scrCap (if outPtr = pPtr then allocOut else allocP) PLen st arB P Rad WL GL
      Fs vz (if outPtr = pPtr then dOut else dP) dDp dG dRad dW dY dFk dFs ar.retired
      (SqOutRest outPtr pPtr allocOut dOut) R m) :
    ∃ (dK dRest : BitVec 64 → Prop),
      (∀ k, (dK k ∨ dRest k ∨ arB.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st arB scrPtr scrCap ⋆
       FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆
       WithDom (FmpzPolyAtCap st (facsPtr + BitVec.ofNat 64 (24 * idx))
         (Fs[idx]'hidx) (Fs[idx]'hidx).length) dK ⋆
       MemDom dRest ⋆ MemDom ar.retired ⋆ AcbAt st zPtr vz ⋆ R) m := by
  unfold SqLoopMem at hm
  obtain ⟨dPre, dK, dSuf, hdFs, hmSp⟩ := facsArrayAt_split_at_sep hidx
    (by framecalc using hm : (FacsArrayAt st facsPtr Fs dFs ⋆ _) m)
  have hgD := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmSp :
    (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) m)
  have hrD := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hgD :
    (WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆ _) m)
  have hwD := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hrD :
    (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) m)
  have hyD := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hwD :
    (WithDom (FmpzPolySlotCap yPtr PLen) dY ⋆ _) m)
  have hfkD := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hyD :
    (WithDom (FmpzPolySlotCap fkPtr PLen) dFk ⋆ _) m)
  have dm6 := sq_memDom_merge6 (by framecalc using hfkD :
    (MemDom dDp ⋆ MemDom dG ⋆ MemDom dRad ⋆ MemDom dW ⋆ MemDom dY ⋆ MemDom dFk ⋆ _) m)
  have hPreD := sep_mono (P' := MemDom dPre) (fun _ h => facsArrayAt_to_memDom h)
    (by framecalc using dm6 : (FacsArrayAt st facsPtr (Fs.take idx) dPre ⋆ _) m)
  have hSufD := sep_mono (P' := MemDom dSuf) (fun _ h => facsArrayAt_to_memDom h)
    (by framecalc using hPreD : (FacsArrayAt st _ (Fs.drop (idx + 1)) dSuf ⋆ _) m)
  have hTailD := sep_mono
    (P' := MemDom (inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
      (24 * (PLen - Fs.length))))
    (fun _ h => region_to_memDom (by omega) h)
    (by framecalc using hSufD : (region (facsPtr + _) _ ⋆ _) m)
  have dmA := q_factor_memDom_merge (by framecalc using hTailD : (MemDom _ ⋆ MemDom dPre ⋆ _) m)
  have dmB := q_factor_memDom_merge (by framecalc using dmA : (MemDom _ ⋆ MemDom dSuf ⋆ _) m)
  have dmC := q_factor_memDom_merge (by framecalc using dmB : (MemDom _ ⋆ MemDom _ ⋆ _) m)
  have hPre := sq_outRest_repack (by framecalc using dmC :
    (WithDom (FmpzPolyAtCap st pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆ SqOutRest outPtr pPtr allocOut dOut ⋆ _) m)
  exact ⟨dK, _, sq_cov_fac_idx_split hcov hdFs, by framecalc using hPre⟩

theorem sq_commit_rad_prep {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr pPtr
    zPtr gPtr radPtr wPtr yPtr fkPtr facsPtr : BitVec 64} {scrCap allocOut allocP PLen : Nat}
    {st : PoolState} {ar arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {dOut dP dDp dG dRad dW dY dFk dFs : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hP58 : PLen < 2 ^ 58) (hFsLe : Fs.length ≤ PLen)
    (hcov : ∀ k, (((((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨ dFs k) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (PLen - Fs.length)) k) ∨
      arB.retired k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k)
    (hm : SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr
      fkPtr facsPtr scrCap (if outPtr = pPtr then allocOut else allocP) PLen st arB P Rad WL GL
      Fs vz (if outPtr = pPtr then dOut else dP) dDp dG dRad dW dY dFk dFs ar.retired
      (SqOutRest outPtr pPtr allocOut dOut) R m) :
    ∃ (dRest : BitVec 64 → Prop),
      (∀ k, (dRad k ∨ dRest k ∨ arB.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st arB scrPtr scrCap ⋆
       FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆
       WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆
       MemDom dRest ⋆ MemDom ar.retired ⋆ AcbAt st zPtr vz ⋆ R) m := by
  unfold SqLoopMem at hm
  have hgD := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm :
    (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) m)
  have hwD := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hgD :
    (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) m)
  have hyD := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hwD :
    (WithDom (FmpzPolySlotCap yPtr PLen) dY ⋆ _) m)
  have hfkD := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hyD :
    (WithDom (FmpzPolySlotCap fkPtr PLen) dFk ⋆ _) m)
  have hft := sq_merge_facs_tail_memDom (by omega) hFsLe (by framecalc using hfkD :
    (FacsArrayAt st facsPtr Fs dFs ⋆ region (facsPtr + _) _ ⋆ _) m)
  have m1 := q_factor_memDom_merge (by framecalc using hft : (MemDom dDp ⋆ MemDom dG ⋆ _) m)
  have m2 := q_factor_memDom_merge (by framecalc using m1 : (MemDom _ ⋆ MemDom dW ⋆ _) m)
  have m3 := q_factor_memDom_merge (by framecalc using m2 : (MemDom _ ⋆ MemDom dY ⋆ _) m)
  have m4 := q_factor_memDom_merge (by framecalc using m3 : (MemDom _ ⋆ MemDom dFk ⋆ _) m)
  have m5 := q_factor_memDom_merge (by framecalc using m4 : (MemDom _ ⋆ MemDom _ ⋆ _) m)
  have hPre := sq_outRest_repack (by framecalc using m5 :
    (WithDom (FmpzPolyAtCap st pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆ SqOutRest outPtr pPtr allocOut dOut ⋆ _) m)
  have hcov' : ∀ k, (((((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨
      (dFs k ∨ inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
        (24 * (PLen - Fs.length)) k)) ∨ arB.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k := fun k => by
    rw [← hcov k]; constructor
    · rintro ((h6 | (hF | hT)) | hR); exact Or.inl (Or.inl (Or.inl h6))
      exact Or.inl (Or.inl (Or.inr hF)); exact Or.inl (Or.inr hT); exact Or.inr hR
    · rintro (((h6 | hF) | hT) | hR); exact Or.inl (Or.inl h6)
      exact Or.inl (Or.inr (Or.inl hF)); exact Or.inl (Or.inr (Or.inr hT)); exact Or.inr hR
  exact ⟨_, sq_cov_rad_split hcov', by framecalc using hPre⟩

theorem sq_call_eval_fac_wp {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr evPtr facElemPtr wprec : BitVec 64} {scrCap pAlloc PLen kIdx : Nat}
    {st : PoolState} {arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {dP' dDp dG dRad dW dY dFk dFs dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hki : kIdx < Fs.length) (hevEq : evPtr = scrPtr)
    (haddr : facElemPtr = facsPtr + BitVec.ofNat 64 (24 * kIdx))
    (hm : (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
      wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen st arB P Rad WL GL Fs vz dP' dDp dG dRad
      dW dY dFk dFs dRet OutRest R ⋆ AcbSlot scrPtr) m)
    (hOk : ∀ (st' : PoolState) (vEv : AcbVal) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (∀ w : CComplex, vz.contains w → vEv.contains (evalZPolyC (Fs[kIdx]'hki) w)) →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
        wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen st' arB P Rad WL GL Fs vz dP' dDp dG
        dRad dW dY dFk dFs dRet OutRest R ⋆ AcbAt st' scrPtr vEv) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
        wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen st' arB P Rad WL GL Fs vz dP' dDp dG
        dRad dW dY dFk dFs dRet OutRest R ⋆ AcbSlot scrPtr) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_acb"
      (Arg.var arbPtr, Arg.var evPtr, Arg.var facElemPtr, Arg.var zPtr, Arg.var wprec, ()) k) m :=
        by
  unfold SqLoopMem at hm
  obtain ⟨dPre, dK, dSuf, hdFs, hmSp⟩ := facsArrayAt_split_at_sep hki
    (by framecalc using hm : (FacsArrayAt st facsPtr Fs dFs ⋆ _) m)
  have haK := qqbarCtxPtrs_to_arbCtx (m := m) (by framecalc using hmSp :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st arB (scrPtr + 80#64) (scrCap - 80) ⋆ _) m)
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, st, Fs[kIdx]'hki, (Fs[kIdx]'hki).length, dK,
    vz, _, hwf, by rw [hevEq, haddr]; framecalc using haK,
    fun rcE stE vEv mE _ hwfE hExtE => ⟨fun h1E hEvCn hmE => ?_, fun h0E hmE => ?_⟩⟩
  · subst h1E; rw [hevEq, haddr] at hmE
    have hctxE := q_factor_qqbarCtx_of_arbCtx (m := mE) (by framecalc using hmE)
    have hp1 := sep_mono (P' := FacsArrayAt stE facsPtr (Fs.take kIdx) dPre)
      (fun _ h => facsArrayAt_mono hExtE h) (by framecalc using hctxE :
        (FacsArrayAt st facsPtr _ dPre ⋆ _) mE)
    have hp2 := sep_mono (P' := FacsArrayAt stE (facsPtr + BitVec.ofNat 64 (24 * (kIdx + 1)))
      (Fs.drop (kIdx + 1)) dSuf) (fun _ h => facsArrayAt_mono hExtE h)
      (by framecalc using hp1 : (FacsArrayAt st _ _ dSuf ⋆ _) mE)
    have hFj := sep_mono (P' := FacsArrayAt stE facsPtr Fs dFs)
      (fun _ h => facsArrayAt_join_at hki hdFs h) (by framecalc using hp2 :
        ((FacsArrayAt stE facsPtr (Fs.take kIdx) dPre ⋆
          WithDom (FmpzPolyAtCap stE (facsPtr + BitVec.ofNat 64 (24 * kIdx))
            (Fs[kIdx]'hki) (Fs[kIdx]'hki).length) dK ⋆
          FacsArrayAt stE (facsPtr + BitVec.ofNat 64 (24 * (kIdx + 1)))
            (Fs.drop (kIdx + 1)) dSuf) ⋆ _) mE)
    have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap stE gPtr GL PLen) dG)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using hFj :
        (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) mE)
    have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap stE radPtr Rad PLen) dRad)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using h1 :
        (WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆ _) mE)
    have h3 := sep_mono (P' := WithDom (FmpzPolyAtCap stE wPtr WL PLen) dW)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using h2 :
        (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) mE)
    have h4 := sep_mono (P' := WithDom (FmpzPolyAtCap stE pPtr P pAlloc) dP')
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using h3 :
        (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) mE)
    exact hOk stE vEv mE hwfE hExtE hEvCn (by unfold SqLoopMem; framecalc using h4)
  · subst h0E; rw [hevEq, haddr] at hmE
    have hctxE := q_factor_qqbarCtx_of_arbCtx (m := mE) (by framecalc using hmE)
    have hp1 := sep_mono (P' := FacsArrayAt stE facsPtr (Fs.take kIdx) dPre)
      (fun _ h => facsArrayAt_mono hExtE h) (by framecalc using hctxE :
        (FacsArrayAt st facsPtr _ dPre ⋆ _) mE)
    have hp2 := sep_mono (P' := FacsArrayAt stE (facsPtr + BitVec.ofNat 64 (24 * (kIdx + 1)))
      (Fs.drop (kIdx + 1)) dSuf) (fun _ h => facsArrayAt_mono hExtE h)
      (by framecalc using hp1 : (FacsArrayAt st _ _ dSuf ⋆ _) mE)
    have hFj := sep_mono (P' := FacsArrayAt stE facsPtr Fs dFs)
      (fun _ h => facsArrayAt_join_at hki hdFs h) (by framecalc using hp2 :
        ((FacsArrayAt stE facsPtr (Fs.take kIdx) dPre ⋆
          WithDom (FmpzPolyAtCap stE (facsPtr + BitVec.ofNat 64 (24 * kIdx))
            (Fs[kIdx]'hki) (Fs[kIdx]'hki).length) dK ⋆
          FacsArrayAt stE (facsPtr + BitVec.ofNat 64 (24 * (kIdx + 1)))
            (Fs.drop (kIdx + 1)) dSuf) ⋆ _) mE)
    have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap stE gPtr GL PLen) dG)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using hFj :
        (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) mE)
    have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap stE radPtr Rad PLen) dRad)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using h1 :
        (WithDom (FmpzPolyAtCap st radPtr Rad PLen) dRad ⋆ _) mE)
    have h3 := sep_mono (P' := WithDom (FmpzPolyAtCap stE wPtr WL PLen) dW)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using h2 :
        (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) mE)
    have h4 := sep_mono (P' := WithDom (FmpzPolyAtCap stE pPtr P pAlloc) dP')
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtE h) (by framecalc using h3 :
        (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) mE)
    exact hFail stE mE hwfE hExtE (by unfold SqLoopMem; framecalc using h4)

theorem sq_call_refine_rad_wp {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosurePresZSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr prec : BitVec 64} {scrCap pAlloc PLen : Nat}
    {st : PoolState} {arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {z0 : CComplex} {dP' dDp dG dRad dW dY dFk dFs dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hRadNe : Rad ≠ []) (hRad3 : 3 ≤ Rad.length)
    (hRadRt : evalZPolyC Rad z0 = (0, 0)) (hCn : vz.contains z0)
    (hUn : ∀ w : CComplex, vz.contains w → evalZPolyC Rad w = (0, 0) → w = z0)
    (hm : (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
      wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen st arB P Rad WL GL Fs vz dP' dDp dG dRad
      dW dY dFk dFs dRet OutRest R ⋆ AcbSlot scrPtr) m)
    (hOk : ∀ (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
      st'.Wf → st.Extends st' → vz'.contains z0 →
      (∀ w : CComplex, vz'.contains w → evalZPolyC Rad w = (0, 0) → w = z0) →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
        wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen st' arB P Rad WL GL Fs vz' dP' dDp dG
        dRad dW dY dFk dFs dRet OutRest R ⋆ AcbSlot scrPtr) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
        wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen st' arB P Rad WL GL Fs vz dP' dDp dG
        dRad dW dY dFk dFs dRet OutRest R ⋆ AcbSlot scrPtr) m' →
      wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zPtr, Arg.var radPtr, Arg.var prec, ()) k) m := by
  unfold SqLoopMem at hm
  have haK := qqbarCtxPtrs_to_arbCtx (m := m) (by framecalc using hm :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st arB (scrPtr + 80#64) (scrCap - 80) ⋆ _) m)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, st, Rad, PLen, dRad, vz, z0, _, hwf,
    hRadNe, hRadRt, hCn, hUn, by framecalc using haK,
    fun rcR stR vzR mR _ hwfR hExtR => ⟨fun h1R hCnR hUnR hmR => ?_, fun h0R hmR => ?_⟩⟩
  · subst h1R
    have hctxR := q_factor_qqbarCtx_of_arbCtx (m := mR) (by framecalc using hmR)
    have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap stR gPtr GL PLen) dG)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtR h) (by framecalc using hctxR :
        (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) mR)
    have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap stR wPtr WL PLen) dW)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtR h) (by framecalc using h1 :
        (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) mR)
    have h3 := sep_mono (P' := FacsArrayAt stR facsPtr Fs dFs)
      (fun _ h => facsArrayAt_mono hExtR h) (by framecalc using h2 :
        (FacsArrayAt st facsPtr Fs dFs ⋆ _) mR)
    have h4 := sep_mono (P' := WithDom (FmpzPolyAtCap stR pPtr P pAlloc) dP')
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtR h) (by framecalc using h3 :
        (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) mR)
    exact hOk stR vzR mR hwfR hExtR hCnR hUnR (by unfold SqLoopMem; framecalc using h4)
  · subst h0R; simp only [hRad3, ↓reduceIte] at hmR
    have hctxR := q_factor_qqbarCtx_of_arbCtx (m := mR) (by framecalc using hmR)
    have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap stR gPtr GL PLen) dG)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtR h) (by framecalc using hctxR :
        (WithDom (FmpzPolyAtCap st gPtr GL PLen) dG ⋆ _) mR)
    have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap stR wPtr WL PLen) dW)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtR h) (by framecalc using h1 :
        (WithDom (FmpzPolyAtCap st wPtr WL PLen) dW ⋆ _) mR)
    have h3 := sep_mono (P' := FacsArrayAt stR facsPtr Fs dFs)
      (fun _ h => facsArrayAt_mono hExtR h) (by framecalc using h2 :
        (FacsArrayAt st facsPtr Fs dFs ⋆ _) mR)
    have h4 := sep_mono (P' := WithDom (FmpzPolyAtCap stR pPtr P pAlloc) dP')
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtR h) (by framecalc using h3 :
        (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) mR)
    exact hFail stR mR hwfR hExtR (by unfold SqLoopMem; framecalc using h4)

/-! ## 2. Fn 41: `qqbar_select_sqfree_factor` -/

theorem sq_init_rad_wp {rs : List Ty} {Γ : Env}
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr : BitVec 64} {scrCap pAlloc : Nat} {st : PoolState} {ar7 : ArenaState}
    {P G0 : FmpzPoly} {vz : AcbVal}
    {dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFacs0 dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {eFail eOk : Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr7 : ar7.Wf) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ []) (hPlenLt : P.length < 2 ^ 58)
    (hG0 : zPolyIsGcd G0 P (zPolyDeriv P)) (hG1 : 1 < (zPolyPrimitivePart G0).length)
    (hdFacsEq : dFacs0 = inRange facsPtr (24 * P.length))
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar7 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ MemDom dDp0 ⋆ MemDom dRet ⋆
      WithDom (FmpzPolyAtCap st gPtr (zPolyPrimitivePart G0) P.length) dG0 ⋆
      WithDom (FmpzPolySlotCap radPtr P.length) dRad0 ⋆
      WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆
      WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆
      WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
      region facsPtr (24 * P.length) ⋆
      WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt st zPtr vz ⋆ R) m)
    (hOk : ∀ (st' : PoolState) (Rad : FmpzPoly) (m' : Mem 64), st'.Wf → st.Extends st' →
      let G := zPolyPrimitivePart G0
      G ≠ [] → zPolyIsNormal G → G.length ≤ P.length →
      Rad ≠ [] → zPolyIsNormal Rad → Rad.length ≤ P.length →
      (∀ z : CComplex, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC P z = (0, 0)) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar7 scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom dRet ⋆
       WithDom (FmpzPolyAtCap st' gPtr G P.length) dG0 ⋆
       WithDom (FmpzPolyAtCap st' radPtr Rad P.length) dRad0 ⋆
       WithDom (FmpzPolyAtCap st' wPtr Rad P.length) dW0 ⋆
       WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆
       WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
       region facsPtr (24 * P.length) ⋆
       WithDom (FmpzPolyAtCap st' pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt st' zPtr vz ⋆ R) m' →
      wp Γ Q X eOk m')
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar7 scrPtr scrCap ⋆
       MemDom (fun k => (((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFacs0 k) ⋆
       MemDom dRet ⋆ WithDom (FmpzPolyAtCap st' pPtr P pAlloc) dP' ⋆ OutRest ⋆
       AcbSlot zPtr ⋆ R) m' → wp Γ Q X eFail m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
        (Arg.var polyPtr, Arg.var radPtr, Arg.var pPtr, Arg.var gPtr, ()) fun r1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var r1.fst, Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst) eFail
         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
            (Arg.var polyPtr, Arg.var radPtr, Arg.var radPtr, ()) fun r2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var r2.fst, Arg.imm 0, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst) eFail
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
               (Arg.var arenaPtr, Arg.var wPtr, Arg.var radPtr, ()) fun r3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var r3.fst, Arg.imm 0, ()) } fun c3 =>
             Expr.jnz (Arg.var c3.fst) eFail eOk))) m := by
  let G := zPolyPrimitivePart G0
  have hP1 : 1 ≤ P.length := List.length_pos_iff.mpr hPne
  refine sq_call_divex_disj_wp hDivex hwf hwfAr7 (by framecalc using hm) (by split <;> omega)
    (fun st4 Rad0 m11 hwf4 hExt4 _ hMulRad hm11 => ?_)
    (fun st4 m11 hwf4 hExt4 hm11 => ?_)
  · dsimp only; fbranch hr0Z hr0Nz; · exact absurd hr0Z (by decide)
    have hR0n := (q_sq_poly_info (by framecalc using hm11 :
      (WithDom (FmpzPolyAtCap st4 radPtr Rad0 P.length) dRad0 ⋆ _) m11)).1
    refine sq_call_prim_wp hPrimPart hwf4 hwfAr7 (by framecalc using hm11)
      (fun st5 m12 hwf5 hExt5 hm12 => ?_) (fun st5 m12 hwf5 hExt5 hm12 => ?_)
    · dsimp only; fbranch hrp0Z hrp0Nz; · exact absurd hrp0Z (by decide)
      have hExt45 := PoolState.Extends.trans hExt4 hExt5
      let Rad := zPolyPrimitivePart Rad0
      obtain ⟨hGne, hGnorm, hGlenLe, hRadNe, hRadNorm, hRadLenLe, hRadRootIff⟩ :=
        sq_rad_root_iff hPnorm hPne hG0 hR0n hMulRad
      refine sq_call_set_wp hSet hwf5 hwfAr7
        (by unfold FlintPolyCtxPtrs at hm12; framecalc using hm12) hRadLenLe
        (fun m13 hm13 => ?_) (fun m13 hm13 => ?_)
      · dsimp only; fbranch hs0Z hs0Nz; · exact absurd hs0Z (by decide)
        have hp := sep_mono (P' := WithDom (FmpzPolyAtCap st5 pPtr P pAlloc) dP')
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt5 h)
          (by framecalc using hm13 : (WithDom (FmpzPolyAtCap st4 pPtr P pAlloc) dP' ⋆ _) m13)
        have hg := sep_mono (P' := WithDom (FmpzPolyAtCap st5 gPtr G P.length) dG0)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt5 h)
          (by framecalc using hp : (WithDom (FmpzPolyAtCap st4 gPtr G P.length) dG0 ⋆ _) m13)
        have hz := sep_mono (P' := AcbAt st5 zPtr vz) (fun _ h => q_acbAt_mono hExt45 h)
          (by framecalc using hg : (AcbAt st zPtr vz ⋆ _) m13)
        have hctx := qqbarCtxPtrs_pack (m := m13) hcap58 hscrPos hscrFit (by framecalc using hz)
        exact hOk st5 Rad m13 hwf5 hExt45 hGne hGnorm hGlenLe hRadNe hRadNorm hRadLenLe
          hRadRootIff (by framecalc using hctx)
      · dsimp only; fbranch hs0Z hs0Nz
        · have d2 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm13 :
              (WithDom (FmpzPolyAtCap st4 gPtr G P.length) dG0 ⋆ _) m13)
          have d3 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
              (WithDom (FmpzPolyAtCap st5 radPtr Rad P.length) dRad0 ⋆ _) m13)
          have d4 :=
            q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d3 :
              (WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆ _) m13)
          have d5 :=
            q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d4 :
              (WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆ _) m13)
          have d6 :=
            q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
              (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) m13)
          have d7 := sep_mono (P' := MemDom dFacs0) (fun _ h => by
            rw [hdFacsEq];
            exact region_to_memDom (by omega) h) (by framecalc using d6 :
              (region facsPtr (24 * P.length) ⋆ _) m13)
          have hp :=
            sep_mono (P' := WithDom (FmpzPolyAtCap st5 pPtr P pAlloc) dP') (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExt5 h) (by framecalc using d7 :
                (WithDom (FmpzPolyAtCap st4 pPtr P pAlloc) dP' ⋆ _) m13)
          have dm6 :=
            sq_memDom_merge6 (by framecalc using hp :
              (MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆
                _) m13)
          have dm7 :=
            q_factor_memDom_merge (by framecalc using dm6 : (MemDom _ ⋆ MemDom dFacs0 ⋆ _) m13)
          have hz := q_acbAt_to_slot_sep (by framecalc using dm7 : (AcbAt st zPtr vz ⋆ _) m13)
          have hctx := qqbarCtxPtrs_pack (m := m13) hcap58 hscrPos hscrFit (by framecalc using hz)
          exact hFail st5 m13 hwf5 hExt45 (by framecalc using hctx)
        · exact absurd rfl hs0Nz
    · dsimp only; fbranch hrp0Z hrp0Nz
      · have d2 :=
          q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm12 :
            (WithDom (FmpzPolyAtCap st4 gPtr G P.length) dG0 ⋆ _) m12)
        have d3 :=
          q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d2 :
            (WithDom (FmpzPolySlotCap radPtr P.length) dRad0 ⋆ _) m12)
        have d4 :=
          q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d3 :
            (WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆ _) m12)
        have d5 :=
          q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d4 :
            (WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆ _) m12)
        have d6 :=
          q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
            (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) m12)
        have d7 := sep_mono (P' := MemDom dFacs0) (fun _ h => by
          rw [hdFacsEq];
          exact region_to_memDom (by omega) h) (by framecalc using d6 :
            (region facsPtr (24 * P.length) ⋆ _) m12)
        have hp :=
          sep_mono (P' := WithDom (FmpzPolyAtCap st5 pPtr P pAlloc) dP') (fun _ h =>
            q_fmpzPolyAtCap_withDom_mono hExt5 h) (by framecalc using d7 :
              (WithDom (FmpzPolyAtCap st4 pPtr P pAlloc) dP' ⋆ _) m12)
        have dm6 :=
          sq_memDom_merge6 (by framecalc using hp :
            (MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆
              _) m12)
        have dm7 :=
          q_factor_memDom_merge (by framecalc using dm6 : (MemDom _ ⋆ MemDom dFacs0 ⋆ _) m12)
        have hz := q_acbAt_to_slot_sep (by framecalc using dm7 : (AcbAt st zPtr vz ⋆ _) m12)
        have hctx :=
          q_factor_qqbarCtx_of_polyCtx (m := m12) hcap58 hscrPos hscrFit (by framecalc using hz)
        exact hFail st5 m12 hwf5 (PoolState.Extends.trans hExt4 hExt5) (by framecalc using hctx)
      · exact absurd rfl hrp0Nz
  · dsimp only; fbranch hr0Z hr0Nz
    · have d2 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hm11 :
          (WithDom (FmpzPolyAtCap st4 gPtr G P.length) dG0 ⋆ _) m11)
      have d3 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d2 :
          (WithDom (FmpzPolySlotCap radPtr P.length) dRad0 ⋆ _) m11)
      have d4 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d3 :
          (WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆ _) m11)
      have d5 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d4 :
          (WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆ _) m11)
      have d6 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
          (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) m11)
      have d7 := sep_mono (P' := MemDom dFacs0) (fun _ h => by
        rw [hdFacsEq];
        exact region_to_memDom (by omega) h) (by framecalc using d6 :
          (region facsPtr (24 * P.length) ⋆ _) m11)
      have dm6 :=
        sq_memDom_merge6 (by framecalc using d7 :
          (MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆ _) m11)
      have dm7 :=
        q_factor_memDom_merge (by framecalc using dm6 : (MemDom _ ⋆ MemDom dFacs0 ⋆ _) m11)
      have hz := q_acbAt_to_slot_sep (by framecalc using dm7 : (AcbAt st zPtr vz ⋆ _) m11)
      have hctx :=
        q_factor_qqbarCtx_of_polyCtx (m := m11) hcap58 hscrPos hscrFit (by framecalc using hz)
      exact hFail st4 m11 hwf4 hExt4 (by framecalc using hctx)
    · exact absurd rfl hr0Nz

theorem sq_musser_div_wp {rs : List Ty} {Γ : Env}
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr : BitVec 64} {scrCap pAlloc : Nat} {stL : PoolState} {arL : ArenaState}
    {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly} {vz : AcbVal}
    {dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {mL : Mem 64} {Q : Post rs} {X : XPost}
    {eFail eOk : Expr Val Cont rs}
    (hwfL : stL.Wf) (hwfArL : arL.Wf) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hWne : WL ≠ []) (hWnorm : zPolyIsNormal WL) (hWle : WL.length ≤ P.length)
    (hGlenL : GL.length ≤ P.length)
    (hm : SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr
      fkPtr facsPtr scrCap pAlloc P.length stL arL P Rad WL GL Fs vz dP' dDp0 dG0 dRad0 dW0 dY0
      dFk0 dFs dRet OutRest R mL)
    (hOk : ∀ (stFP : PoolState) (Y Fk : FmpzPoly) (mFP : Mem 64), stFP.Wf → stL.Extends stFP →
      Y ≠ [] → zPolyIsNormal Y → Y.length ≤ WL.length →
      Fk ≠ [] → zPolyIsNormal Fk → Fk.length ≤ WL.length →
      Fk.length + Y.length - 1 = WL.length →
      (∀ w : CComplex, evalZPolyC WL w = (0, 0) ↔
        evalZPolyC Fk w = (0, 0) ∨ evalZPolyC Y w = (0, 0)) →
      gPtr ≠ yPtr →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arL scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom dRet ⋆
       WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
       WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
       WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
       WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
       WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆
       FacsArrayAt stFP facsPtr Fs dFs ⋆
       region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
       WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R) mFP →
      wp Γ Q X eOk mFP)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → stL.Extends stF →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arL scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆
       FacsArrayAt stF facsPtr Fs dFs ⋆
       region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
       MemDom dRet ⋆ WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP' ⋆ OutRest ⋆
       AcbSlot zPtr ⋆ R) mF → wp Γ Q X eFail mF) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_gcd"
        (Arg.var polyPtr, Arg.var yPtr, Arg.var wPtr, Arg.var gPtr, ()) fun r1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var r1.fst, Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst) eFail
         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
            (Arg.var polyPtr, Arg.var yPtr, Arg.var yPtr, ()) fun r2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var r2.fst, Arg.imm 0, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst) eFail
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
               (Arg.var polyPtr, Arg.var fkPtr, Arg.var wPtr, Arg.var yPtr, ()) fun r3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var r3.fst, Arg.imm 0, ()) } fun c3 =>
             Expr.jnz (Arg.var c3.fst) eFail
               (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
                  (Arg.var polyPtr, Arg.var fkPtr, Arg.var fkPtr, ()) fun r4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var r4.fst, Arg.imm 0, ()) } fun c4 =>
                Expr.jnz (Arg.var c4.fst) eFail eOk)))) mL := by
  unfold SqLoopMem at hm
  obtain ⟨_, _, _, huL⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL arL scrPtr scrCap ⋆ _) mL)
  refine sq_call_gcd_wp hGcd hwfL hwfArL (by unfold FlintPolyCtxPtrs; framecalc using huL)
    (by split <;> (try split) <;> omega) (fun stY Y0 mY hwfY hExtY hY0 hmY => ?_)
    (fun stY mY hwfY hExtY hmY => ?_)
  · dsimp only; fbranch hy0Z hy0Nz; · exact absurd hy0Z (by decide)
    refine sq_call_prim_wp hPrimPart hwfY hwfArL (by framecalc using hmY)
      (fun stYP mYP hwfYP hExtYP hmYP => ?_) (fun stYP mYP hwfYP hExtYP hmYP => ?_)
    · dsimp only; fbranch hyp0Z hyp0Nz; · exact absurd hyp0Z (by decide)
      let Y := zPolyPrimitivePart Y0
      have hY1Pos : 1 ≤ Y.length := by
        obtain ⟨Qw, hQw⟩ := hY0.2.2.1; rw [← hWnorm] at hQw
        have hY0ne : Y0 ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hQw; exact hWne hQw
        exact List.length_pos_iff.mpr (sq_prim_len hY0.1 hY0ne).1
      have hmYPw := sep_mono (P' := WithDom (FmpzPolyAtCap stYP wPtr WL P.length) dW0)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtYP h)
        (by framecalc using hmYP : (WithDom (FmpzPolyAtCap stY wPtr WL P.length) dW0 ⋆ _) mYP)
      have hW1 : 1 ≤ WL.length := List.length_pos_iff.mpr hWne
      refine sq_call_divex_disj_wp hDivex hwfYP hwfArL (by framecalc using hmYPw)
        (by dsimp only [Y] at hY1Pos; split <;> omega)
        (fun stF Fk0 mF hwfF hExtF _ hMulFk hmF => ?_)
        (fun stF mF hwfF hExtF hmF => ?_)
      · dsimp only; fbranch hfk0Z hfk0Nz; · exact absurd hfk0Z (by decide)
        have hFk0n := (q_sq_poly_info (by framecalc using hmF :
          (WithDom (FmpzPolyAtCap stF fkPtr Fk0 P.length) dFk0 ⋆ _) mF)).1
        refine sq_call_prim_wp hPrimPart hwfF hwfArL (by framecalc using hmF)
          (fun stFP mFP hwfFP hExtFP hmFP => ?_) (fun stFP mFP hwfFP hExtFP hmFP => ?_)
        · dsimp only; fbranch hfkp0Z hfkp0Nz; · exact absurd hfkp0Z (by decide)
          have hExtY_FP := PoolState.Extends.trans hExtYP (PoolState.Extends.trans hExtF hExtFP)
          have hExtL_FP := PoolState.Extends.trans hExtY hExtY_FP
          let Fk := zPolyPrimitivePart Fk0
          obtain ⟨hYne, hYnorm, hYlenW, hFkNe, hFkNorm, hFkLenW, hSumLen, hStepRoots⟩ :=
            sq_musser_step_math hWnorm hWne hY0 hFk0n hMulFk
          have hm1 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0) (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtY_FP h) (by framecalc using hmFP :
                (WithDom (FmpzPolyAtCap stY gPtr GL P.length) dG0 ⋆ _) mFP)
          have hm2 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0) (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtFP h) (by framecalc using hm1 :
                (WithDom (FmpzPolyAtCap stF wPtr WL P.length) dW0 ⋆ _) mFP)
          have hm3 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0) (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtFP h) (by framecalc using hm2 :
                (WithDom (FmpzPolyAtCap stF yPtr Y P.length) dY0 ⋆ _) mFP)
          have hm4 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0) (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtL_FP h) (by framecalc using hm3 :
                (WithDom (FmpzPolyAtCap stL radPtr Rad P.length) dRad0 ⋆ _) mFP)
          have hm5 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP') (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtL_FP h) (by framecalc using hm4 :
                (WithDom (FmpzPolyAtCap stL pPtr P pAlloc) dP' ⋆ _) mFP)
          have hm6 :=
            sep_mono (P' := FacsArrayAt stFP facsPtr Fs dFs) (fun _ h =>
              facsArrayAt_mono hExtL_FP h) (by framecalc using hm5 :
                (FacsArrayAt stL facsPtr Fs dFs ⋆ _) mFP)
          have hm7 :=
            sep_mono (P' := AcbAt stFP zPtr vz) (fun _ h =>
              q_acbAt_mono hExtL_FP h) (by framecalc using hm6 : (AcbAt stL zPtr vz ⋆ _) mFP)
          have hctx :=
            q_factor_qqbarCtx_of_polyCtx (m := mFP) hcap58 hscrPos hscrFit (by framecalc using hm7)
          have hneGY : gPtr ≠ yPtr := fun hEq => by
            subst hEq
            have h1 :=
              withDom_elim (by framecalc using hctx :
                (WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆ _) mFP)
            have h2 :=
              withDom_elim (by framecalc using h1 :
                (WithDom (FmpzPolyAtCap stFP gPtr Y P.length) dY0 ⋆ _) mFP)
            obtain ⟨c1, _, _, _, _, _, _, _, h3⟩ :=
              fmpzPolyAtCap_unpack (by framecalc using h2 :
                (FmpzPolyAtCap stFP gPtr GL P.length ⋆ _) mFP)
            obtain ⟨c2, _, _, _, _, _, _, _, h4⟩ :=
              fmpzPolyAtCap_unpack (by framecalc using h3 :
                (FmpzPolyAtCap stFP gPtr Y P.length ⋆ _) mFP)
            exact cell64_sep_ne (by framecalc using h4 :
              (cell64 gPtr c1 ⋆ cell64 gPtr c2 ⋆ _) mFP) rfl
          exact hOk stFP Y Fk mFP hwfFP hExtL_FP hYne hYnorm hYlenW hFkNe hFkNorm hFkLenW
            hSumLen hStepRoots hneGY (by framecalc using hctx)
        · dsimp only; fbranch hfkp0Z hfkp0Nz
          · have hExtL_FP :=
              PoolState.Extends.trans hExtY
                (PoolState.Extends.trans hExtYP (PoolState.Extends.trans hExtF hExtFP))
            have d2 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmFP :
                (WithDom (FmpzPolyAtCap stY gPtr GL P.length) dG0 ⋆ _) mFP)
            have d3 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
                (WithDom (FmpzPolyAtCap stL radPtr Rad P.length) dRad0 ⋆ _) mFP)
            have d4 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
                (WithDom (FmpzPolyAtCap stF wPtr WL P.length) dW0 ⋆ _) mFP)
            have d5 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d4 :
                (WithDom (FmpzPolyAtCap stF yPtr Y P.length) dY0 ⋆ _) mFP)
            have d6 :=
              q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
                (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mFP)
            have hp :=
              sep_mono (P' := WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP') (fun _ h =>
                q_fmpzPolyAtCap_withDom_mono hExtL_FP h) (by framecalc using d6 :
                  (WithDom (FmpzPolyAtCap stL pPtr P pAlloc) dP' ⋆ _) mFP)
            have hf :=
              sep_mono (P' := FacsArrayAt stFP facsPtr Fs dFs) (fun _ h =>
                facsArrayAt_mono hExtL_FP h) (by framecalc using hp :
                  (FacsArrayAt stL facsPtr Fs dFs ⋆ _) mFP)
            have hz := q_acbAt_to_slot_sep (by framecalc using hf : (AcbAt stL zPtr vz ⋆ _) mFP)
            have hctx :=
              q_factor_qqbarCtx_of_polyCtx (m := mFP) hcap58 hscrPos hscrFit (by framecalc using hz)
            exact hFail stFP mFP hwfFP hExtL_FP (by framecalc using hctx)
          · exact absurd rfl hfkp0Nz
      · dsimp only; fbranch hfk0Z hfk0Nz
        · have hExtL_F := PoolState.Extends.trans hExtY (PoolState.Extends.trans hExtYP hExtF)
          have d2 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmF :
              (WithDom (FmpzPolyAtCap stY gPtr GL P.length) dG0 ⋆ _) mF)
          have d3 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
              (WithDom (FmpzPolyAtCap stL radPtr Rad P.length) dRad0 ⋆ _) mF)
          have d4 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
              (WithDom (FmpzPolyAtCap stF wPtr WL P.length) dW0 ⋆ _) mF)
          have d5 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d4 :
              (WithDom (FmpzPolyAtCap stF yPtr Y P.length) dY0 ⋆ _) mF)
          have d6 :=
            q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
              (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mF)
          have hp :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP') (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtL_F h) (by framecalc using d6 :
                (WithDom (FmpzPolyAtCap stL pPtr P pAlloc) dP' ⋆ _) mF)
          have hf :=
            sep_mono (P' := FacsArrayAt stF facsPtr Fs dFs) (fun _ h =>
              facsArrayAt_mono hExtL_F h) (by framecalc using hp :
                (FacsArrayAt stL facsPtr Fs dFs ⋆ _) mF)
          have hz := q_acbAt_to_slot_sep (by framecalc using hf : (AcbAt stL zPtr vz ⋆ _) mF)
          have hctx :=
            q_factor_qqbarCtx_of_polyCtx (m := mF) hcap58 hscrPos hscrFit (by framecalc using hz)
          exact hFail stF mF hwfF hExtL_F (by framecalc using hctx)
        · exact absurd rfl hfk0Nz
    · dsimp only; fbranch hyp0Z hyp0Nz
      · have hExtL_YP := PoolState.Extends.trans hExtY hExtYP
        have d2 :=
          q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmYP :
            (WithDom (FmpzPolyAtCap stY gPtr GL P.length) dG0 ⋆ _) mYP)
        have d3 :=
          q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
            (WithDom (FmpzPolyAtCap stL radPtr Rad P.length) dRad0 ⋆ _) mYP)
        have d4 :=
          q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
            (WithDom (FmpzPolyAtCap stY wPtr WL P.length) dW0 ⋆ _) mYP)
        have d5 :=
          q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d4 :
            (WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆ _) mYP)
        have d6 :=
          q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
            (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mYP)
        have hp :=
          sep_mono (P' := WithDom (FmpzPolyAtCap stYP pPtr P pAlloc) dP') (fun _ h =>
            q_fmpzPolyAtCap_withDom_mono hExtL_YP h) (by framecalc using d6 :
              (WithDom (FmpzPolyAtCap stL pPtr P pAlloc) dP' ⋆ _) mYP)
        have hf :=
          sep_mono (P' := FacsArrayAt stYP facsPtr Fs dFs) (fun _ h =>
            facsArrayAt_mono hExtL_YP h) (by framecalc using hp :
              (FacsArrayAt stL facsPtr Fs dFs ⋆ _) mYP)
        have hz := q_acbAt_to_slot_sep (by framecalc using hf : (AcbAt stL zPtr vz ⋆ _) mYP)
        have hctx :=
          q_factor_qqbarCtx_of_polyCtx (m := mYP) hcap58 hscrPos hscrFit (by framecalc using hz)
        exact hFail stYP mYP hwfYP hExtL_YP (by framecalc using hctx)
      · exact absurd rfl hyp0Nz
  · dsimp only; fbranch hy0Z hy0Nz
    · have d2 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmY :
          (WithDom (FmpzPolyAtCap stY gPtr GL P.length) dG0 ⋆ _) mY)
      have d3 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
          (WithDom (FmpzPolyAtCap stL radPtr Rad P.length) dRad0 ⋆ _) mY)
      have d4 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
          (WithDom (FmpzPolyAtCap stY wPtr WL P.length) dW0 ⋆ _) mY)
      have d5 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d4 :
          (WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆ _) mY)
      have d6 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
          (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mY)
      have hp :=
        sep_mono (P' := WithDom (FmpzPolyAtCap stY pPtr P pAlloc) dP') (fun _ h =>
          q_fmpzPolyAtCap_withDom_mono hExtY h) (by framecalc using d6 :
            (WithDom (FmpzPolyAtCap stL pPtr P pAlloc) dP' ⋆ _) mY)
      have hf :=
        sep_mono (P' := FacsArrayAt stY facsPtr Fs dFs) (fun _ h =>
          facsArrayAt_mono hExtY h) (by framecalc using hp :
            (FacsArrayAt stL facsPtr Fs dFs ⋆ _) mY)
      have hz := q_acbAt_to_slot_sep (by framecalc using hf : (AcbAt stL zPtr vz ⋆ _) mY)
      have hctx :=
        q_factor_qqbarCtx_of_polyCtx (m := mY) hcap58 hscrPos hscrFit (by framecalc using hz)
      exact hFail stY mY hwfY hExtY (by framecalc using hctx)
    · exact absurd rfl hy0Nz

theorem sq_musser_post_wp {rs : List Ty} {Γ : Env}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr : BitVec 64} {scrCap pAlloc : Nat} {stFP : PoolState} {arA : ArenaState}
    {P Rad WL GL Y : FmpzPoly} {Fs1 : List FmpzPoly} {vz : AcbVal}
    {dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs1 dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {mA : Mem 64} {Q : Post rs} {X : XPost}
    {eFail eBack : Expr Val Cont rs}
    (hwfFP : stFP.Wf) (hwfArA : arA.Wf) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hneGY : gPtr ≠ yPtr)
    (hW1 : 1 < WL.length) (hGneL : GL ≠ []) (hGnormL : zPolyIsNormal GL)
    (hGlenL : GL.length ≤ P.length) (hYne : Y ≠ []) (hYnorm : zPolyIsNormal Y)
    (hYleW : Y.length ≤ WL.length) (hYleP : Y.length ≤ P.length) (hPlenLt : P.length < 2 ^ 58)
    (hmA : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arA scrPtr scrCap ⋆
      MemDom dDp0 ⋆ MemDom dRet ⋆
      WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
      WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
      WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
      WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
      WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
      FacsArrayAt stFP facsPtr Fs1 dFs1 ⋆
      region (facsPtr + BitVec.ofNat 64 (24 * Fs1.length)) (24 * (P.length - Fs1.length)) ⋆
      WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R) mA)
    (hBackOk : ∀ (stN : PoolState) (GN : FmpzPoly) (mN : Mem 64), stN.Wf → stFP.Extends stN →
      GN ≠ [] → zPolyIsNormal GN → GN.length ≤ P.length →
      GN.length + Y.length < GL.length + WL.length →
      SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
        facsPtr scrCap pAlloc P.length stN arA P Rad Y GN Fs1 vz dP' dDp0 dG0 dRad0 dW0 dY0 dFk0
        dFs1 dRet OutRest R mN → wp Γ Q X eBack mN)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → stFP.Extends stF →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arA scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆
       FacsArrayAt stF facsPtr Fs1 dFs1 ⋆
       region (facsPtr + BitVec.ofNat 64 (24 * Fs1.length)) (24 * (P.length - Fs1.length)) ⋆
       MemDom dRet ⋆ WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP' ⋆ OutRest ⋆
       AcbSlot zPtr ⋆ R) mF → wp Γ Q X eFail mF) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
        (Arg.var arenaPtr, Arg.var wPtr, Arg.var yPtr, ()) fun r1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var r1.fst, Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst) eFail
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var wPtr, Arg.imm 8, ()) } fun pa =>
          Expr.load i64 (Arg.var pa.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var ld, Arg.imm 1, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst)
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
               (Arg.var polyPtr, Arg.var gPtr, Arg.var gPtr, Arg.var yPtr, ()) fun r3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var r3.fst, Arg.imm 0, ()) } fun c3 =>
             Expr.jnz (Arg.var c3.fst) eFail
               (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
                  (Arg.var polyPtr, Arg.var gPtr, Arg.var gPtr, ()) fun r4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var r4.fst, Arg.imm 0, ()) } fun c4 =>
                Expr.jnz (Arg.var c4.fst) eFail eBack))
            eBack)) mA := by
  have hwSlot := withDom_mono_pred (P' := FmpzPolySlotCap wPtr P.length)
    (fun _ h => fmpzPolyAtCap_to_slotCap h)
    (by framecalc using hmA : (WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆ _) mA)
  obtain ⟨_, _, _, huA⟩ := qqbarCtxPtrs_unpack (by framecalc using hwSlot :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arA scrPtr scrCap ⋆ _) mA)
  refine sq_call_set_wp hSet hwfFP hwfArA (by framecalc using huA) hYleP
    (fun mS hmS => ?_) (fun mS hmS => ?_)
  · dsimp only; fbranch hs0Z hs0Nz; · exact absurd hs0Z (by decide)
    have hInfoY := q_sq_poly_info (by framecalc using hmS :
      (WithDom (FmpzPolyAtCap stFP wPtr Y P.length) dW0 ⋆ _) mS)
    wp_unfold; refine ⟨BitVec.ofNat 64 Y.length, hInfoY.2.2.2, ?_⟩
    fbranch hyGt1 hyLe1
    · have hY1 : 1 < Y.length := by
        have := hInfoY.2.1; rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hyGt1; exact hyGt1
      have hG1pos : 1 ≤ GL.length := List.length_pos_iff.mpr hGneL
      refine sq_call_divex_inplace_wp hDivex hwfFP hwfArA hneGY
        (by unfold FlintPolyCtxPtrs; framecalc using hmS) (by split <;> omega)
        (fun stDg Gn0 mDg hwfDg hExtDg _ hMulG hmDg => ?_)
        (fun stDg mDg hwfDg hExtDg hmDg => ?_)
      · dsimp only; fbranch hdg0Z hdg0Nz; · exact absurd hdg0Z (by decide)
        have hGn0n := (q_sq_poly_info (by framecalc using hmDg :
          (WithDom (FmpzPolyAtCap stDg gPtr Gn0 P.length) dG0 ⋆ _) mDg)).1
        refine sq_call_prim_wp hPrimPart hwfDg hwfArA (by framecalc using hmDg)
          (fun stGp mGp hwfGp hExtGp hmGp => ?_) (fun stGp mGp hwfGp hExtGp hmGp => ?_)
        · dsimp only; fbranch hgp0Z hgp0Nz; · exact absurd hgp0Z (by decide)
          have hExtFP_Gp := PoolState.Extends.trans hExtDg hExtGp
          let Gn := zPolyPrimitivePart Gn0
          obtain ⟨hGn0Ne, hGn0Len⟩ := sq_div_len hYnorm hGn0n hGneL hYne hMulG
          obtain ⟨hGnNe, hGnNorm, hGnLenEq⟩ := sq_prim_len hGn0n hGn0Ne
          have hGnLt : Gn.length < GL.length := by dsimp only [Gn] at hGnLenEq ⊢; omega
          have hyS := withDom_mono_pred (P' := FmpzPolySlotCap yPtr P.length)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hmGp : (WithDom (FmpzPolyAtCap stDg yPtr Y P.length) dY0 ⋆ _) mGp)
          have hmGpz := sep_mono (P' := AcbAt stGp zPtr vz) (fun _ h => q_acbAt_mono hExtFP_Gp h)
            (by framecalc using hyS : (AcbAt stFP zPtr vz ⋆ _) mGp)
          have hctxGp :=
            q_factor_qqbarCtx_of_polyCtx (m :=
              mGp) hcap58 hscrPos hscrFit (by framecalc using hmGpz)
          have h1 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stGp radPtr Rad P.length) dRad0) (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtFP_Gp h) (by framecalc using hctxGp :
                (WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆ _) mGp)
          have h2 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stGp wPtr Y P.length) dW0) (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtFP_Gp h) (by framecalc using h1 :
                (WithDom (FmpzPolyAtCap stFP wPtr Y P.length) dW0 ⋆ _) mGp)
          have h3 :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stGp pPtr P pAlloc) dP') (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtFP_Gp h) (by framecalc using h2 :
                (WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ _) mGp)
          have h4 :=
            sep_mono (P' := FacsArrayAt stGp facsPtr Fs1 dFs1) (fun _ h =>
              facsArrayAt_mono hExtFP_Gp h) (by framecalc using h3 :
                (FacsArrayAt stFP facsPtr Fs1 dFs1 ⋆ _) mGp)
          exact hBackOk stGp Gn mGp hwfGp hExtFP_Gp hGnNe hGnNorm (by omega) (by omega)
            (by unfold SqLoopMem; framecalc using h4)
        · dsimp only; fbranch hgp0Z hgp0Nz
          · have hExtFP_Gp := PoolState.Extends.trans hExtDg hExtGp
            have d2 :=
              q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hmGp :
                (WithDom (FmpzPolySlotCap gPtr P.length) dG0 ⋆ _) mGp)
            have d3 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
                (WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆ _) mGp)
            have d4 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
                (WithDom (FmpzPolyAtCap stFP wPtr Y P.length) dW0 ⋆ _) mGp)
            have d5 :=
              q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d4 :
                (WithDom (FmpzPolyAtCap stDg yPtr Y P.length) dY0 ⋆ _) mGp)
            have d6 :=
              q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
                (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mGp)
            have hp :=
              sep_mono (P' := WithDom (FmpzPolyAtCap stGp pPtr P pAlloc) dP') (fun _ h =>
                q_fmpzPolyAtCap_withDom_mono hExtFP_Gp h) (by framecalc using d6 :
                  (WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ _) mGp)
            have hf :=
              sep_mono (P' := FacsArrayAt stGp facsPtr Fs1 dFs1) (fun _ h =>
                facsArrayAt_mono hExtFP_Gp h) (by framecalc using hp :
                  (FacsArrayAt stFP facsPtr Fs1 dFs1 ⋆ _) mGp)
            have hz := q_acbAt_to_slot_sep (by framecalc using hf : (AcbAt stFP zPtr vz ⋆ _) mGp)
            have hctx :=
              q_factor_qqbarCtx_of_polyCtx (m := mGp) hcap58 hscrPos hscrFit (by framecalc using hz)
            exact hFail stGp mGp hwfGp hExtFP_Gp (by framecalc using hctx)
          · exact absurd rfl hgp0Nz
      · dsimp only; fbranch hdg0Z hdg0Nz
        · have d2 :=
            q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hmDg :
              (WithDom (FmpzPolySlotCap gPtr P.length) dG0 ⋆ _) mDg)
          have d3 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
              (WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆ _) mDg)
          have d4 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
              (WithDom (FmpzPolyAtCap stFP wPtr Y P.length) dW0 ⋆ _) mDg)
          have d5 :=
            q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d4 :
              (WithDom (FmpzPolyAtCap stDg yPtr Y P.length) dY0 ⋆ _) mDg)
          have d6 :=
            q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
              (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mDg)
          have hp :=
            sep_mono (P' := WithDom (FmpzPolyAtCap stDg pPtr P pAlloc) dP') (fun _ h =>
              q_fmpzPolyAtCap_withDom_mono hExtDg h) (by framecalc using d6 :
                (WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ _) mDg)
          have hf :=
            sep_mono (P' := FacsArrayAt stDg facsPtr Fs1 dFs1) (fun _ h =>
              facsArrayAt_mono hExtDg h) (by framecalc using hp :
                (FacsArrayAt stFP facsPtr Fs1 dFs1 ⋆ _) mDg)
          have hz := q_acbAt_to_slot_sep (by framecalc using hf : (AcbAt stFP zPtr vz ⋆ _) mDg)
          have hctx :=
            q_factor_qqbarCtx_of_polyCtx (m := mDg) hcap58 hscrPos hscrFit (by framecalc using hz)
          exact hFail stDg mDg hwfDg hExtDg (by framecalc using hctx)
        · exact absurd rfl hdg0Nz
    · have hYle1 : Y.length ≤ 1 := by
        have := hInfoY.2.1; rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hyLe1; omega
      have hyS := withDom_mono_pred (P' := FmpzPolySlotCap yPtr P.length)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmS : (WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆ _) mS)
      have hctxS := qqbarCtxPtrs_pack (m := mS) hcap58 hscrPos hscrFit (by framecalc using hyS)
      exact hBackOk stFP GL mS hwfFP (PoolState.Extends.refl stFP) hGneL hGnormL hGlenL (by omega)
        (by unfold SqLoopMem; framecalc using hctxS)
  · dsimp only; fbranch hs0Z hs0Nz
    · have d2 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmS :
          (WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆ _) mS)
      have d3 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
          (WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆ _) mS)
      have d4 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d3 :
          (WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆ _) mS)
      have d5 :=
        q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d4 :
          (WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆ _) mS)
      have d6 :=
        q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
          (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) mS)
      have hz := q_acbAt_to_slot_sep (by framecalc using d6 : (AcbAt stFP zPtr vz ⋆ _) mS)
      have hctx := qqbarCtxPtrs_pack (m := mS) hcap58 hscrPos hscrFit (by framecalc using hz)
      exact hFail stFP mS hwfFP (PoolState.Extends.refl stFP) (by framecalc using hctx)
    · exact absurd rfl hs0Nz

theorem sq_k_loop_step_wp {rs : List Ty} {Γ : Env}
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr evPtr wprec k hitC hitI evOk : BitVec 64} {scrCap pAlloc PLen : Nat}
    {stK : PoolState} {arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vzP : AcbVal} {z0 : CComplex}
    {dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {mK : Mem 64} {Q : Post rs} {X : XPost}
    {eBrk : Expr Val Cont rs} {eNext : Tup Val [i64, i64] → Expr Val Cont rs}
    (hwfK : stK.Wf) (hki : k.toNat < Fs.length) (hFsLt : Fs.length < 2 ^ 58)
    (hevEq : evPtr = scrPtr) (hhcLe : hitC.toNat ≤ k.toNat) (hCnP : vzP.contains z0)
    (hhc0 : evOk = 1#64 → hitC = 0#64 → ∀ i (_ : i < k.toNat) (hFs : i < Fs.length),
      evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0))
    (hhc1 : evOk = 1#64 → hitC = 1#64 → hitI.toNat < k.toNat ∧
      ∀ i (_ : i < k.toNat) (hFs : i < Fs.length), i ≠ hitI.toNat →
        evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0))
    (hmK : (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
      wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stK arB P Rad WL GL Fs vzP dP' dDp0 dG0
      dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mK)
    (hNext : ∀ (stE : PoolState) (hc' hi' : BitVec 64) (mEv : Mem 64),
      stE.Wf → stK.Extends stE → hc'.toNat ≤ k.toNat + 1 →
      (evOk = 1#64 → hc' = 0#64 → ∀ i (_ : i < k.toNat + 1) (hFs : i < Fs.length),
        evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)) →
      (evOk = 1#64 → hc' = 1#64 → hi'.toNat < k.toNat + 1 ∧
        ∀ i (_ : i < k.toNat + 1) (hFs : i < Fs.length), i ≠ hi'.toNat →
          evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)) →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr wPtr
        yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stE arB P Rad WL GL Fs vzP dP' dDp0 dG0 dRad0
        dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mEv →
      wp Γ Q X (eNext (hc', hi', ())) mEv)
    (hBrkFail : ∀ (stE : PoolState) (mEv : Mem 64), stE.Wf → stK.Extends stE →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr wPtr
        yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stE arB P Rad WL GL Fs vzP dP' dDp0 dG0 dRad0
        dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mEv →
      wp Γ Q X eBrk mEv) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var k, Arg.imm 24, ()) } fun pm =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var facsPtr, Arg.var pm.fst, ()) } fun pa =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_poly_acb"
         (Arg.var arbPtr, Arg.var evPtr, Arg.var pa.fst, Arg.var zPtr, Arg.var wprec, ()) fun rE =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var rE.fst, Arg.imm 0, ()) } fun cE =>
       Expr.jnz (Arg.var cE.fst) eBrk
         (Expr.group (sig := [[i64, i64]])
            (fun _Js => Blocks.cons eNext Blocks.nil)
            (fun Js =>
              Expr.load i64 (Arg.var arbPtr) fun ldP =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                (Arg.var ldP, Arg.var evPtr, ()) fun r0 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var r0.fst, Arg.imm 0, ()) } fun c0 =>
              Expr.jnz (Arg.var c0.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var hitC, Arg.imm 1, ()) } fun hcp =>
                 Expr.jump Js.fst (Arg.var hcp.fst, Arg.var k, ()))
                (Expr.jump Js.fst (Arg.var hitC, Arg.var hitI, ()))))) mK := by
  have haddr : facsPtr + k * 24#64 = facsPtr + BitVec.ofNat 64 (24 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  wp_unfold
  refine sq_call_eval_fac_wp hEval hwfK hki hevEq haddr hmK
    (fun stE vEv mEv hwfE hExtE hEvCn hmEv => ?_) (fun stE mEv hwfE hExtE hmEv => ?_)
  · dsimp only; fbranch he0 he1; · exact absurd he0 (by decide)
    have hEvDrop := q_acbAt_to_slot_sep (by framecalc using hmEv : (AcbAt stE scrPtr vEv ⋆ _) mEv)
    have huEv := (qqbarCtxPtrs_unpack (by
      unfold SqLoopMem at hmEv; framecalc using hmEv :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stE arB (scrPtr + 80#64) (scrCap - 80) ⋆
        _) mEv)).2.2.2
    fjoin_vars (inv := fun hc' hi' mJ => mJ = mEv ∧ hc'.toNat ≤ k.toNat + 1 ∧
      (evOk = 1#64 → hc' = 0#64 → ∀ i (_ : i < k.toNat + 1) (hFs : i < Fs.length),
        evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)) ∧
      (evOk = 1#64 → hc' = 1#64 → hi'.toNat < k.toNat + 1 ∧
        ∀ i (_ : i < k.toNat + 1) (hFs : i < Fs.length), i ≠ hi'.toNat →
          evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)))
    · rintro ⟨rfl, hhc'Le, h0', h1'⟩
      exact hNext stE hc' hi' _ hwfE hExtE hhc'Le h0' h1' (by framecalc using hEvDrop)
    · wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using huEv), ?_⟩
      refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
      refine ⟨stE, vEv, _, hwfE, by rw [hevEq]; framecalc using huEv, fun rc0 _ h0z => ?_⟩
      dsimp only; fbranch hczNz hczZ
      · have hhc1t : (hitC + 1#64).toNat = hitC.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact hJ (hitC + 1#64) k mEv ⟨rfl, by rw [hhc1t]; omega,
          fun _ h0 => by
            have := congrArg BitVec.toNat h0
            rw [hhc1t, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega,
          fun heo h1 => by
            have hhcZ : hitC = 0#64 := by
              apply BitVec.eq_of_toNat_eq
              have := congrArg BitVec.toNat h1
              rw [hhc1t, show (1#64 : BitVec 64).toNat = 1 from rfl] at this
              rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
            exact ⟨by omega, fun i hi hFs _ => hhc0 heo hhcZ i (by omega) hFs⟩⟩
      · have hNotRt : evalZPolyC (Fs[k.toNat]'hki) z0 ≠ (0, 0) :=
          fun hrt => (h0z hczZ) (hrt ▸ hEvCn z0 hCnP)
        exact hJ hitC hitI mEv ⟨rfl, by omega,
          fun heo h0 i hi hFs => by
            by_cases hik : i = k.toNat
            · subst hik; exact hNotRt
            · exact hhc0 heo h0 i (by omega) hFs,
          fun heo h1 => by
            obtain ⟨hlt, hoth⟩ := hhc1 heo h1
            exact ⟨by omega, fun i hi hFs hne => by
              by_cases hik : i = k.toNat
              · subst hik; exact hNotRt
              · exact hoth i (by omega) hFs hne⟩⟩
  · dsimp only; fbranch he0 he1
    · exact hBrkFail stE mEv hwfE hExtE hmEv
    · exact absurd rfl he1

theorem sq_drop6_pre {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr : BitVec 64}
    {scrCap pAlloc : Nat} {st stF : PoolState} {ar arF : ArenaState} {P : FmpzPoly} {vz : AcbVal}
    {dP' dDp dG dRad dW dY dFk dFacs : BitVec 64 → Prop} {OutRest R : Mem 64 → Prop} {m : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hExt : st.Extends stF)
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr stF arF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ MemDom dDp ⋆ MemDom dG ⋆ MemDom dRad ⋆ MemDom dW ⋆ MemDom dY ⋆
      MemDom dFk ⋆ MemDom dFacs ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt st zPtr vz ⋆ R) m) :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
     MemDom (fun k => (((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨ dFacs k) ⋆
     MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP' ⋆ OutRest ⋆
     AcbSlot zPtr ⋆ R) m := by
  have dm6 := sq_memDom_merge6 (by framecalc using hm :
    (MemDom dDp ⋆ MemDom dG ⋆ MemDom dRad ⋆ MemDom dW ⋆ MemDom dY ⋆ MemDom dFk ⋆ _) m)
  have dm7 := q_factor_memDom_merge (by framecalc using dm6 : (MemDom _ ⋆ MemDom dFacs ⋆ _) m)
  have hp := sep_mono (P' := WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP')
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using dm7 : (WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ _) m)
  have hz := q_acbAt_to_slot_sep (by framecalc using hp : (AcbAt st zPtr vz ⋆ _) m)
  have hctx := q_factor_qqbarCtx_of_polyCtx (m := m) hcap58 hscrPos hscrFit (by framecalc using hz)
  framecalc using hctx

theorem sq_slots5_fail_pack {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr zPtr
    gPtr radPtr wPtr yPtr fkPtr facsPtr : BitVec 64} {scrCap PLen : Nat}
    {st stF : PoolState} {arF : ArenaState} {vz : AcbVal}
    {dDp dG dRad dW dY dFk dFacs : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hPlenLt : PLen < 2 ^ 58)
    (hdFacsEq : dFacs = inRange facsPtr (24 * PLen))
    (hm : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr stF arF ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ MemDom dDp ⋆
      WithDom (FmpzPolySlotCap gPtr PLen) dG ⋆ WithDom (FmpzPolySlotCap radPtr PLen) dRad ⋆
      WithDom (FmpzPolySlotCap wPtr PLen) dW ⋆ WithDom (FmpzPolySlotCap yPtr PLen) dY ⋆
      WithDom (FmpzPolySlotCap fkPtr PLen) dFk ⋆ region facsPtr (24 * PLen) ⋆
      AcbAt st zPtr vz ⋆ R) m) :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
     MemDom (fun k => (((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨ dFacs k) ⋆
     AcbSlot zPtr ⋆ R) m := by
  have d2 := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hm :
    (WithDom (FmpzPolySlotCap gPtr PLen) dG ⋆ _) m)
  have d3 := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d2 :
    (WithDom (FmpzPolySlotCap radPtr PLen) dRad ⋆ _) m)
  have d4 := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d3 :
    (WithDom (FmpzPolySlotCap wPtr PLen) dW ⋆ _) m)
  have d5 := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d4 :
    (WithDom (FmpzPolySlotCap yPtr PLen) dY ⋆ _) m)
  have d6m := q_factor_fmpzPolySlotCap_to_memDom (by framecalc using d5 :
    (WithDom (FmpzPolySlotCap fkPtr PLen) dFk ⋆ _) m)
  have d7 := sep_mono (P' := MemDom dFacs)
    (fun _ h => by rw [hdFacsEq]; exact region_to_memDom (by omega) h)
    (by framecalc using d6m : (region facsPtr (24 * PLen) ⋆ _) m)
  have dm6 := sq_memDom_merge6 (by framecalc using d7 :
    (MemDom dDp ⋆ MemDom dG ⋆ MemDom dRad ⋆ MemDom dW ⋆ MemDom dY ⋆ MemDom dFk ⋆ _) m)
  have dm7 := q_factor_memDom_merge (by framecalc using dm6 : (MemDom _ ⋆ MemDom dFacs ⋆ _) m)
  have hz := q_acbAt_to_slot_sep (by framecalc using dm7 : (AcbAt st zPtr vz ⋆ _) m)
  have hctx := q_factor_qqbarCtx_of_polyCtx (m := m) hcap58 hscrPos hscrFit (by framecalc using hz)
  framecalc using hctx

theorem sq_facs_nil_intro {st : PoolState} {facsPtr : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} (hm : P m) : (FacsArrayAt st facsPtr [] (fun _ => False) ⋆ P) m :=
  sep_mono (fun _ h => ⟨fun _ hf => hf, h⟩) (by rw [emp_sep]; exact hm)

theorem sq_ev_commit_wp {Γ : Env}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    {ctx outPtr zPtr pPtr polyPtr arbPtr poolPtr arenaPtr scrPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr nfac win : BitVec 64} {scrCap allocOut allocP used : Nat}
    {st stW : PoolState} {ar arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vzW : AcbVal} {z0 : CComplex}
    {dOut dP dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mW : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfW : stW.Wf) (hExtW : st.Extends stW) (hwfAr : ar.Wf) (hwfArB : arB.Wf)
    (hbfB : arB.bufPtr = ar.bufPtr) (hcpB : arB.cap = ar.cap) (htpB : ar.top ≤ arB.top)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hleU : used ≤ scrCap)
    (hPlenLt : P.length < 2 ^ 58) (hnfEq : nfac.toNat = Fs.length) (hFsLt : Fs.length ≤ P.length)
    (hRadNe : Rad ≠ []) (hRadRtZ0 : evalZPolyC Rad z0 = (0, 0))
    (hRadRootIff : ∀ w : CComplex, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC P w = (0, 0))
    (hFsProps : ∀ i (hi : i < Fs.length), (Fs[i]'hi) ≠ [] ∧ zPolyIsNormal (Fs[i]'hi) ∧
      (∀ w : CComplex, evalZPolyC (Fs[i]'hi) w = (0, 0) → evalZPolyC P w = (0, 0)))
    (hCnW : vzW.contains z0)
    (hUnW : ∀ w : CComplex, vzW.contains w → evalZPolyC Rad w = (0, 0) → w = z0)
    (hWinRt : win.toNat < Fs.length → ∀ hlt : win.toNat < Fs.length,
      evalZPolyC (Fs[win.toNat]'hlt) z0 = (0, 0))
    (hcovB : ∀ k, ((((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs k) ∨
        inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k) ∨
        arB.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (vz' : AcbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dOut dOut' →
      (rc = 1#64 → ∀ Out : FmpzPoly, Out ≠ [] → evalZPolyC Out z0 = (0, 0) →
        (∀ w : CComplex, evalZPolyC Out w = (0, 0) → evalZPolyC P w = (0, 0)) →
        vz'.contains z0 →
        (∀ w : CComplex, vz'.contains w → evalZPolyC Out w = (0, 0) → w = z0) →
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
         FmpzPolyUnaryCapPost st' outPtr pPtr P Out allocOut' allocP dOut' dP ⋆
         AcbAt st' zPtr vz' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
         FmpzPolyUnaryCapFail st' outPtr pPtr P allocOut' allocP dOut' dP ⋆
         AcbSlot zPtr ⋆ R) m' → Q (0#64, ()) m'))
    (hmW : (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + BitVec.ofNat 64 used) pPtr
      zPtr gPtr radPtr wPtr yPtr fkPtr facsPtr (scrCap - used)
      (if outPtr = pPtr then allocOut else allocP) P.length stW arB P Rad WL GL Fs vzW
      (if outPtr = pPtr then dOut else dP) dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs ar.retired
      (SqOutRest outPtr pPtr allocOut dOut) R ⋆ region scrPtr used) mW) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arbPtr, Arg.imm 8, ()) } fun p1 =>
       Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p1.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arbPtr, Arg.imm 16, ()) } fun p2 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var p2.fst)
        (Expr.group (sig := [[i64]])
          (fun _Js => Blocks.cons (fun p3 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
              (Arg.var ctx, Arg.var outPtr, Arg.var p3.fst,
               Arg.var (BitVec.ofNat 64 ar.top), ()) fun r =>
            Expr.ret (Arg.var r.fst, ())) Blocks.nil)
          (fun Js =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                        args := (Arg.var win, Arg.var nfac, ()) } fun c =>
            Expr.jnz (Arg.var c.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var win, Arg.imm 24, ()) } fun pm =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var facsPtr, Arg.var pm.fst, ()) } fun pa =>
               Expr.jump Js.fst (Arg.var pa.fst, ()))
              (Expr.jump Js.fst (Arg.var radPtr, ())))))) mW := by
  unfold SqLoopMem at hmW; wp_unfold
  obtain ⟨hok1, hok2, hmR⟩ := q_factor_qqbarCtx_restore_scr (m := mW)
    hcap58 hscrPos hscrFit hleU (by framecalc using hmW)
  have hLmR : SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr
      yPtr fkPtr facsPtr scrCap (if outPtr = pPtr then allocOut else allocP) P.length stW arB P
      Rad WL GL Fs vzW (if outPtr = pPtr then dOut else dP) dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs
      ar.retired (SqOutRest outPtr pPtr allocOut dOut) R
      (storeMem (storeMem mW i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
    unfold SqLoopMem; framecalc using hmR
  refine ⟨hok1, hok2, ?_⟩
  let SrcJoin : BitVec 64 → Mem 64 → Prop := fun srcPtr mS =>
    ∃ (Out : FmpzPoly) (allocSrc : Nat) (dSrc dRest : BitVec 64 → Prop),
      Out ≠ [] ∧ evalZPolyC Out z0 = (0, 0) ∧
      (∀ w : CComplex, evalZPolyC Out w = (0, 0) → evalZPolyC P w = (0, 0)) ∧
      (∀ k, (dSrc k ∨ dRest k ∨ arB.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stW arB scrPtr scrCap ⋆
       FmpzPolyUnaryCapPre stW outPtr pPtr P allocOut allocP dOut dP ⋆
       WithDom (FmpzPolyAtCap stW srcPtr Out allocSrc) dSrc ⋆
       MemDom dRest ⋆ MemDom ar.retired ⋆ AcbAt stW zPtr vzW ⋆ R) mS
  fjoin_vars (inv := fun srcPtr mS => SrcJoin srcPtr mS)
  · rintro ⟨Out, allocSrc, dSrc, dRest, hONe, hORt, hOImp, hcovS, hmS⟩
    refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
    exact sq_commit_src_spec hwfW hExtW hwfAr hwfArB hbfB hcpB htpB hcovS
      hONe hORt hOImp hCnW
      (fun w hw hr => hUnW w hw ((hRadRootIff w).mpr (hOImp w hr)))
      hQ (by framecalc using hmS)
  · fbranch hwinLt hwinGe
    · have hwi : win.toNat < Fs.length := by rw [← hnfEq]; exact hwinLt
      have haddr : facsPtr + win * 24#64 = facsPtr + BitVec.ofNat 64 (24 * win.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      obtain ⟨dK, dRest, hcvK, hmCK⟩ := sq_commit_fac_idx_prep hPlenLt (by omega) hwi hcovB hLmR
      have hFP := hFsProps win.toNat hwi
      exact hJ (facsPtr + win * 24#64) _ ⟨Fs[win.toNat]'hwi, (Fs[win.toNat]'hwi).length,
        dK, dRest, hFP.1, hWinRt hwi hwi, hFP.2.2, hcvK, by rw [haddr]; exact hmCK⟩
    · obtain ⟨dRest, hcvR, hmCR⟩ := sq_commit_rad_prep hPlenLt (by omega) hcovB hLmR
      exact hJ radPtr _ ⟨Rad, P.length, dRad0, dRest, hRadNe, hRadRtZ0,
        fun w hr => (hRadRootIff w).mp hr, hcvR, hmCR⟩

theorem sq_prec_loop_wp {rs : List Ty} {Γ : Env}
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosurePresZSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr evPtr nfac extra : BitVec 64} {scrCap pAlloc PLen : Nat}
    {st stB : PoolState} {arB : ArenaState} {P Rad WL GL : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {z0 : CComplex}
    {dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs dRet : BitVec 64 → Prop}
    {OutRest R : Mem 64 → Prop} {mE : Mem 64} {Q : Post rs} {X : XPost}
    {eDone : Tup Val [i64, i64] → Expr Val Cont rs}
    (hwfB : stB.Wf) (hExtB : st.Extends stB) (hevEq : evPtr = scrPtr)
    (hnfEq : nfac.toNat = Fs.length) (hFsLt : Fs.length < 2 ^ 58)
    (hRadNe : Rad ≠ []) (hRad3 : 3 ≤ Rad.length) (hRadRtZ0 : evalZPolyC Rad z0 = (0, 0))
    (hFsRoot : ∃ i, ∃ hi : i < Fs.length, evalZPolyC (Fs[i]'hi) z0 = (0, 0))
    (hCn : vz.contains z0)
    (hRadUnZ0 : ∀ w : CComplex, vz.contains w → evalZPolyC Rad w = (0, 0) → w = z0)
    (hmE : (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
      wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stB arB P Rad WL GL Fs vz dP' dDp0 dG0
      dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mE)
    (hDone : ∀ (win prec' : BitVec 64) (stP : PoolState) (vzP : AcbVal) (mP : Mem 64),
      stP.Wf → st.Extends stP → vzP.contains z0 →
      (∀ w : CComplex, vzP.contains w → evalZPolyC Rad w = (0, 0) → w = z0) →
      (win.toNat < Fs.length → ∀ hlt : win.toNat < Fs.length,
        evalZPolyC (Fs[win.toNat]'hlt) z0 = (0, 0)) →
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr wPtr
        yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stP arB P Rad WL GL Fs vzP dP' dDp0 dG0
        dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mP →
      wp Γ Q X (eDone (win, prec', ())) mP) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun _Js1 => Blocks.cons eDone Blocks.nil)
        (fun Js =>
          Expr.group (sig := [[i64]])
            (fun Js1 => Blocks.cons (fun p46 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                          args := (Arg.var p46.fst, Arg.imm 4096, ()) } fun p47 =>
              Expr.jnz (Arg.var p47.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p46.fst, Arg.var extra, ()) } fun p48 =>
                 Expr.call (as := [i64]) (bs := [i64]) "qqbar_clamp_prec"
                   (Arg.var p48.fst, ()) fun p49 =>
                 Expr.group (sig := [[i64, i64, i64, i64]])
                   (fun _Js2 => Blocks.cons (fun p50 =>
                     Expr.group (sig := [[]])
                       (fun _Js3 => Blocks.cons (fun _p51 =>
                         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                           "qqbar_refine_enclosure"
                           (Arg.var arbPtr, Arg.var zPtr, Arg.var radPtr,
                            Arg.var p46.fst, ()) fun rR =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                     args := (Arg.var rR.fst, Arg.imm 0, ()) } fun cR =>
                         Expr.jnz (Arg.var cR.fst)
                           (Expr.jump Js.fst (Arg.var nfac, Arg.var p46.fst, ()))
                           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p46.fst, Arg.imm 2, ()) } fun p2 =>
                            Expr.jump Js1.fst (Arg.var p2.fst, ()))) Blocks.nil)
                       (fun Js3 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                     args := (Arg.var p50.snd.snd.fst, Arg.imm 0, ()) } fun cEO =>
                         Expr.jnz (Arg.var cEO.fst)
                           (Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                        args := (Arg.var p50.fst, Arg.imm 1, ()) } fun cH1 =>
                            Expr.jnz (Arg.var cH1.fst)
                              (Expr.jump Js.fst (Arg.var p50.snd.fst, Arg.var p46.fst, ()))
                              (Expr.jump Js3.fst ()))
                           (Expr.jump Js3.fst ()))) Blocks.nil)
                   (fun JsK =>
                     Expr.group (sig := [[i64, i64, i64]])
                       (fun Js2 => Blocks.cons (fun p50 =>
                         Expr.let_ { sig := [i64, i64], code :=
                           OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                     args :=
                                       (Arg.var p50.snd.snd.fst, Arg.var nfac, ()) } fun p51 =>
                         Expr.jnz (Arg.var p51.fst)
                           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args :=
                                          (Arg.var p50.snd.snd.fst, Arg.imm 24, ()) } fun p52 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var facsPtr, Arg.var p52.fst, ()) } fun p53 =>
                            Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                              "qqbar_eval_poly_acb"
                              (Arg.var arbPtr, Arg.var evPtr, Arg.var p53.fst, Arg.var zPtr,
                               Arg.var p49.fst, ()) fun rE =>
                            Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                        args := (Arg.var rE.fst, Arg.imm 0, ()) } fun cE =>
                            Expr.jnz (Arg.var cE.fst)
                              (Expr.jump JsK.fst (Arg.var p50.fst, Arg.var p50.snd.fst, Arg.imm 0,
                                Arg.var p50.snd.snd.fst, ()))
                              (Expr.group (sig := [[i64, i64]])
                                (fun _Js4 => Blocks.cons (fun p =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var p50.snd.snd.fst, Arg.imm 1, ()) }
                                    fun p54 =>
                                  Expr.jump Js2.fst (Arg.var p.fst, Arg.var p.snd.fst,
                                    Arg.var p54.fst, ())) Blocks.nil)
                                (fun Js4 =>
                                  Expr.load i64 (Arg.var arbPtr) fun ld =>
                                  Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                                    (Arg.var ld, Arg.var evPtr, ()) fun r0 =>
                                  Expr.let_ { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                              args := (Arg.var r0.fst, Arg.imm 0, ()) } fun c0 =>
                                  Expr.jnz (Arg.var c0.fst)
                                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args :=
                                                   (Arg.var p50.fst, Arg.imm 1, ()) } fun hcp =>
                                     Expr.jump Js4.fst (Arg.var hcp.fst, Arg.var p50.snd.snd.fst,
                                       ()))
                                    (Expr.jump Js4.fst (Arg.var p50.fst, Arg.var p50.snd.fst,
                                      ())))))
                           (Expr.jump JsK.fst (Arg.var p50.fst, Arg.var p50.snd.fst, Arg.imm 1,
                             Arg.var p50.snd.snd.fst, ()))) Blocks.nil)
                       (fun Js2 => Expr.jump Js2.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))))
                (Expr.jump Js.fst (Arg.var nfac, Arg.var p46.fst, ()))) Blocks.nil)
            (fun Js1 => Expr.jump Js1.fst (Arg.imm 128, ())))) mE := by
  let PrecInv : Nat → BitVec 64 → Mem 64 → Prop := fun muP prec mP =>
    ∃ (stP : PoolState) (vzP : AcbVal),
      stP.Wf ∧ st.Extends stP ∧ 1 ≤ prec.toNat ∧ prec.toNat ≤ 32768 ∧
      32768 - prec.toNat ≤ muP ∧ vzP.contains z0 ∧
      (∀ w : CComplex, vzP.contains w → evalZPolyC Rad w = (0, 0) → w = z0) ∧
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr wPtr
        yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stP arB P Rad WL GL Fs vzP dP' dDp0 dG0
        dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mP
  let PrecBrk : BitVec 64 → Mem 64 → Prop := fun win mP =>
    ∃ (stP : PoolState) (vzP : AcbVal),
      stP.Wf ∧ st.Extends stP ∧ vzP.contains z0 ∧
      (∀ w : CComplex, vzP.contains w → evalZPolyC Rad w = (0, 0) → w = z0) ∧
      (win.toNat < Fs.length → ∀ hlt : win.toNat < Fs.length,
        evalZPolyC (Fs[win.toNat]'hlt) z0 = (0, 0)) ∧
      (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr wPtr
        yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stP arB P Rad WL GL Fs vzP dP' dDp0 dG0
        dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mP
  refine wp_loop_break_group (fun xs mP => PrecBrk xs.1 mP) (fun muP xs mP => PrecInv muP xs.1 mP)
    (fun _ ⟨win, prec', ⟨⟩⟩ mP hBrkP => by
      dsimp only at hBrkP ⊢
      rcases hBrkP with ⟨stP, vzP, hwfP, hExtP, hCnP, hUnP, hWinRt, hmP⟩
      exact hDone win prec' stP vzP mP hwfP hExtP hCnP hUnP hWinRt hmP)
    (fun _ _ muP ⟨prec, ⟨⟩⟩ mP hBrk hBack hInvP => by
      dsimp only at hInvP ⊢
      rcases hInvP with ⟨stP, vzP, hwfP, hExtP, hpr1, hprLe, hmuP, hCnP, hUnP, hmP⟩
      fbranch hprOk hprDone
      · refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
        let KInv : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop :=
          fun muK hitC hitI k mK =>
          ∃ (stK : PoolState), stK.Wf ∧ st.Extends stK ∧ k.toNat ≤ Fs.length ∧
            Fs.length - k.toNat ≤ muK ∧ hitC.toNat ≤ k.toNat ∧
            (hitC = 0#64 → ∀ i (_ : i < k.toNat) (hFs : i < Fs.length),
              evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)) ∧
            (hitC = 1#64 → hitI.toNat < k.toNat ∧
              ∀ i (_ : i < k.toNat) (hFs : i < Fs.length), i ≠ hitI.toNat →
                evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)) ∧
            (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
              wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stK arB P Rad WL GL Fs vzP dP'
              dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mK
        let KBrk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop :=
          fun hitC hitI evOk mK =>
          ∃ (stK : PoolState), stK.Wf ∧ st.Extends stK ∧ (evOk = 0#64 ∨ evOk = 1#64) ∧
            (evOk = 1#64 → hitC = 1#64 → hitI.toNat < Fs.length ∧
              ∀ i (hi : i < Fs.length), i ≠ hitI.toNat → evalZPolyC (Fs[i]'hi) z0 ≠ (0, 0)) ∧
            (SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr (scrPtr + 80#64) pPtr zPtr gPtr radPtr
              wPtr yPtr fkPtr facsPtr (scrCap - 80) pAlloc PLen stK arB P Rad WL GL Fs vzP dP'
              dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs dRet OutRest R ⋆ AcbSlot scrPtr) mK
        refine wp_loop_break_group
          (fun xsK mK => KBrk xsK.1 xsK.2.1 xsK.2.2.1 mK)
          (fun muK xsK mK => KInv muK xsK.1 xsK.2.1 xsK.2.2.1 mK)
          (fun _ xsK mK hBrkK => by
            let hitC := xsK.1; let hitI := xsK.2.1; let evOk := xsK.2.2.1
            rcases hBrkK with ⟨stK, hwfK, hExtK, hEO01, hHit1, hmK⟩
            refine wp_join_group (fun _ mR0 => mR0 = mK)
              (fun _ _ mR0 hEq => by
                subst hEq
                refine sq_call_refine_rad_wp hRefine hwfK hRadNe hRad3 hRadRtZ0 hCnP hUnP hmK
                  (fun stR vzR mR hwfR hExtR hCnR hUnR hmR => ?_)
                  (fun stR mR hwfR hExtR hmR => ?_)
                · dsimp only; fbranch hr0 hr1; · exact absurd hr0 (by decide)
                  have hpr4k : prec.toNat ≤ 4096 := hprOk
                  have hpr2 : (prec * 2#64).toNat = 2 * prec.toNat := by
                    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  exact hBack (32768 - 2 * prec.toNat) (prec * 2#64, ()) mR (by omega)
                    ⟨stR, vzR, hwfR, PoolState.Extends.trans hExtK hExtR,
                      by rw [hpr2]; omega, by rw [hpr2]; omega, by rw [hpr2]; omega,
                      hCnR, hUnR, hmR⟩
                · dsimp only; fbranch hr0 hr1
                  · exact hBrk (nfac, prec, ()) mR ⟨stR, vzP, hwfR,
                      PoolState.Extends.trans hExtK hExtR, hCnP, hUnP,
                      fun hlt => by rw [hnfEq] at hlt; omega, hmR⟩
                  · exact absurd rfl hr1)
              (fun _ hJref => by
                fbranch heoNz heoZ
                · fbranch hhc1 hhcNe1
                  · obtain ⟨_, hoth⟩ := hHit1 (hEO01.resolve_left heoNz) hhc1
                    exact hBrk (hitI, prec, ()) mK ⟨stK, vzP, hwfK, hExtK, hCnP, hUnP,
                      fun _ hlt => sq_excl_root_at hFsRoot hoth hlt, hmK⟩
                  · exact hJref () mK rfl
                · exact hJref () mK rfl))
          (fun _ _ muK ⟨hitC, hitI, k, ⟨⟩⟩ mK hBrkK hBackK hInvK => by
            dsimp only at hInvK ⊢
            rcases hInvK with ⟨stK, hwfK, hExtK, hkLe, hmuK, hhcLe, hhc0, hhc1, hmK⟩
            fbranch hkLt hkGe
            · have hki : k.toNat < Fs.length := by rw [← hnfEq]; exact hkLt
              have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine sq_k_loop_step_wp (evOk := 1#64) hEval hAcbCon0 hwfK hki (by omega)
                hevEq hhcLe hCnP (fun _ => hhc0) (fun _ => hhc1) hmK
                (fun stE hc' hi' mEv hwfE hExtE hhc'Le h0' h1' hmEv => ?_)
                (fun stE mEv hwfE hExtE hmEv => ?_)
              · wp_unfold
                refine hBackK (Fs.length - (k.toNat + 1)) (hc', hi', k + 1#64, ()) mEv
                  (by omega) ?_
                dsimp only
                exact ⟨stE, hwfE, PoolState.Extends.trans hExtK hExtE,
                  by rw [hk1]; omega, by rw [hk1]; omega, by rw [hk1]; exact hhc'Le,
                  by rw [hk1]; exact h0' rfl, by rw [hk1]; exact h1' rfl, hmEv⟩
              · wp_unfold
                refine hBrkK (hitC, hitI, 0#64, k, ()) mEv ?_
                dsimp only
                exact ⟨stE, hwfE, PoolState.Extends.trans hExtK hExtE, Or.inl rfl,
                  fun h => absurd h (by decide), hmEv⟩
            · have hkEq : k.toNat = Fs.length := by
                have : Fs.length ≤ k.toNat := by rw [← hnfEq]; exact hkGe
                omega
              refine hBrkK (hitC, hitI, 1#64, k, ()) mK ?_
              dsimp only
              exact ⟨stK, hwfK, hExtK, Or.inr rfl,
                fun _ h1 => by
                  obtain ⟨hlt, hoth⟩ := hhc1 h1
                  exact ⟨by omega, fun i hi hne => hoth i (by omega) hi hne⟩, hmK⟩)
          (fun _ _ _ hLK => by
            exact hLK Fs.length (0#64, 0#64, 0#64, ()) mP
              ⟨stP, hwfP, hExtP, by simp, by simp, by simp,
                fun _ _ hi _ => by simp at hi, fun h => absurd h (by decide), hmP⟩)
      · exact hBrk (nfac, prec, ()) mP ⟨stP, vzP, hwfP, hExtP, hCnP, hUnP,
          fun hlt => by rw [hnfEq] at hlt; omega, hmP⟩)
    (fun _ _ _ hLP => by
      wp_unfold
      exact hLP (32768 - 128) (128#64, ()) mE
        ⟨stB, vz, hwfB, hExtB, by decide, by decide, by decide, hCn, hRadUnZ0, hmE⟩)

theorem sq_push_fac_wp {Γ : Env}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
     facsPtr nfac : BitVec 64} {scrCap pAlloc : Nat}
    {stFP : PoolState} {ar arL : ArenaState} {P Rad WL GL Y Fk : FmpzPoly} {Fs : List FmpzPoly}
    {vz : AcbVal} {z0 : CComplex}
    {dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs : BitVec 64 → Prop} {OutRest R : Mem 64 → Prop}
    {mFP : Mem 64} {Q : Post [i64]} {X : XPost} {eCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hwfArL : arL.Wf) (hbfL : arL.bufPtr = ar.bufPtr) (hcpL : arL.cap = ar.cap)
    (htpL : ar.top ≤ arL.top) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hPlenLt : P.length < 2 ^ 58)
    (hRadLenLe : Rad.length ≤ P.length) (hnfEq : nfac.toNat = Fs.length)
    (hFWle : Fs.length + WL.length ≤ Rad.length) (hWimp : ∀ w : CComplex,
      evalZPolyC WL w = (0, 0) → evalZPolyC P w = (0, 0))
    (hFkNe : Fk ≠ []) (hFkNorm : zPolyIsNormal Fk) (hFkLenW : Fk.length ≤ WL.length)
    (hSumLen : Fk.length + Y.length - 1 = WL.length)
    (hStepRoots : ∀ w : CComplex, evalZPolyC WL w = (0, 0) ↔
      evalZPolyC Fk w = (0, 0) ∨ evalZPolyC Y w = (0, 0))
    (hFsProps : ∀ i (hi : i < Fs.length), (Fs[i]'hi) ≠ [] ∧ zPolyIsNormal (Fs[i]'hi) ∧
      (∀ w : CComplex, evalZPolyC (Fs[i]'hi) w = (0, 0) → evalZPolyC P w = (0, 0)))
    (hCovRoot : evalZPolyC WL z0 = (0, 0) ∨
      ∃ i, ∃ hi : i < Fs.length, evalZPolyC (Fs[i]'hi) z0 = (0, 0))
    (hcovL : ∀ k, ((((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs k) ∨
        inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k) ∨
        arL.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arL.top - ar.top) k)
    (hctxFP : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arL scrPtr scrCap ⋆
      MemDom dDp0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
      WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
      WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
      WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
      WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆
      FacsArrayAt stFP facsPtr Fs dFs ⋆
      region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
      WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R) mFP)
    (hFailOom : ∀ mCb,
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arL scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆
       FacsArrayAt stFP facsPtr Fs dFs ⋆
       region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆
       AcbSlot zPtr ⋆ R) mCb →
      storeOk mCb i64 (arenaPtr + 8#64) ∧
      Q (0#64, ()) (storeMem mCb i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
    (hCont : ∀ (nfac1 : BitVec 64) (arA : ArenaState) (Fs1 : List FmpzPoly)
        (dFs1 : BitVec 64 → Prop) (mA : Mem 64),
      arA.Wf → arA.bufPtr = ar.bufPtr → arA.cap = ar.cap → ar.top ≤ arA.top →
      nfac1.toNat = Fs1.length → Fs1.length + Y.length ≤ Rad.length →
      (∀ i (hi : i < Fs1.length), (Fs1[i]'hi) ≠ [] ∧ zPolyIsNormal (Fs1[i]'hi) ∧
        (∀ w : CComplex, evalZPolyC (Fs1[i]'hi) w = (0, 0) → evalZPolyC P w = (0, 0))) →
      (evalZPolyC Y z0 = (0, 0) ∨
        ∃ i, ∃ hi : i < Fs1.length, evalZPolyC (Fs1[i]'hi) z0 = (0, 0)) →
      (∀ k, ((((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs1 k) ∨
          inRange (facsPtr + BitVec.ofNat 64 (24 * Fs1.length)) (24 * (P.length - Fs1.length)) k) ∨
          arA.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arA.top - ar.top) k) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arA scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
       WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
       WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
       WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
       WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
       FacsArrayAt stFP facsPtr Fs1 dFs1 ⋆
       region (facsPtr + BitVec.ofNat 64 (24 * Fs1.length)) (24 * (P.length - Fs1.length)) ⋆
       WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R) mA →
      wp Γ Q X (eCont (nfac1, ())) mA) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _Js => Blocks.cons eCont Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var fkPtr, Arg.imm 8, ()) } fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var ld, Arg.imm 1, ()) } fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var fkPtr, Arg.imm 8, ()) } fun p2 =>
             Expr.load i64 (Arg.var p2.fst) fun ld2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var ld2, Arg.imm 8, ()) } fun p3 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
               (Arg.var arenaPtr, Arg.var p3.fst, ()) fun rCb =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var rCb.fst, Arg.imm 0, ()) } fun cCb =>
             Expr.jnz (Arg.var cCb.fst)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var arenaPtr, Arg.imm 8, ()) } fun pA =>
                Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var pA.fst)
                  (Expr.ret (Arg.imm 0, ())))
               (Expr.group (sig := [[i64]])
                 (fun Js3 => Blocks.cons (fun p36 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var fkPtr, Arg.imm 8, ()) } fun p37 =>
                   Expr.load i64 (Arg.var p37.fst) fun ld3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                               args := (Arg.var p36.fst, Arg.var ld3, ()) } fun p38 =>
                   Expr.jnz (Arg.var p38.fst)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p36.fst, Arg.imm 8, ()) } fun p39 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var rCb.fst, Arg.var p39.fst, ()) } fun pDst =>
                      Expr.load i64 (Arg.var fkPtr) fun ldC =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var p36.fst, Arg.imm 8, ()) } fun p40 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var ldC, Arg.var p40.fst, ()) } fun p41 =>
                      Expr.load i64 (Arg.var p41.fst) fun ldV =>
                      Expr.store (Arg.var ldV) (Arg.var pDst.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p36.fst, Arg.imm 1, ()) } fun pN =>
                         Expr.jump Js3.fst (Arg.var pN.fst, ())))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var nfac, Arg.imm 24, ()) } fun pm0 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var facsPtr, Arg.var pm0.fst, ()) } fun pa0 =>
                      Expr.store (Arg.var rCb.fst) (Arg.var pa0.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var nfac, Arg.imm 24, ()) } fun pm1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var facsPtr, Arg.var pm1.fst, ()) } fun pa1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var fkPtr, Arg.imm 8, ()) } fun pf1 =>
                         Expr.load i64 (Arg.var pf1.fst) fun ldL1 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var pa1.fst, Arg.imm 8, ()) } fun pa18 =>
                         Expr.store (Arg.var ldL1) (Arg.var pa18.fst)
                           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var nfac, Arg.imm 24, ()) } fun pm2 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var facsPtr, Arg.var pm2.fst, ()) } fun pa2 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var fkPtr, Arg.imm 8, ()) } fun pf2 =>
                            Expr.load i64 (Arg.var pf2.fst) fun ldL2 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var pa2.fst, Arg.imm 16, ()) } fun pa216 =>
                            Expr.store (Arg.var ldL2) (Arg.var pa216.fst)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var nfac, Arg.imm 1, ()) } fun pnf1 =>
                               Expr.jump Js.fst (Arg.var pnf1.fst, ())))))) Blocks.nil)
                 (fun Js3 => Expr.jump Js3.fst (Arg.imm 0, ()))))
            (Expr.jump Js.fst (Arg.var nfac, ())))) mFP := by
  let AfterPush : BitVec 64 → Mem 64 → Prop := fun nfac1 mA =>
    ∃ (arA : ArenaState) (Fs1 : List FmpzPoly) (dFs1 : BitVec 64 → Prop),
      arA.Wf ∧ arA.bufPtr = ar.bufPtr ∧ arA.cap = ar.cap ∧ ar.top ≤ arA.top ∧
      nfac1.toNat = Fs1.length ∧ Fs1.length + Y.length ≤ Rad.length ∧
      (∀ i (hi : i < Fs1.length), (Fs1[i]'hi) ≠ [] ∧ zPolyIsNormal (Fs1[i]'hi) ∧
        (∀ w : CComplex, evalZPolyC (Fs1[i]'hi) w = (0, 0) → evalZPolyC P w = (0, 0))) ∧
      (evalZPolyC Y z0 = (0, 0) ∨
        ∃ i, ∃ hi : i < Fs1.length, evalZPolyC (Fs1[i]'hi) z0 = (0, 0)) ∧
      (∀ k, ((((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs1 k) ∨
          inRange (facsPtr + BitVec.ofNat 64 (24 * Fs1.length)) (24 * (P.length - Fs1.length)) k) ∨
          arA.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arA.top - ar.top) k) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arA scrPtr scrCap ⋆
       MemDom dDp0 ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
       WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
       WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
       WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
       WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
       FacsArrayAt stFP facsPtr Fs1 dFs1 ⋆
       region (facsPtr + BitVec.ofNat 64 (24 * Fs1.length)) (24 * (P.length - Fs1.length)) ⋆
       WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R) mA
  refine wp_join_group (fun xs mA => AfterPush xs.1 mA)
    (fun _ ⟨nfac1, ⟨⟩⟩ mA hA => by
      dsimp only at hA ⊢
      rcases hA with ⟨arA, Fs1, dFs1, hwfA, hbfA, hcpA, htpA, hnf1, hFY, hFs1P, hCv1, hcvA, hmA⟩
      exact hCont nfac1 arA Fs1 dFs1 mA hwfA hbfA hcpA htpA hnf1 hFY hFs1P hCv1 hcvA hmA)
    (fun _ hJ => ?_)
  have hldFkL := (q_sq_poly_info (by framecalc using hctxFP :
    (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mFP)).2.2.2
  wp_unfold; refine ⟨BitVec.ofNat 64 Fk.length, hldFkL, ?_⟩
  fbranch hfkGt1 hfkLe1
  · have hFk1 : 1 < Fk.length := by
      rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hfkGt1; exact hfkGt1
    have h8Fk : (BitVec.ofNat 64 Fk.length * (8 : BitVec 64)).toNat = 8 * Fk.length := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h8Al : (((if (BitVec.ofNat 64 Fk.length * (8 : BitVec 64)).toNat = 0 then 8
        else (BitVec.ofNat 64 Fk.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 = 8 * Fk.length :=
          by
      rw [h8Fk]; split <;> omega
    obtain ⟨_, _, _, huFP⟩ := qqbarCtxPtrs_unpack (by framecalc using hctxFP :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arL scrPtr scrCap ⋆ _) mFP)
    refine ⟨BitVec.ofNat 64 Fk.length, hldFkL, ?_⟩
    refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨arL, _, hwfArL, by framecalc using huFP, fun cbPtr mCb hcbRes => ?_⟩
    dsimp only; fbranch hcbZ hcbNz
    · rcases hcbRes with ⟨_, hmCb⟩ | ⟨_, hne, _⟩
      · have d2 := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hmCb :
          (WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆ _) mCb)
        have d3 := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d2 :
          (WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆ _) mCb)
        have d4 := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d3 :
          (WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆ _) mCb)
        have d5 := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d4 :
          (WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆ _) mCb)
        have d6m := q_factor_fmpzPolyAtCap_to_memDom (by framecalc using d5 :
          (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mCb)
        have hz := q_acbAt_to_slot_sep (by framecalc using d6m : (AcbAt stFP zPtr vz ⋆ _) mCb)
        have hctx := qqbarCtxPtrs_pack (m := mCb) hcap58 hscrPos hscrFit (by framecalc using hz)
        wp_unfold; exact hFailOom mCb (by framecalc using hctx)
      · exact absurd hcbZ hne
    · rcases hcbRes with ⟨h0, _⟩ | ⟨hcbEq, _, _, hwfCb, _, hmCb⟩
      · exact absurd h0 hcbNz
      · rw [h8Al] at hwfCb hmCb
        have hCbEx : ∃ ws : List (BitVec 64), ws.length = Fk.length ∧
            (array64 cbPtr ws ⋆ FlintArenaAt arenaPtr (arL.bump (8 * Fk.length)) ⋆
             cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
             cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
             cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
             cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
             BiPool.At poolPtr stFP ⋆ region scrPtr scrCap ⋆
             MemDom dDp0 ⋆ MemDom ar.retired ⋆
             WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
             WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
             WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
             WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
             WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆
             FacsArrayAt stFP facsPtr Fs dFs ⋆
             region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
             WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆
             AcbAt stFP zPtr vz ⋆ R) mCb := by
          obtain ⟨m1, m2, hu1, hd1, hReg, hR1⟩ := sep_iff.mp
            (by framecalc using hmCb : (region cbPtr (8 * Fk.length) ⋆ _) mCb)
          obtain ⟨ws, hl, ha⟩ := region_to_array64 Fk.length (by omega) hReg
          have h0 := sep_iff.mpr ⟨m1, m2, hu1, hd1, ha, hR1⟩
          exact ⟨ws, hl, by framecalc using h0⟩
        obtain ⟨ws0, hws0L, hmCbA⟩ := hCbEx
        fwhile_vars (μ := fun j => Fk.length - j.toNat)
          (inv := fun j mJ => ∃ ws : List (BitVec 64),
            ws.length = Fk.length ∧ j.toNat ≤ Fk.length ∧
            (∀ i (_ : i < j.toNat) (hws : i < ws.length) (hFk : i < Fk.length),
              BigInt.Denotes stFP (ws[i]'hws) (Fk[i]'hFk)) ∧
            (array64 cbPtr ws ⋆ FlintArenaAt arenaPtr (arL.bump (8 * Fk.length)) ⋆
             cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
             cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
             cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
             cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
             BiPool.At poolPtr stFP ⋆ region scrPtr scrCap ⋆
             MemDom dDp0 ⋆ MemDom ar.retired ⋆
             WithDom (FmpzPolyAtCap stFP gPtr GL P.length) dG0 ⋆
             WithDom (FmpzPolyAtCap stFP radPtr Rad P.length) dRad0 ⋆
             WithDom (FmpzPolyAtCap stFP wPtr WL P.length) dW0 ⋆
             WithDom (FmpzPolyAtCap stFP yPtr Y P.length) dY0 ⋆
             WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆
             FacsArrayAt stFP facsPtr Fs dFs ⋆
             region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
             WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R) mJ)
        · rintro ⟨ws, hwsL, hjLe, hwsDen, hmJ⟩
          obtain ⟨fkC', hsFk', _, hhsL', _, _, hdenFk', hldC', hldL', hldE'⟩ :=
            sq_poly_reads_all (by framecalc using hmJ :
              (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mJ)
          wp_unfold; refine ⟨BitVec.ofNat 64 Fk.length, hldL', ?_⟩
          fbranch hjLt hjGe
          · have hji : j.toNat < Fk.length := by
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hjLt
            have hj8 : j * (8 : BitVec 64) = BitVec.ofNat 64 (8 * j.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
                BitVec.toNat_ofNat]; omega
            have hdenJ : BigInt.Denotes stFP (hsFk'[j.toNat]'(by omega)) (Fk[j.toNat]'hji) :=
              sq_biList_getElem hdenFk' j.toNat (by omega)
            refine ⟨fkC', hldC', hsFk'[j.toNat]'(by omega),
              by rw [hj8]; exact hldE' j.toNat (by omega), ?_⟩
            obtain ⟨hst, hmJ'⟩ := store_array64 (i := j.toNat) (hsFk'[j.toNat]'(by omega))
              (by omega : j.toNat < ws.length) (by framecalc using hmJ : (array64 cbPtr ws ⋆ _) mJ)
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨by rw [hj8]; exact hst, by
              rw [hj8]
              exact hBack (j + 1#64) _ (by rw [hj1]; omega)
                ⟨ws.set j.toNat (hsFk'[j.toNat]'(by omega)), by simp [hwsL], by rw [hj1]; omega,
                  fun i hi hws hFk => by
                    rw [hj1] at hi; by_cases hij : i = j.toNat
                    · subst hij; simpa using hdenJ
                    · rw [List.getElem_set_ne (by omega)]
                      exact hwsDen i (by omega) (by omega) hFk,
                  by framecalc using hmJ'⟩⟩
          · have hjEq : j.toNat = Fk.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hjGe; omega
            have hwsDenAll :=
              sq_biList_of_forall hwsL (fun i hi => hwsDen i (by omega) hi (by omega))
            have hSp24 := sq_region_split_head24 (n := Fs.length) (rem := P.length - Fs.length)
              (by omega) (by omega) (by framecalc using hmJ : (region (facsPtr + _) _ ⋆ _) mJ)
            obtain ⟨w0, w1, w2, hmC3⟩ := sq_region24_to_cells3
              (by framecalc using hSp24 :
                (region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) 24 ⋆ _) mJ)
            have hnfAddr : facsPtr + nfac * (24 : BitVec 64) =
                facsPtr + BitVec.ofNat 64 (24 * Fs.length) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl,
                BitVec.toNat_ofNat, hnfEq]; omega
            obtain ⟨hst1, hmS1⟩ := store_cell64 cbPtr (by framecalc using hmC3 :
              (cell64 (facsPtr + _) w0 ⋆ _) mJ)
            generalize hmS1_eq :
              storeMem mJ i64 (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) cbPtr =
              mS1 at hmS1
            have hldL1 := (q_sq_poly_info (m := mS1) (by framecalc using hmS1 :
              (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mS1)).2.2.2
            obtain ⟨hst2, hmS2⟩ := store_cell64 (BitVec.ofNat 64 Fk.length) (m := mS1)
              (by framecalc using hmS1 : (cell64 (facsPtr + _ + 8#64) w1 ⋆ _) mS1)
            generalize hmS2_eq :
              storeMem mS1 i64 (facsPtr + BitVec.ofNat 64 (24 * Fs.length) + 8#64)
              (BitVec.ofNat 64 Fk.length) = mS2 at hmS2
            have hldL2 := (q_sq_poly_info (m := mS2) (by framecalc using hmS2 :
              (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mS2)).2.2.2
            obtain ⟨hst3, hmS3⟩ := store_cell64 (BitVec.ofNat 64 Fk.length) (m := mS2)
              (by framecalc using hmS2 : (cell64 (facsPtr + _ + 16#64) w2 ⋆ _) mS2)
            generalize hmS3_eq :
              storeMem mS2 i64 (facsPtr + BitVec.ofNat 64 (24 * Fs.length) + 16#64)
              (BitVec.ofNat 64 Fk.length) = mS3 at hmS3
            have h8eq : (8 : BitVec 64) = 8#64 := rfl
            have h16eq : (16 : BitVec 64) = 16#64 := rfl
            refine ⟨by rw [hnfAddr]; exact hst1,
              BitVec.ofNat 64 Fk.length, by rw [hnfAddr, hmS1_eq]; exact hldL1,
              by rw [hnfAddr, hmS1_eq, h8eq]; exact hst2,
              BitVec.ofNat 64 Fk.length, by rw [hnfAddr, hmS1_eq, h8eq, hmS2_eq]; exact hldL2,
              by rw [hnfAddr, hmS1_eq, h8eq, hmS2_eq, h16eq]; exact hst3, ?_⟩
            rw [hnfAddr, hmS1_eq, h8eq, hmS2_eq, h16eq, hmS3_eq]
            have hPk := sq_pack_fac hFkNorm hwsL (by omega) hwsDenAll (m := mS3)
              (by framecalc using hmS3)
            have hApp := sep_mono (P' := FacsArrayAt stFP facsPtr (Fs ++ [Fk])
              (fun k => dFs k ∨ (inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) 24 k ∨
                inRange cbPtr (8 * Fk.length) k))) (fun _ h => facsArrayAt_append h)
              (by framecalc using hPk :
                ((FacsArrayAt stFP facsPtr Fs dFs ⋆
                  WithDom (FmpzPolyAtCap stFP (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
                    Fk Fk.length) _) ⋆ _) mS3)
            have hfkS := withDom_mono_pred (P' := FmpzPolySlotCap fkPtr P.length)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hApp :
                (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mS3)
            have hctx3 := qqbarCtxPtrs_pack (m := mS3) hcap58 hscrPos hscrFit
              (by framecalc using hfkS)
            have hnf1 : (nfac + 1#64).toNat = Fs.length + 1 := by
              rw [BitVec.toNat_add, hnfEq, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hJ (nfac + 1#64, ()) mS3 ⟨arL.bump (8 * Fk.length), Fs ++ [Fk], _, hwfCb, hbfL,
              hcpL, by simp [ArenaState.bump]; omega, by simp [hnf1], by simp; omega,
              fun i hi => by
                simp only [List.length_append, List.length_singleton] at hi
                by_cases hlt : i < Fs.length
                · rw [List.getElem_append_left hlt]; exact hFsProps i hlt
                · have hie : i = Fs.length := by omega
                  subst hie
                  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem_singleton]
                  exact ⟨hFkNe, hFkNorm, fun w hw => hWimp w ((hStepRoots w).mpr (Or.inl hw))⟩,
              by rcases hCovRoot with hWrt | ⟨i, hi, hFirt⟩
                 · rcases (hStepRoots z0).mp hWrt with hFkr | hYr
                   · refine Or.inr ⟨Fs.length, by simp, ?_⟩; simpa using hFkr
                   · exact Or.inl hYr
                 · refine Or.inr ⟨i, by simp; omega, ?_⟩
                   rw [List.getElem_append_left hi]; exact hFirt,
              by simpa [List.length_append] using sq_cov_cb_bump hwfArL hbfL hcpL htpL hcbEq
                   hwfCb (by omega) hPlenLt hcovL,
              by simp only [List.length_append, List.length_singleton]; framecalc using hctx3⟩
        · exact hJ 0#64 mCb ⟨ws0, hws0L, Nat.zero_le _, fun _ hi _ _ => by simp at hi,
            by framecalc using hmCbA⟩
  · have hFkPos : 1 ≤ Fk.length := List.length_pos_iff.mpr hFkNe
    have hFkLe1 : Fk.length ≤ 1 := by
      rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hfkLe1; omega
    have hFkNoRt : evalZPolyC Fk z0 ≠ (0, 0) := fun hrt => by
      have := sq_nonconst_of_root hFkNorm hFkNe hrt; omega
    have hfkS := withDom_mono_pred (P' := FmpzPolySlotCap fkPtr P.length)
      (fun _ h => fmpzPolyAtCap_to_slotCap h)
      (by framecalc using hctxFP : (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mFP)
    exact hJ (nfac, ()) mFP ⟨arL, Fs, dFs, hwfArL, hbfL, hcpL, htpL, hnfEq, by omega, hFsProps,
      by rcases hCovRoot with hWrt | hEx
         · rcases (hStepRoots z0).mp hWrt with hFkr | hYr
           · exact absurd hFkr hFkNoRt
           · exact Or.inl hYr
         · exact Or.inr hEx, hcovL, by framecalc using hfkS⟩

@[expose] def SqFailInv (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr : BitVec 64)
    (scrCap allocOut pAlloc : Nat) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
    (dOut dP' : BitVec 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop := fun mF =>
  ∃ (stF : PoolState) (arF : ArenaState) (dFrame : BitVec 64 → Prop),
    stF.Wf ∧ st.Extends stF ∧ arF.Wf ∧
    arF.bufPtr = ar.bufPtr ∧ arF.cap = ar.cap ∧ ar.top ≤ arF.top ∧
    (∀ k, (dFrame k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k) ∧
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
     MemDom dFrame ⋆ MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP' ⋆ (SqOutRest outPtr pPtr allocOut dOut) ⋆
     AcbSlot zPtr ⋆ R) mF

theorem sq_alloc_fail_inv {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr
    dpPtr gPtr radPtr wPtr yPtr fkPtr facsPtr : BitVec 64}
    {scrCap allocOut pAlloc : Nat} {st : PoolState} {ar ar7 : ArenaState} {P : FmpzPoly}
    {dOut dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFacs0 : BitVec 64 → Prop} {vz : AcbVal}
    {R : Mem 64 → Prop} {m7 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hwfSt : st.Wf) (hwfAr7 : ar7.Wf) (hBuf7 : ar7.bufPtr = ar.bufPtr) (hCap7 : ar7.cap = ar.cap)
    (hTop7 : ar.top ≤ ar7.top) (hPlenLt : P.length < 2 ^ 58)
    (hcov7' : ∀ k, ((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFacs0 k) ∨
      ar7.retired k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar7.top - ar.top) k)
    (hm7 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar7 ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      MemDom ar.retired ⋆ SqOptZp dpPtr P.length dDp0 ⋆ SqOptZp gPtr P.length dG0 ⋆
      SqOptZp radPtr P.length dRad0 ⋆ SqOptZp wPtr P.length dW0 ⋆ SqOptZp yPtr P.length dY0 ⋆
      SqOptZp fkPtr P.length dFk0 ⋆ SqOptReg facsPtr (24 * P.length) dFacs0 ⋆
      WithDom (FmpzPolyAtCap st pPtr P pAlloc) dP' ⋆ SqOutRest outPtr pPtr allocOut dOut ⋆
      AcbAt st zPtr vz ⋆ R) m7) :
    SqFailInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr scrCap allocOut pAlloc
      st ar P dOut dP' R m7 := by
  let d6 : BitVec 64 → Prop :=
    fun k => ((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k
  have h1 := sqOptZp_to_memDom (by framecalc using hm7 : (SqOptZp dpPtr _ dDp0 ⋆ _) m7)
  have h2 := sqOptZp_to_memDom (by framecalc using h1 : (SqOptZp gPtr _ dG0 ⋆ _) m7)
  have h3 := sqOptZp_to_memDom (by framecalc using h2 : (SqOptZp radPtr _ dRad0 ⋆ _) m7)
  have h4 := sqOptZp_to_memDom (by framecalc using h3 : (SqOptZp wPtr _ dW0 ⋆ _) m7)
  have h5 := sqOptZp_to_memDom (by framecalc using h4 : (SqOptZp yPtr _ dY0 ⋆ _) m7)
  have h6 := sqOptZp_to_memDom (by framecalc using h5 : (SqOptZp fkPtr _ dFk0 ⋆ _) m7)
  have h7 := sqOptReg_to_memDom (by omega)
    (by framecalc using h6 : (SqOptReg facsPtr (24 * P.length) dFacs0 ⋆ _) m7)
  have dm6 := sq_memDom_merge6 (by framecalc using h7 :
    (MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆ _) m7)
  have dm7 := q_factor_memDom_merge (by framecalc using dm6 : (MemDom d6 ⋆ MemDom dFacs0 ⋆ _) m7)
  have hz := q_acbAt_to_slot_sep (by framecalc using dm7 : (AcbAt st zPtr vz ⋆ _) m7)
  have hctx := q_factor_qqbarCtx_of_polyCtx (m := m7) hcap58 hscrPos hscrFit
    (by framecalc using hz)
  exact ⟨st, ar7, _, hwfSt, PoolState.Extends.refl st, hwfAr7, hBuf7, hCap7, hTop7, hcov7',
    by framecalc using hctx⟩

theorem sq_musser_fail_inv {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr
    facsPtr : BitVec 64} {scrCap allocOut pAlloc : Nat} {st stF : PoolState}
    {ar arF : ArenaState} {P : FmpzPoly} {Fs : List FmpzPoly}
    {dOut dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mF : Mem 64}
    (hPlenLt : P.length < 2 ^ 58) (hwfF : stF.Wf) (hExtF : st.Extends stF) (hwfArF : arF.Wf)
    (hbf : arF.bufPtr = ar.bufPtr) (hcp : arF.cap = ar.cap) (htp : ar.top ≤ arF.top)
    (hle : Fs.length ≤ P.length)
    (hcv : ∀ k, (((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs k) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k) ∨
      arF.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k)
    (hmF : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
      MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆
      FacsArrayAt stF facsPtr Fs dFs ⋆
      region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap stF pPtr P pAlloc) dP' ⋆
      SqOutRest outPtr pPtr allocOut dOut ⋆ AcbSlot zPtr ⋆ R) mF) :
    SqFailInv ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr scrCap allocOut pAlloc
      st ar P dOut dP' R mF := by
  let d6 : BitVec 64 → Prop :=
    fun k => ((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k
  have dm6 := sq_memDom_merge6 (by framecalc using hmF :
    (MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆ _) mF)
  have dft := sq_merge_facs_tail_memDom (by omega) hle (by framecalc using dm6 :
    (FacsArrayAt stF facsPtr Fs dFs ⋆ region (facsPtr + _) _ ⋆ _) mF)
  have dAll := q_factor_memDom_merge (by framecalc using dft : (MemDom d6 ⋆ MemDom _ ⋆ _) mF)
  have hsw := sep_mono (P' := MemDom (fun k => (d6 k ∨ dFs k) ∨
    inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k))
    (fun _ h k => by rw [h k]; dsimp only; exact or_assoc.symm)
    (by framecalc using dAll :
      (MemDom (fun k => d6 k ∨ (dFs k ∨ inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
        (24 * (P.length - Fs.length)) k)) ⋆ _) mF)
  exact ⟨stF, arF, _, hwfF, hExtF, hwfArF, hbf, hcp, htp, hcv, by framecalc using hsw⟩

@[expose] def SqMusserInv (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr
    yPtr fkPtr facsPtr outPtr : BitVec 64) (scrCap allocOut pAlloc : Nat) (st : PoolState)
    (ar : ArenaState) (P Rad : FmpzPoly) (vz : AcbVal) (z0 : CComplex)
    (dOut dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 : BitVec 64 → Prop) (R : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop := fun mu nfac mL =>
  ∃ (stL : PoolState) (arL : ArenaState) (WL GL : FmpzPoly) (Fs : List FmpzPoly)
    (dFs : BitVec 64 → Prop),
    stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧
    arL.bufPtr = ar.bufPtr ∧ arL.cap = ar.cap ∧ ar.top ≤ arL.top ∧
    nfac.toNat = Fs.length ∧ Fs.length + WL.length ≤ Rad.length ∧
    WL ≠ [] ∧ zPolyIsNormal WL ∧ GL ≠ [] ∧ zPolyIsNormal GL ∧
    GL.length ≤ P.length ∧ GL.length + WL.length ≤ mu ∧
    (∀ w : CComplex, evalZPolyC WL w = (0, 0) → evalZPolyC P w = (0, 0)) ∧
    (∀ i (hi : i < Fs.length), (Fs[i]'hi) ≠ [] ∧ zPolyIsNormal (Fs[i]'hi) ∧
      (∀ w : CComplex, evalZPolyC (Fs[i]'hi) w = (0, 0) → evalZPolyC P w = (0, 0))) ∧
    (evalZPolyC WL z0 = (0, 0) ∨
      ∃ i, ∃ hi : i < Fs.length, evalZPolyC (Fs[i]'hi) z0 = (0, 0)) ∧
    (∀ k, (((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs k) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k) ∨
      arL.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arL.top - ar.top) k) ∧
    SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
      facsPtr scrCap pAlloc P.length stL arL P Rad WL GL Fs vz dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs
      ar.retired (SqOutRest outPtr pPtr allocOut dOut) R mL

@[expose] def SqMusserBrk (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr
    yPtr fkPtr facsPtr outPtr : BitVec 64) (scrCap allocOut pAlloc : Nat) (st : PoolState)
    (ar : ArenaState) (P Rad : FmpzPoly) (vz : AcbVal) (z0 : CComplex)
    (dOut dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 : BitVec 64 → Prop) (R : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop := fun nfac mB =>
  ∃ (stB : PoolState) (arB : ArenaState) (WL GL : FmpzPoly) (Fs : List FmpzPoly)
    (dFs : BitVec 64 → Prop),
    stB.Wf ∧ st.Extends stB ∧ arB.Wf ∧
    arB.bufPtr = ar.bufPtr ∧ arB.cap = ar.cap ∧ ar.top ≤ arB.top ∧
    nfac.toNat = Fs.length ∧ 1 ≤ Fs.length ∧ Fs.length + 1 ≤ Rad.length ∧
    (∀ i (hi : i < Fs.length), (Fs[i]'hi) ≠ [] ∧ zPolyIsNormal (Fs[i]'hi) ∧
      (∀ w : CComplex, evalZPolyC (Fs[i]'hi) w = (0, 0) → evalZPolyC P w = (0, 0))) ∧
    (∃ i, ∃ hi : i < Fs.length, evalZPolyC (Fs[i]'hi) z0 = (0, 0)) ∧
    (∀ k, (((((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFs k) ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k) ∨
      arB.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k) ∧
    SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr yPtr fkPtr
      facsPtr scrCap pAlloc P.length stB arB P Rad WL GL Fs vz dP' dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs
      ar.retired (SqOutRest outPtr pPtr allocOut dOut) R mB

theorem sq_unpack_alloc_slots {dpPtr gPtr radPtr wPtr yPtr fkPtr facsPtr : BitVec 64}
    {P : FmpzPoly} {dDp0 dG0 dRad0 dW0 dY0 dFk0 dFacs0 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m7 : Mem 64} (hdpNz : dpPtr ≠ 0) (hgNz : gPtr ≠ 0) (hradNz : radPtr ≠ 0) (hwNz : wPtr ≠ 0)
    (hyNz : yPtr ≠ 0) (hfkNz : fkPtr ≠ 0) (hfacsNz : facsPtr ≠ 0)
    (hm7 : (SqOptZp dpPtr P.length dDp0 ⋆ SqOptZp gPtr P.length dG0 ⋆
      SqOptZp radPtr P.length dRad0 ⋆ SqOptZp wPtr P.length dW0 ⋆ SqOptZp yPtr P.length dY0 ⋆
      SqOptZp fkPtr P.length dFk0 ⋆ SqOptReg facsPtr (24 * P.length) dFacs0 ⋆ R) m7) :
    dFacs0 = inRange facsPtr (24 * P.length) ∧
    (WithDom (FmpzPolySlotCap dpPtr P.length) dDp0 ⋆
      WithDom (FmpzPolySlotCap gPtr P.length) dG0 ⋆
      WithDom (FmpzPolySlotCap radPtr P.length) dRad0 ⋆
      WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆
      WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆
      WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
      region facsPtr (24 * P.length) ⋆ R) m7 := by
  obtain ⟨_, wsDp, hwsDpL, hm7a⟩ :=
    sqOptZp_unpack_ne hdpNz (by framecalc using hm7 : (SqOptZp dpPtr _ dDp0 ⋆ _) m7)
  obtain ⟨_, wsG, hwsGL, hm7b⟩ :=
    sqOptZp_unpack_ne hgNz (by framecalc using hm7a : (SqOptZp gPtr _ dG0 ⋆ _) m7)
  obtain ⟨_, wsRad, hwsRadL, hm7c⟩ :=
    sqOptZp_unpack_ne hradNz (by framecalc using hm7b : (SqOptZp radPtr _ dRad0 ⋆ _) m7)
  obtain ⟨_, wsW, hwsWL, hm7d⟩ :=
    sqOptZp_unpack_ne hwNz (by framecalc using hm7c : (SqOptZp wPtr _ dW0 ⋆ _) m7)
  obtain ⟨_, wsY, hwsYL, hm7e⟩ :=
    sqOptZp_unpack_ne hyNz (by framecalc using hm7d : (SqOptZp yPtr _ dY0 ⋆ _) m7)
  obtain ⟨_, wsFk, hwsFkL, hm7f⟩ :=
    sqOptZp_unpack_ne hfkNz (by framecalc using hm7e : (SqOptZp fkPtr _ dFk0 ⋆ _) m7)
  obtain ⟨hdFacsEq, hm7g⟩ :=
    sqOptReg_unpack_ne hfacsNz (by framecalc using hm7f : (SqOptReg facsPtr _ dFacs0 ⋆ _) m7)
  have hs1 := q_factor_fmpzPolyBufAt_to_slotCap (by framecalc using hm7g :
    (WithDom (FmpzPolyBufAt dpPtr 0 wsDp) dDp0 ⋆ _) m7)
  have hs2 := q_factor_fmpzPolyBufAt_to_slotCap (by framecalc using hs1 :
    (WithDom (FmpzPolyBufAt gPtr 0 wsG) dG0 ⋆ _) m7)
  have hs3 := q_factor_fmpzPolyBufAt_to_slotCap (by framecalc using hs2 :
    (WithDom (FmpzPolyBufAt radPtr 0 wsRad) dRad0 ⋆ _) m7)
  have hs4 := q_factor_fmpzPolyBufAt_to_slotCap (by framecalc using hs3 :
    (WithDom (FmpzPolyBufAt wPtr 0 wsW) dW0 ⋆ _) m7)
  have hs5 := q_factor_fmpzPolyBufAt_to_slotCap (by framecalc using hs4 :
    (WithDom (FmpzPolyBufAt yPtr 0 wsY) dY0 ⋆ _) m7)
  have hs6 := q_factor_fmpzPolyBufAt_to_slotCap (by framecalc using hs5 :
    (WithDom (FmpzPolyBufAt fkPtr 0 wsFk) dFk0 ⋆ _) m7)
  rw [hwsDpL, hwsGL, hwsRadL, hwsWL, hwsYL, hwsFkL] at hs6
  exact ⟨hdFacsEq, by framecalc using hs6⟩

theorem sq_g_le1_commit_prep {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr outPtr
    gPtr radPtr wPtr yPtr fkPtr facsPtr : BitVec 64}
    {scrCap allocOut allocP : Nat} {st3 : PoolState} {ar7 : ArenaState} {P G : FmpzPoly}
    {vz : AcbVal} {dOut dP dDp0 dG0 dRad0 dW0 dY0 dFk0 dFacs0 dRet : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m10 : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hPlenLt : P.length < 2 ^ 58)
    (hdFacsEq : dFacs0 = inRange facsPtr (24 * P.length))
    (hm10 : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st3 ar7 ⋆ cell64 ctx polyPtr ⋆
      cell64 (ctx + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ MemDom dRet ⋆
      MemDom dDp0 ⋆ WithDom (FmpzPolyAtCap st3 gPtr G P.length) dG0 ⋆
      WithDom (FmpzPolySlotCap radPtr P.length) dRad0 ⋆
      WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆
      WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆
      WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆
      region facsPtr (24 * P.length) ⋆
      WithDom (FmpzPolyAtCap st3 pPtr P (if outPtr = pPtr then allocOut else allocP))
        (if outPtr = pPtr then dOut else dP) ⋆
      SqOutRest outPtr pPtr allocOut dOut ⋆ AcbAt st3 zPtr vz ⋆ R) m10) :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar7 scrPtr scrCap ⋆
      MemDom (fun k => (((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k) ∨ dFacs0 k) ⋆
      MemDom dRet ⋆
      FmpzPolyUnaryCapPre st3 outPtr pPtr P allocOut allocP dOut dP ⋆
      AcbAt st3 zPtr vz ⋆ R) m10 := by
  let d6 : BitVec 64 → Prop :=
    fun k => ((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k
  have hctx := q_factor_qqbarCtx_of_polyCtx (m := m10) hcap58 hscrPos hscrFit
    (by framecalc using hm10)
  have d2 := q_factor_fmpzPolyAtCap_to_memDom
    (by framecalc using hctx : (WithDom (FmpzPolyAtCap st3 gPtr G P.length) dG0 ⋆ _) m10)
  have d3 := q_factor_fmpzPolySlotCap_to_memDom
    (by framecalc using d2 : (WithDom (FmpzPolySlotCap radPtr P.length) dRad0 ⋆ _) m10)
  have d4 := q_factor_fmpzPolySlotCap_to_memDom
    (by framecalc using d3 : (WithDom (FmpzPolySlotCap wPtr P.length) dW0 ⋆ _) m10)
  have d5 := q_factor_fmpzPolySlotCap_to_memDom
    (by framecalc using d4 : (WithDom (FmpzPolySlotCap yPtr P.length) dY0 ⋆ _) m10)
  have d6m := q_factor_fmpzPolySlotCap_to_memDom
    (by framecalc using d5 : (WithDom (FmpzPolySlotCap fkPtr P.length) dFk0 ⋆ _) m10)
  have d7 := sep_mono (P' := MemDom dFacs0)
    (fun _ h => by rw [hdFacsEq]; exact region_to_memDom (by omega) h)
    (by framecalc using d6m : (region facsPtr (24 * P.length) ⋆ _) m10)
  have dm6 := sq_memDom_merge6 (by framecalc using d7 :
    (MemDom dDp0 ⋆ MemDom dG0 ⋆ MemDom dRad0 ⋆ MemDom dW0 ⋆ MemDom dY0 ⋆ MemDom dFk0 ⋆ _) m10)
  have dm7 := q_factor_memDom_merge
    (by framecalc using dm6 : (MemDom d6 ⋆ MemDom dFacs0 ⋆ _) m10)
  have hPre := sq_outRest_repack (by framecalc using dm7 :
    (WithDom (FmpzPolyAtCap st3 pPtr P (if outPtr = pPtr then allocOut else allocP))
      (if outPtr = pPtr then dOut else dP) ⋆
      (SqOutRest outPtr pPtr allocOut dOut) ⋆ _) m10)
  framecalc using hPre

end

end LeanQbe.T.Examples.Flint.Proofs
