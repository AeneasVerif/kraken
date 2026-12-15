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

private theorem sq_facs_to_memDom_sep {st : PoolState} {p : BitVec 64} {Fs : List FmpzPoly}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FacsArrayAt st p Fs d ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (fun _ h => facsArrayAt_to_memDom h) hm

private theorem sq_region_to_memDom_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) : (MemDom (inRange p n) ⋆ R) m :=
  sep_mono (fun _ h => region_to_memDom hn h) hm

private theorem sq_reg24_to_memDom {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : n < 2 ^ 58) (hd : d = inRange p (24 * n))
    (hm : (region p (24 * n) ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (fun _ h => by rw [hd]; exact region_to_memDom (by omega) h) hm

private theorem sq_region_to_array64_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hn : 8 * n ≤ 2 ^ 64) (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hReg, hR⟩ := sep_iff.mp hm
  obtain ⟨ws, hl, ha⟩ := region_to_array64 n hn hReg
  exact ⟨ws, hl, sep_iff.mpr ⟨m1, m2, hu, hd, ha, hR⟩⟩

private theorem sq_withDom_at_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {al : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P al) d ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p al) d ⋆ R) m :=
  withDom_mono_pred (fun _ h => fmpzPolyAtCap_to_slotCap h) hm

private theorem sq_facs_tail_memDom_assoc {d6 dFs dTail : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MemDom (fun k => d6 k ∨ (dFs k ∨ dTail k)) ⋆ R) m) :
    (MemDom (fun k => (d6 k ∨ dFs k) ∨ dTail k) ⋆ R) m :=
  sep_mono (fun _ h k => by rw [h k]; exact or_assoc.symm) hm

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
  have hne : dstPtr ≠ pPtr := sq_slot_at_ne (m := m) (fperm% hm)
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, P, allocD, allocP, dD, dP, R, hwf, hwfAr,
    by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; exact fperm% hm,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' m' hwf' hExt' (fperm% hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (fperm% hm')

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
  obtain ⟨h1, h2, h3, hBin⟩ := q_factor_binCapPre_disj (fperm% hm :
    (WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
     WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ _) m)
  refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocD, allocA, allocB, dD, dA, dB, R, hwf, hwfAr,
    fperm% hBin,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1G G hG hm' => ?_, fun h0G hm' => ?_⟩⟩
  · subst h1G; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' G m' hwf' hExt' hG (fperm% hm')
  · subst h0G; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (fperm% hm')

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
  have hPLe : P.length ≤ allocP := (q_sq_poly_info (fperm% hm :
    (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)).2.1
  refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, P, allocP, allocP, dP, dP, R, hwf, hwfAr,
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; exact fperm% hm,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [↓reduceIte] at hm'
    have hnr := hNoRe hPLe; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' m' hwf' hExt' (fperm% hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [↓reduceIte] at hm'
    have hnr := hNoRe hPLe; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (fperm% hm')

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
  obtain ⟨h1, h2, h3, hBin⟩ := q_factor_binCapPre_disj (fperm% hm :
    (WithDom (FmpzPolySlotCap dstPtr allocD) dD ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
     WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ _) m)
  refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocD, allocA, allocB, dD, dA, dB, R, hwf, hwfAr,
    fperm% hBin,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1D Qp hBne hMul hm' => ?_, fun h0D hm' => ?_⟩⟩
  · subst h1D; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' Qp m' hwf' hExt' hBne hMul (fperm% hm')
  · subst h0D; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (fperm% hm')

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
    by unfold FmpzPolyBinCapPre; simp only [↓reduceIte, hne]; exact fperm% hm,
    fun rc st' ar' alloc' d' m' _ hwf' hExt' _ _ _ hNoRe =>
      ⟨fun h1D Qp hBne hMul hm' => ?_, fun h0D hm' => ?_⟩⟩
  · subst h1D; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [↓reduceIte, hne] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk st' Qp m' hwf' hExt' hBne hMul (fperm% hm')
  · subst h0D; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [↓reduceIte, hne] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail st' m' hwf' hExt' (fperm% hm')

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
  have hne : dstPtr ≠ srcPtr := sq_slot_at_ne (m := m) (fperm% hm)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, allocD, allocA, dD, dA, R, hwf, hwfAr,
    by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; exact fperm% hm,
    fun rc ar' alloc' d' m' _ _ _ _ hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hOk m' (fperm% hm')
  · subst h0; unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'
    simp only [hne, ↓reduceIte] at hm'
    have hnr := hNoRe hfit; rw [hnr.1, hnr.2.1, hnr.2.2] at hm'
    exact hFail m' (fperm% hm')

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
  fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExt, facsArrayAt_mono hExt] at hm
  exact fperm% [SqLoopMem] hm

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
    (fperm% hm : (FacsArrayAt st facsPtr Fs dFs ⋆ _) m)
  have hTailLe : 24 * (PLen - Fs.length) ≤ 2 ^ 64 := by omega
  let d6 : BitVec 64 → Prop := fun k => ((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k
  fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
    sq_memDom_merge6 (d1 := dDp) (d2 := dG) (d3 := dRad) (d4 := dW) (d5 := dY) (d6 := dFk),
    sq_facs_to_memDom_sep (d := dPre),
    sq_facs_to_memDom_sep (d := dSuf),
    sq_region_to_memDom_sep (p := facsPtr + BitVec.ofNat 64 (24 * Fs.length)) hTailLe,
    q_factor_memDom_merge (d1 := d6) (d2 := dPre),
    q_factor_memDom_merge (d2 := dSuf),
    q_factor_memDom_merge (d2 := inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
      (24 * (PLen - Fs.length))),
    sq_outRest_repack (outPtr := outPtr) (pPtr := pPtr)] at hmSp
  exact ⟨dK, _, sq_cov_fac_idx_split hcov hdFs, fperm% hmSp⟩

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
  have h24Lt : 24 * PLen < 2 ^ 64 := by omega
  fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
    q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
    sq_merge_facs_tail_memDom h24Lt hFsLe,
    q_factor_memDom_merge (d1 := dDp) (d2 := dG),
    q_factor_memDom_merge (d2 := dW), q_factor_memDom_merge (d2 := dY),
    q_factor_memDom_merge (d2 := dFk),
    q_factor_memDom_merge (d2 := fun k => dFs k ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (PLen - Fs.length)) k),
    sq_outRest_repack (outPtr := outPtr) (pPtr := pPtr)] at hm
  have hcov' : ∀ k, (((((((dDp k ∨ dG k) ∨ dRad k) ∨ dW k) ∨ dY k) ∨ dFk k) ∨
      (dFs k ∨ inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length))
        (24 * (PLen - Fs.length)) k)) ∨ arB.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arB.top - ar.top) k := fun k => by
    rw [← hcov k]; constructor
    · rintro ((h6 | (hF | hT)) | hR); exact Or.inl (Or.inl (Or.inl h6))
      exact Or.inl (Or.inl (Or.inr hF)); exact Or.inl (Or.inr hT); exact Or.inr hR
    · rintro (((h6 | hF) | hT) | hR); exact Or.inl (Or.inl h6)
      exact Or.inl (Or.inr (Or.inl hF)); exact Or.inl (Or.inr (Or.inr hT)); exact Or.inr hR
  exact ⟨_, sq_cov_rad_split hcov', fperm% hm⟩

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
    (fperm% hm : (FacsArrayAt st facsPtr Fs dFs ⋆ _) m)
  fsep_apply [qqbarCtxPtrs_to_arbCtx] at hmSp
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, st, Fs[kIdx]'hki, (Fs[kIdx]'hki).length, dK,
    vz, _, hwf, by rw [hevEq, haddr]; exact fperm% hmSp,
    fun rcE stE vEv mE _ hwfE hExtE => ⟨fun h1E hEvCn hmE => ?_, fun h0E hmE => ?_⟩⟩
  · subst h1E; rw [hevEq, haddr] at hmE
    fsep_apply! [q_factor_qqbarCtx_of_arbCtx, facsArrayAt_mono hExtE,
      q_fmpzPolyAtCap_withDom_mono hExtE] at hmE
    fsep_apply [facsArrayAt_join_at hki hdFs] at hmE
    exact hOk stE vEv mE hwfE hExtE hEvCn (fperm% [SqLoopMem] hmE)
  · subst h0E; rw [hevEq, haddr] at hmE
    fsep_apply! [q_factor_qqbarCtx_of_arbCtx, facsArrayAt_mono hExtE,
      q_fmpzPolyAtCap_withDom_mono hExtE] at hmE
    fsep_apply [facsArrayAt_join_at hki hdFs] at hmE
    exact hFail stE mE hwfE hExtE (fperm% [SqLoopMem] hmE)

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
  fsep_apply [qqbarCtxPtrs_to_arbCtx] at hm
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, st, Rad, PLen, dRad, vz, z0, _, hwf,
    hRadNe, hRadRt, hCn, hUn, fperm% hm,
    fun rcR stR vzR mR _ hwfR hExtR => ⟨fun h1R hCnR hUnR hmR => ?_, fun h0R hmR => ?_⟩⟩
  · subst h1R
    fsep_apply! [q_factor_qqbarCtx_of_arbCtx, q_fmpzPolyAtCap_withDom_mono hExtR,
      facsArrayAt_mono hExtR] at hmR
    exact hOk stR vzR mR hwfR hExtR hCnR hUnR (fperm% [SqLoopMem] hmR)
  · subst h0R; simp only [hRad3, ↓reduceIte] at hmR
    fsep_apply! [q_factor_qqbarCtx_of_arbCtx, q_fmpzPolyAtCap_withDom_mono hExtR,
      facsArrayAt_mono hExtR] at hmR
    exact hFail stR mR hwfR hExtR (fperm% [SqLoopMem] hmR)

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
  refine sq_call_divex_disj_wp hDivex hwf hwfAr7 (fperm% hm) (by split <;> omega)
    (fun st4 Rad0 m11 hwf4 hExt4 _ hMulRad hm11 => ?_)
    (fun st4 m11 hwf4 hExt4 hm11 => ?_)
  · dsimp only; fguard_ok (fun h => absurd h (by decide))
    have hR0n := (q_sq_poly_info (fperm% hm11 :
      (WithDom (FmpzPolyAtCap st4 radPtr Rad0 P.length) dRad0 ⋆ _) m11)).1
    refine sq_call_prim_wp hPrimPart hwf4 hwfAr7 (fperm% hm11)
      (fun st5 m12 hwf5 hExt5 hm12 => ?_) (fun st5 m12 hwf5 hExt5 hm12 => ?_)
    · dsimp only; fguard_ok (fun h => absurd h (by decide))
      have hExt45 := PoolState.Extends.trans hExt4 hExt5
      let Rad := zPolyPrimitivePart Rad0
      obtain ⟨hGne, hGnorm, hGlenLe, hRadNe, hRadNorm, hRadLenLe, hRadRootIff⟩ :=
        sq_rad_root_iff hPnorm hPne hG0 hR0n hMulRad
      refine sq_call_set_wp hSet hwf5 hwfAr7 (fperm% [FlintPolyCtxPtrs] hm12) hRadLenLe
        (fun m13 hm13 => ?_) (fun m13 hm13 => ?_)
      · dsimp only; fguard_ok (fun h => absurd h (by decide))
        fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExt5, q_acbAt_mono hExt45,
          qqbarCtxPtrs_pack (ctx := ctx) (poly := polyPtr) (arb := arbPtr)
            hcap58 hscrPos hscrFit] at hm13
        exact hOk st5 Rad m13 hwf5 hExt45 hGne hGnorm hGlenLe hRadNe hRadNorm hRadLenLe
          hRadRootIff (fperm% hm13)
      · dsimp only; fguard_split _, _ =>
          fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
            q_factor_fmpzPolySlotCap_to_memDom (p := wPtr),
            q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
            q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
            sq_reg24_to_memDom hPlenLt hdFacsEq,
            q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExt5,
            sq_memDom_merge6 (d1 := dDp0) (d2 := dG0) (d3 := dRad0) (d4 := dW0) (d5 := dY0)
              (d6 := dFk0),
            q_factor_memDom_merge (d2 := dFacs0), q_acbAt_to_slot_sep,
            qqbarCtxPtrs_pack (ctx := ctx) (poly := polyPtr) (arb := arbPtr)
              hcap58 hscrPos hscrFit] at hm13
          exact hFail st5 m13 hwf5 hExt45 (fperm% hm13)
    · dsimp only; fguard_split _, _ =>
        fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
          q_factor_fmpzPolySlotCap_to_memDom (p := radPtr),
          q_factor_fmpzPolySlotCap_to_memDom (p := wPtr),
          q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
          q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
          sq_reg24_to_memDom hPlenLt hdFacsEq,
          q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExt5,
          sq_memDom_merge6 (d1 := dDp0) (d2 := dG0) (d3 := dRad0) (d4 := dW0) (d5 := dY0)
            (d6 := dFk0),
          q_factor_memDom_merge (d2 := dFacs0), q_acbAt_to_slot_sep,
          q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hm12
        exact hFail st5 m12 hwf5 (PoolState.Extends.trans hExt4 hExt5) (fperm% hm12)
  · dsimp only; fguard_split _, _ =>
      fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := radPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := wPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
        sq_reg24_to_memDom hPlenLt hdFacsEq,
        sq_memDom_merge6 (d1 := dDp0) (d2 := dG0) (d3 := dRad0) (d4 := dW0) (d5 := dY0)
          (d6 := dFk0),
        q_factor_memDom_merge (d2 := dFacs0), q_acbAt_to_slot_sep,
        q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hm11
      exact hFail st4 m11 hwf4 hExt4 (fperm% hm11)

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
  obtain ⟨_, _, _, huL⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL arL scrPtr scrCap ⋆ _) mL)
  refine sq_call_gcd_wp hGcd hwfL hwfArL (fperm% [FlintPolyCtxPtrs] huL)
    (by split <;> (try split) <;> omega) (fun stY Y0 mY hwfY hExtY hY0 hmY => ?_)
    (fun stY mY hwfY hExtY hmY => ?_)
  · dsimp only; fguard_ok (fun h => absurd h (by decide))
    refine sq_call_prim_wp hPrimPart hwfY hwfArL (fperm% hmY)
      (fun stYP mYP hwfYP hExtYP hmYP => ?_) (fun stYP mYP hwfYP hExtYP hmYP => ?_)
    · dsimp only; fguard_ok (fun h => absurd h (by decide))
      let Y := zPolyPrimitivePart Y0
      have hY1Pos : 1 ≤ Y.length := by
        obtain ⟨Qw, hQw⟩ := hY0.2.2.1; rw [← hWnorm] at hQw
        have hY0ne : Y0 ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hQw; exact hWne hQw
        exact List.length_pos_iff.mpr (sq_prim_len hY0.1 hY0ne).1
      fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := wPtr) hExtYP] at hmYP
      have hW1 : 1 ≤ WL.length := List.length_pos_iff.mpr hWne
      refine sq_call_divex_disj_wp hDivex hwfYP hwfArL (fperm% hmYP)
        (by dsimp only [Y] at hY1Pos; split <;> omega)
        (fun stF Fk0 mF hwfF hExtF _ hMulFk hmF => ?_)
        (fun stF mF hwfF hExtF hmF => ?_)
      · dsimp only; fguard_ok (fun h => absurd h (by decide))
        have hFk0n := (q_sq_poly_info (fperm% hmF :
          (WithDom (FmpzPolyAtCap stF fkPtr Fk0 P.length) dFk0 ⋆ _) mF)).1
        refine sq_call_prim_wp hPrimPart hwfF hwfArL (fperm% hmF)
          (fun stFP mFP hwfFP hExtFP hmFP => ?_) (fun stFP mFP hwfFP hExtFP hmFP => ?_)
        · dsimp only; fguard_ok (fun h => absurd h (by decide))
          have hExtY_FP := PoolState.Extends.trans hExtYP (PoolState.Extends.trans hExtF hExtFP)
          have hExtL_FP := PoolState.Extends.trans hExtY hExtY_FP
          let Fk := zPolyPrimitivePart Fk0
          obtain ⟨hYne, hYnorm, hYlenW, hFkNe, hFkNorm, hFkLenW, hSumLen, hStepRoots⟩ :=
            sq_musser_step_math hWnorm hWne hY0 hFk0n hMulFk
          fsep_apply! [q_fmpzPolyAtCap_withDom_mono (p := gPtr) hExtY_FP,
            q_fmpzPolyAtCap_withDom_mono (p := wPtr) hExtFP,
            q_fmpzPolyAtCap_withDom_mono (p := yPtr) hExtFP,
            q_fmpzPolyAtCap_withDom_mono hExtL_FP, facsArrayAt_mono hExtL_FP,
            q_acbAt_mono hExtL_FP, q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmFP
          have hneGY : gPtr ≠ yPtr := fun hEq => by
            subst hEq
            have hmNE := hmFP
            fsep_apply [withDom_elim (P := FmpzPolyAtCap stFP gPtr GL P.length),
              withDom_elim (P := FmpzPolyAtCap stFP gPtr Y P.length)] at hmNE
            obtain ⟨c1, _, _, _, _, _, _, _, h3⟩ :=
              fmpzPolyAtCap_unpack (fperm% hmNE : (FmpzPolyAtCap stFP gPtr GL P.length ⋆ _) mFP)
            obtain ⟨c2, _, _, _, _, _, _, _, h4⟩ :=
              fmpzPolyAtCap_unpack (fperm% h3 : (FmpzPolyAtCap stFP gPtr Y P.length ⋆ _) mFP)
            exact cell64_sep_ne (fperm% h4 : (cell64 gPtr c1 ⋆ cell64 gPtr c2 ⋆ _) mFP) rfl
          exact hOk stFP Y Fk mFP hwfFP hExtL_FP hYne hYnorm hYlenW hFkNe hFkNorm hFkLenW
            hSumLen hStepRoots hneGY (fperm% hmFP)
        · dsimp only; fguard_split _, _ =>
            have hExtL_FP :=
              PoolState.Extends.trans hExtY
                (PoolState.Extends.trans hExtYP (PoolState.Extends.trans hExtF hExtFP))
            fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
              q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
              q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
              q_factor_fmpzPolyAtCap_to_memDom (p := yPtr),
              q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
              q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExtL_FP,
              facsArrayAt_mono hExtL_FP, q_acbAt_to_slot_sep,
              q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmFP
            exact hFail stFP mFP hwfFP hExtL_FP (fperm% hmFP)
      · dsimp only; fguard_split _, _ =>
          have hExtL_F := PoolState.Extends.trans hExtY (PoolState.Extends.trans hExtYP hExtF)
          fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := yPtr),
            q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
            q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExtL_F,
            facsArrayAt_mono hExtL_F, q_acbAt_to_slot_sep,
            q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmF
          exact hFail stF mF hwfF hExtL_F (fperm% hmF)
    · dsimp only; fguard_split _, _ =>
        have hExtL_YP := PoolState.Extends.trans hExtY hExtYP
        fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
          q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
          q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
          q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
          q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
          q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExtL_YP,
          facsArrayAt_mono hExtL_YP, q_acbAt_to_slot_sep,
          q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmYP
        exact hFail stYP mYP hwfYP hExtL_YP (fperm% hmYP)
  · dsimp only; fguard_split _, _ =>
      fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
        q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
        q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
        q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExtY,
        facsArrayAt_mono hExtY, q_acbAt_to_slot_sep,
        q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmY
      exact hFail stY mY hwfY hExtY (fperm% hmY)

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
  fsep_apply [sq_withDom_at_to_slot (p := wPtr)] at hmA
  obtain ⟨_, _, _, huA⟩ := qqbarCtxPtrs_unpack (fperm% hmA :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arA scrPtr scrCap ⋆ _) mA)
  refine sq_call_set_wp hSet hwfFP hwfArA (fperm% huA) hYleP
    (fun mS hmS => ?_) (fun mS hmS => ?_)
  · dsimp only; fguard_ok (fun h => absurd h (by decide))
    have hInfoY := q_sq_poly_info (fperm% hmS :
      (WithDom (FmpzPolyAtCap stFP wPtr Y P.length) dW0 ⋆ _) mS)
    have hYLt64 : Y.length < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt hInfoY.2.1 hPlenLt) (by decide)
    fsteps_straight; refine wp_load_of hInfoY.2.2.2 ?_
    fguard => hyGt1 hyLe1
    · have hY1 : 1 < Y.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hYLt64] at hyGt1; exact hyGt1
      have hG1pos : 1 ≤ GL.length := List.length_pos_iff.mpr hGneL
      refine sq_call_divex_inplace_wp hDivex hwfFP hwfArA hneGY
        (fperm% [FlintPolyCtxPtrs] hmS) (by split <;> omega)
        (fun stDg Gn0 mDg hwfDg hExtDg _ hMulG hmDg => ?_)
        (fun stDg mDg hwfDg hExtDg hmDg => ?_)
      · dsimp only; fguard_ok (fun h => absurd h (by decide))
        have hGn0n := (q_sq_poly_info (fperm% hmDg :
          (WithDom (FmpzPolyAtCap stDg gPtr Gn0 P.length) dG0 ⋆ _) mDg)).1
        refine sq_call_prim_wp hPrimPart hwfDg hwfArA (fperm% hmDg)
          (fun stGp mGp hwfGp hExtGp hmGp => ?_) (fun stGp mGp hwfGp hExtGp hmGp => ?_)
        · dsimp only; fguard_ok (fun h => absurd h (by decide))
          have hExtFP_Gp := PoolState.Extends.trans hExtDg hExtGp
          let Gn := zPolyPrimitivePart Gn0
          obtain ⟨hGn0Ne, hGn0Len⟩ := sq_div_len hYnorm hGn0n hGneL hYne hMulG
          obtain ⟨hGnNe, hGnNorm, hGnLenEq⟩ := sq_prim_len hGn0n hGn0Ne
          have hGnLt : Gn.length < GL.length := by dsimp only [Gn] at hGnLenEq ⊢; omega
          fsep_apply! [sq_withDom_at_to_slot (p := yPtr), q_acbAt_mono hExtFP_Gp,
            q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit,
            q_fmpzPolyAtCap_withDom_mono hExtFP_Gp, facsArrayAt_mono hExtFP_Gp] at hmGp
          exact hBackOk stGp Gn mGp hwfGp hExtFP_Gp hGnNe hGnNorm (by omega) (by omega)
            (fperm% [SqLoopMem] hmGp)
        · dsimp only; fguard_split _, _ =>
            have hExtFP_Gp := PoolState.Extends.trans hExtDg hExtGp
            fsep_apply [q_factor_fmpzPolySlotCap_to_memDom (p := gPtr),
              q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
              q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
              q_factor_fmpzPolyAtCap_to_memDom (p := yPtr),
              q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
              q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExtFP_Gp,
              facsArrayAt_mono hExtFP_Gp, q_acbAt_to_slot_sep,
              q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmGp
            exact hFail stGp mGp hwfGp hExtFP_Gp (fperm% hmGp)
      · dsimp only; fguard_split _, _ =>
          fsep_apply [q_factor_fmpzPolySlotCap_to_memDom (p := gPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
            q_factor_fmpzPolyAtCap_to_memDom (p := yPtr),
            q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
            q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExtDg,
            facsArrayAt_mono hExtDg, q_acbAt_to_slot_sep,
            q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hmDg
          exact hFail stDg mDg hwfDg hExtDg (fperm% hmDg)
    · have hYle1 : Y.length ≤ 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hYLt64] at hyLe1; exact hyLe1
      fsep_apply [sq_withDom_at_to_slot (p := yPtr),
        qqbarCtxPtrs_pack (ctx := ctx) (poly := polyPtr) (arb := arbPtr)
          hcap58 hscrPos hscrFit] at hmS
      exact hBackOk stFP GL mS hwfFP (PoolState.Extends.refl stFP) hGneL hGnormL hGlenL (by omega)
        (fperm% [SqLoopMem] hmS)
  · dsimp only; fguard_split _, _ =>
      fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
        q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := wPtr),
        q_factor_fmpzPolyAtCap_to_memDom (p := yPtr),
        q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
        q_acbAt_to_slot_sep,
        qqbarCtxPtrs_pack (ctx := ctx) (poly := polyPtr) (arb := arbPtr)
          hcap58 hscrPos hscrFit] at hmS
      exact hFail stFP mS hwfFP (PoolState.Extends.refl stFP) (fperm% hmS)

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
  fsteps_straight
  refine sq_call_eval_fac_wp hEval hwfK hki hevEq haddr hmK
    (fun stE vEv mEv hwfE hExtE hEvCn hmEv => ?_) (fun stE mEv hwfE hExtE hmEv => ?_)
  · dsimp only; fguard_ok (fun h => absurd h (by decide))
    have hEvDrop := q_acbAt_to_slot_sep (fperm% hmEv : (AcbAt stE scrPtr vEv ⋆ _) mEv)
    have huEv := (qqbarCtxPtrs_unpack (fperm% [SqLoopMem] hmEv :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stE arB (scrPtr + 80#64) (scrCap - 80) ⋆
        _) mEv)).2.2.2
    fjoin_vars (inv := fun hc' hi' mJ => mJ = mEv ∧ hc'.toNat ≤ k.toNat + 1 ∧
      (evOk = 1#64 → hc' = 0#64 → ∀ i (_ : i < k.toNat + 1) (hFs : i < Fs.length),
        evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)) ∧
      (evOk = 1#64 → hc' = 1#64 → hi'.toNat < k.toNat + 1 ∧
        ∀ i (_ : i < k.toNat + 1) (hFs : i < Fs.length), i ≠ hi'.toNat →
          evalZPolyC (Fs[i]'hFs) z0 ≠ (0, 0)))
    · rintro ⟨rfl, hhc'Le, h0', h1'⟩
      exact hNext stE hc' hi' _ hwfE hExtE hhc'Le h0' h1' (fperm% hEvDrop)
    · refine wp_load_of (loadVal_cell64 (a := arbPtr) (fperm% huEv)) ?_
      refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
      refine ⟨stE, vEv, _, hwfE, by rw [hevEq]; exact fperm% huEv, fun rc0 _ h0z => ?_⟩
      dsimp only; fguard => hczNz hczZ
      · fsteps_straight
        have hhc1t : (hitC + 1#64).toNat = hitC.toNat + 1 := by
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
      · fsteps_straight
        have hNotRt : evalZPolyC (Fs[k.toNat]'hki) z0 ≠ (0, 0) :=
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
  · dsimp only; fguard_split _, _ => exact hBrkFail stE mEv hwfE hExtE hmEv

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
  fsep_apply [sq_memDom_merge6 (d1 := dDp) (d2 := dG) (d3 := dRad) (d4 := dW) (d5 := dY)
      (d6 := dFk),
    q_factor_memDom_merge (d2 := dFacs),
    q_fmpzPolyAtCap_withDom_mono (p := pPtr) hExt,
    q_acbAt_to_slot_sep,
    q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hm
  exact fperm% hm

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
  fsep_apply [q_factor_fmpzPolySlotCap_to_memDom (p := gPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := radPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := wPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
    sq_reg24_to_memDom hPlenLt hdFacsEq,
    sq_memDom_merge6 (d1 := dDp) (d2 := dG) (d3 := dRad) (d4 := dW) (d5 := dY) (d6 := dFk),
    q_factor_memDom_merge (d2 := dFacs),
    q_acbAt_to_slot_sep,
    q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hm
  exact fperm% hm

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
  unfold SqLoopMem at hmW; fsteps_straight
  obtain ⟨hok1, hok2, hmR⟩ := q_factor_qqbarCtx_restore_scr (m := mW)
    hcap58 hscrPos hscrFit hleU (fperm% hmW)
  have hLmR : SqLoopMem ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr gPtr radPtr wPtr
      yPtr fkPtr facsPtr scrCap (if outPtr = pPtr then allocOut else allocP) P.length stW arB P
      Rad WL GL Fs vzW (if outPtr = pPtr then dOut else dP) dDp0 dG0 dRad0 dW0 dY0 dFk0 dFs
      ar.retired (SqOutRest outPtr pPtr allocOut dOut) R
      (storeMem (storeMem mW i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap)) := fperm% [SqLoopMem] hmR
  refine ⟨hok1, ?_⟩; dsimp only [Arg.val, Prod.fst]; fsteps_straight
  refine ⟨hok2, ?_⟩; dsimp only [Arg.val, Prod.fst]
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
      hQ (fperm% hmS)
  · fguard => hwinLt hwinGe
    · fsteps_straight
      have hwi : win.toNat < Fs.length := by rw [← hnfEq]; exact hwinLt
      have haddr : facsPtr + win * 24#64 = facsPtr + BitVec.ofNat 64 (24 * win.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      obtain ⟨dK, dRest, hcvK, hmCK⟩ := sq_commit_fac_idx_prep hPlenLt hFsLt hwi hcovB hLmR
      have hFP := hFsProps win.toNat hwi
      exact hJ (facsPtr + win * 24#64) _ ⟨Fs[win.toNat]'hwi, (Fs[win.toNat]'hwi).length,
        dK, dRest, hFP.1, hWinRt hwi hwi, hFP.2.2, hcvK, by rw [haddr]; exact hmCK⟩
    · fsteps_straight
      obtain ⟨dRest, hcvR, hmCR⟩ := sq_commit_rad_prep hPlenLt hFsLt hcovB hLmR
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
      fguard => hprOk hprDone
      · fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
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
                · dsimp only; fguard_ok (fun h => absurd h (by decide)); fsteps_straight
                  have hpr4k : prec.toNat ≤ 4096 := hprOk
                  have hpr2 : (prec * 2#64).toNat = 2 * prec.toNat := by
                    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  exact hBack (32768 - 2 * prec.toNat) (prec * 2#64, ()) mR (by omega)
                    ⟨stR, vzR, hwfR, PoolState.Extends.trans hExtK hExtR,
                      by rw [hpr2]; omega, by rw [hpr2]; omega, by rw [hpr2]; omega,
                      hCnR, hUnR, hmR⟩
                · dsimp only; fguard_split _, _ =>
                    exact hBrk (nfac, prec, ()) mR ⟨stR, vzP, hwfR,
                      PoolState.Extends.trans hExtK hExtR, hCnP, hUnP,
                      fun hlt => by rw [hnfEq] at hlt; omega, hmR⟩)
              (fun _ hJref => by
                fguard => heoNz heoZ
                · fguard => hhc1 hhcNe1
                  · fsteps_straight
                    obtain ⟨_, hoth⟩ := hHit1 (hEO01.resolve_left heoNz) hhc1
                    exact hBrk (hitI, prec, ()) mK ⟨stK, vzP, hwfK, hExtK, hCnP, hUnP,
                      fun _ hlt => sq_excl_root_at hFsRoot hoth hlt, hmK⟩
                  · fsteps_straight; exact hJref () mK rfl
                · fsteps_straight; exact hJref () mK rfl))
          (fun _ _ muK ⟨hitC, hitI, k, ⟨⟩⟩ mK hBrkK hBackK hInvK => by
            dsimp only at hInvK ⊢
            rcases hInvK with ⟨stK, hwfK, hExtK, hkLe, hmuK, hhcLe, hhc0, hhc1, hmK⟩
            fguard => hkLt hkGe
            · have hki : k.toNat < Fs.length := by rw [← hnfEq]; exact hkLt
              have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine sq_k_loop_step_wp (evOk := 1#64) hEval hAcbCon0 hwfK hki (by omega)
                hevEq hhcLe hCnP (fun _ => hhc0) (fun _ => hhc1) hmK
                (fun stE hc' hi' mEv hwfE hExtE hhc'Le h0' h1' hmEv => ?_)
                (fun stE mEv hwfE hExtE hmEv => ?_)
              · fsteps_straight
                refine hBackK (Fs.length - (k.toNat + 1)) (hc', hi', k + 1#64, ()) mEv
                  (by omega) ?_
                dsimp only
                exact ⟨stE, hwfE, PoolState.Extends.trans hExtK hExtE,
                  by rw [hk1]; omega, by rw [hk1]; omega, by rw [hk1]; exact hhc'Le,
                  by rw [hk1]; exact h0' rfl, by rw [hk1]; exact h1' rfl, hmEv⟩
              · fsteps_straight
                refine hBrkK (hitC, hitI, 0#64, k, ()) mEv ?_
                dsimp only
                exact ⟨stE, hwfE, PoolState.Extends.trans hExtK hExtE, Or.inl rfl,
                  fun h => absurd h (by decide), hmEv⟩
            · fsteps_straight
              have hkEq : k.toNat = Fs.length := by
                have : Fs.length ≤ k.toNat := by rw [← hnfEq]; exact hkGe
                omega
              refine hBrkK (hitC, hitI, 1#64, k, ()) mK ?_
              dsimp only
              exact ⟨stK, hwfK, hExtK, Or.inr rfl,
                fun _ h1 => by
                  obtain ⟨hlt, hoth⟩ := hhc1 h1
                  exact ⟨by omega, fun i hi hne => hoth i (by omega) hi hne⟩, hmK⟩)
          (fun _ _ _ hLK => by
            fsteps_straight
            exact hLK Fs.length (0#64, 0#64, 0#64, ()) mP
              ⟨stP, hwfP, hExtP, by simp, by simp, by simp,
                fun _ _ hi _ => by simp at hi, fun h => absurd h (by decide), hmP⟩)
      · fsteps_straight
        exact hBrk (nfac, prec, ()) mP ⟨stP, vzP, hwfP, hExtP, hCnP, hUnP,
          fun hlt => by rw [hnfEq] at hlt; omega, hmP⟩)
    (fun _ _ _ hLP => by
      fsteps_straight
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
  have hldFkL := (q_sq_poly_info (fperm% hctxFP :
    (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mFP)).2.2.2
  fsteps_straight; refine wp_load_of hldFkL ?_
  fguard => hfkGt1 hfkLe1
  · have hFk1 : 1 < Fk.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hfkGt1; exact hfkGt1
    have h8Fk : (BitVec.ofNat 64 Fk.length * (8 : BitVec 64)).toNat = 8 * Fk.length := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h8Al : (((if (BitVec.ofNat 64 Fk.length * (8 : BitVec 64)).toNat = 0 then 8
        else (BitVec.ofNat 64 Fk.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 = 8 * Fk.length :=
      by rw [h8Fk]; split <;> omega
    obtain ⟨_, _, _, huFP⟩ := qqbarCtxPtrs_unpack (fperm% hctxFP :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stFP arL scrPtr scrCap ⋆ _) mFP)
    fsteps_straight; refine wp_load_of hldFkL ?_; fsteps_straight
    refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨arL, _, hwfArL, fperm% huFP, fun cbPtr mCb hcbRes => ?_⟩
    dsimp only; fguard => hcbZ hcbNz
    · rcases hcbRes with ⟨_, hmCb⟩ | ⟨_, hne, _⟩
      · fsep_apply [q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
          q_factor_fmpzPolyAtCap_to_memDom (p := radPtr),
          q_factor_fmpzPolyAtCap_to_memDom (p := wPtr),
          q_factor_fmpzPolyAtCap_to_memDom (p := yPtr),
          q_factor_fmpzPolyAtCap_to_memDom (p := fkPtr),
          q_acbAt_to_slot_sep,
          qqbarCtxPtrs_pack (ctx := ctx) (poly := polyPtr) (arb := arbPtr)
            hcap58 hscrPos hscrFit] at hmCb
        fsteps_straight; exact hFailOom mCb (fperm% hmCb)
      · exact absurd hcbZ hne
    · rcases hcbRes with ⟨h0, _⟩ | ⟨hcbEq, _, _, hwfCb, _, hmCb⟩
      · exact absurd h0 hcbNz
      · rw [h8Al] at hwfCb hmCb
        let PushH (ws : List (BitVec 64)) : Mem 64 → Prop :=
          array64 cbPtr ws ⋆ FlintArenaAt arenaPtr (arL.bump (8 * Fk.length)) ⋆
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
          WithDom (FmpzPolyAtCap stFP pPtr P pAlloc) dP' ⋆ OutRest ⋆ AcbAt stFP zPtr vz ⋆ R
        obtain ⟨ws0, hws0L, hmCbA⟩ := sq_region_to_array64_sep (n := Fk.length) (by omega)
          (fperm% hmCb : (region cbPtr (8 * Fk.length) ⋆ _) mCb)
        fwhile_vars (μ := fun j => Fk.length - j.toNat)
          (inv := fun j mJ => ∃ ws : List (BitVec 64),
            ws.length = Fk.length ∧ j.toNat ≤ Fk.length ∧
            (∀ i (_ : i < j.toNat) (hws : i < ws.length) (hFk : i < Fk.length),
              BigInt.Denotes stFP (ws[i]'hws) (Fk[i]'hFk)) ∧ PushH ws mJ)
        · rintro ⟨ws, hwsL, hjLe, hwsDen, hmJ⟩
          dsimp only [PushH] at hmJ
          obtain ⟨fkC', hsFk', _, hhsL', _, _, hdenFk', hldC', hldL', hldE'⟩ :=
            sq_poly_reads_all (fperm% hmJ :
              (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mJ)
          fsteps_straight; refine wp_load_of hldL' ?_
          fguard => hjLt hjGe
          · have hji : j.toNat < Fk.length := by
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hjLt
            have hj8 : j * (8 : BitVec 64) = BitVec.ofNat 64 (8 * j.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
                BitVec.toNat_ofNat]; omega
            have hdenJ : BigInt.Denotes stFP (hsFk'[j.toNat]'(by omega)) (Fk[j.toNat]'hji) :=
              sq_biList_getElem hdenFk' j.toNat (by omega)
            fsteps_straight; refine wp_load_of hldC' ?_; fsteps_straight
            refine wp_load_of (by rw [hj8]; exact hldE' j.toNat (by omega)) ?_
            obtain ⟨hst, hmJ'⟩ := store_array64 (i := j.toNat) (hsFk'[j.toNat]'(by omega))
              (by omega : j.toNat < ws.length) (fperm% hmJ : (array64 cbPtr ws ⋆ _) mJ)
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨by rw [hj8]; exact hst, ?_⟩; dsimp only [Arg.val, Prod.fst]; fsteps_straight
            rw [hj8]
            exact hBack (j + 1#64) _ (by rw [hj1]; omega)
              ⟨ws.set j.toNat (hsFk'[j.toNat]'(by omega)), by simp [hwsL], by rw [hj1]; omega,
                fun i hi hws hFk => by
                  rw [hj1] at hi; by_cases hij : i = j.toNat
                  · subst hij; simpa using hdenJ
                  · rw [List.getElem_set_ne (by omega)]
                    exact hwsDen i (by omega) (by omega) hFk,
                fperm% [PushH] hmJ'⟩
          · have hjEq : j.toNat = Fk.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hjGe; omega
            have hwsDenAll :=
              sq_biList_of_forall hwsL (fun i hi => hwsDen i (by omega) hi (by omega))
            have hSp24 := sq_region_split_head24 (n := Fs.length) (rem := P.length - Fs.length)
              (by omega) (by omega) (fperm% hmJ : (region (facsPtr + _) _ ⋆ _) mJ)
            obtain ⟨w0, w1, w2, hmC3⟩ := sq_region24_to_cells3 (fperm% hSp24 :
              (region (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) 24 ⋆ _) mJ)
            have hnfAddr : facsPtr + nfac * (24 : BitVec 64) =
                facsPtr + BitVec.ofNat 64 (24 * Fs.length) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl,
                BitVec.toNat_ofNat, hnfEq]; omega
            obtain ⟨hst1, hmS1⟩ := store_cell64 cbPtr (fperm% hmC3 :
              (cell64 (facsPtr + _) w0 ⋆ _) mJ)
            generalize hmS1_eq :
              storeMem mJ i64 (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) cbPtr = mS1 at hmS1
            have hldL1 := (q_sq_poly_info (m := mS1) (fperm% hmS1 :
              (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mS1)).2.2.2
            obtain ⟨hst2, hmS2⟩ := store_cell64 (BitVec.ofNat 64 Fk.length) (m := mS1)
              (fperm% hmS1 : (cell64 (facsPtr + _ + 8#64) w1 ⋆ _) mS1)
            generalize hmS2_eq :
              storeMem mS1 i64 (facsPtr + BitVec.ofNat 64 (24 * Fs.length) + 8#64)
              (BitVec.ofNat 64 Fk.length) = mS2 at hmS2
            have hldL2 := (q_sq_poly_info (m := mS2) (fperm% hmS2 :
              (WithDom (FmpzPolyAtCap stFP fkPtr Fk P.length) dFk0 ⋆ _) mS2)).2.2.2
            obtain ⟨hst3, hmS3⟩ := store_cell64 (BitVec.ofNat 64 Fk.length) (m := mS2)
              (fperm% hmS2 : (cell64 (facsPtr + _ + 16#64) w2 ⋆ _) mS2)
            generalize hmS3_eq :
              storeMem mS2 i64 (facsPtr + BitVec.ofNat 64 (24 * Fs.length) + 16#64)
              (BitVec.ofNat 64 Fk.length) = mS3 at hmS3
            have h8eq : (8 : BitVec 64) = 8#64 := rfl
            have h16eq : (16 : BitVec 64) = 16#64 := rfl
            fsteps_straight
            refine ⟨by rw [hnfAddr]; exact hst1, ?_⟩; dsimp only [Arg.val, Prod.fst]
            rw [hnfAddr, hmS1_eq]; fsteps_straight
            refine wp_load_of hldL1 ?_; fsteps_straight
            refine ⟨by rw [hnfAddr, h8eq]; exact hst2, ?_⟩; dsimp only [Arg.val, Prod.fst]
            rw [hnfAddr, h8eq, hmS2_eq]; fsteps_straight
            refine wp_load_of hldL2 ?_; fsteps_straight
            refine ⟨by rw [hnfAddr, h16eq]; exact hst3, ?_⟩; dsimp only [Arg.val, Prod.fst]
            rw [hnfAddr, h16eq, hmS3_eq]; fsteps_straight
            have hFk58 : Fk.length < 2 ^ 58 := by omega
            have hPk := sq_pack_fac hFkNorm hwsL hFk58 hwsDenAll (m := mS3) (fperm% hmS3)
            fsep_apply [facsArrayAt_append, sq_withDom_at_to_slot (p := fkPtr),
              qqbarCtxPtrs_pack (ctx := ctx) (poly := polyPtr) (arb := arbPtr)
                hcap58 hscrPos hscrFit] at hPk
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
              by simp only [List.length_append, List.length_singleton]; exact fperm% hPk⟩
        · fsteps_straight
          exact hJ 0#64 mCb ⟨ws0, hws0L, Nat.zero_le _, fun _ hi _ _ => by simp at hi,
            fperm% [PushH] hmCbA⟩
  · fsteps_straight
    have hFkPos : 1 ≤ Fk.length := List.length_pos_iff.mpr hFkNe
    have hFkLe1 : Fk.length ≤ 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hfkLe1; exact hfkLe1
    have hFkNoRt : evalZPolyC Fk z0 ≠ (0, 0) := fun hrt => by
      have := sq_nonconst_of_root hFkNorm hFkNe hrt; omega
    fsep_apply [sq_withDom_at_to_slot (p := fkPtr)] at hctxFP
    exact hJ (nfac, ()) mFP ⟨arL, Fs, dFs, hwfArL, hbfL, hcpL, htpL, hnfEq, by omega, hFsProps,
      by rcases hCovRoot with hWrt | hEx
         · rcases (hStepRoots z0).mp hWrt with hFkr | hYr
           · exact absurd hFkr hFkNoRt
           · exact Or.inl hYr
         · exact Or.inr hEx, hcovL, fperm% hctxFP⟩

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
  have h24Le : 24 * P.length ≤ 2 ^ 64 := by omega
  fsep_apply! [sqOptZp_to_memDom, sqOptReg_to_memDom h24Le] at hm7
  fsep_apply [sq_memDom_merge6 (d1 := dDp0) (d2 := dG0) (d3 := dRad0) (d4 := dW0) (d5 := dY0)
      (d6 := dFk0),
    q_factor_memDom_merge (d2 := dFacs0), q_acbAt_to_slot_sep,
    q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit] at hm7
  exact ⟨st, ar7, _, hwfSt, PoolState.Extends.refl st, hwfAr7, hBuf7, hCap7, hTop7, hcov7',
    fperm% hm7⟩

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
  have h24Lt : 24 * P.length < 2 ^ 64 := by omega
  let d6 : BitVec 64 → Prop :=
    fun k => ((((dDp0 k ∨ dG0 k) ∨ dRad0 k) ∨ dW0 k) ∨ dY0 k) ∨ dFk0 k
  fsep_apply [sq_memDom_merge6 (d1 := dDp0) (d2 := dG0) (d3 := dRad0) (d4 := dW0) (d5 := dY0)
      (d6 := dFk0),
    sq_merge_facs_tail_memDom h24Lt hle,
    q_factor_memDom_merge (d1 := d6) (d2 := fun k => dFs k ∨
      inRange (facsPtr + BitVec.ofNat 64 (24 * Fs.length)) (24 * (P.length - Fs.length)) k),
    sq_facs_tail_memDom_assoc] at hmF
  exact ⟨stF, arF, _, hwfF, hExtF, hwfArF, hbf, hcp, htp, hcv, fperm% hmF⟩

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
    sqOptZp_unpack_ne hdpNz (fperm% hm7 : (SqOptZp dpPtr _ dDp0 ⋆ _) m7)
  obtain ⟨_, wsG, hwsGL, hm7b⟩ :=
    sqOptZp_unpack_ne hgNz (fperm% hm7a : (SqOptZp gPtr _ dG0 ⋆ _) m7)
  obtain ⟨_, wsRad, hwsRadL, hm7c⟩ :=
    sqOptZp_unpack_ne hradNz (fperm% hm7b : (SqOptZp radPtr _ dRad0 ⋆ _) m7)
  obtain ⟨_, wsW, hwsWL, hm7d⟩ :=
    sqOptZp_unpack_ne hwNz (fperm% hm7c : (SqOptZp wPtr _ dW0 ⋆ _) m7)
  obtain ⟨_, wsY, hwsYL, hm7e⟩ :=
    sqOptZp_unpack_ne hyNz (fperm% hm7d : (SqOptZp yPtr _ dY0 ⋆ _) m7)
  obtain ⟨_, wsFk, hwsFkL, hm7f⟩ :=
    sqOptZp_unpack_ne hfkNz (fperm% hm7e : (SqOptZp fkPtr _ dFk0 ⋆ _) m7)
  obtain ⟨hdFacsEq, hm7g⟩ :=
    sqOptReg_unpack_ne hfacsNz (fperm% hm7f : (SqOptReg facsPtr _ dFacs0 ⋆ _) m7)
  fsep_apply! [q_factor_fmpzPolyBufAt_to_slotCap] at hm7g
  rw [hwsDpL, hwsGL, hwsRadL, hwsWL, hwsYL, hwsFkL] at hm7g
  exact ⟨hdFacsEq, fperm% hm7g⟩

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
  fsep_apply [q_factor_qqbarCtx_of_polyCtx hcap58 hscrPos hscrFit,
    q_factor_fmpzPolyAtCap_to_memDom (p := gPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := radPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := wPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := yPtr),
    q_factor_fmpzPolySlotCap_to_memDom (p := fkPtr),
    sq_reg24_to_memDom hPlenLt hdFacsEq,
    sq_memDom_merge6 (d1 := dDp0) (d2 := dG0) (d3 := dRad0) (d4 := dW0) (d5 := dY0) (d6 := dFk0),
    q_factor_memDom_merge (d2 := dFacs0),
    sq_outRest_repack (outPtr := outPtr) (pPtr := pPtr)] at hm10
  exact fperm% hm10

end

end LeanQbe.T.Examples.Flint.Proofs
