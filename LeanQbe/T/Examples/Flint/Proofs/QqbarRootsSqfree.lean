/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# Squarefree Integer Part FrameCalc WP Proof (`Proofs/QqbarRootsSqfree.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 2: `qqbar_fmpq_poly_to_sqfree_z` (primitive squarefree integer part with `ZPolySimpleRoots`).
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
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private Math, Conservation, & Single-Call Wrappers -/

private theorem qs_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

private theorem qs_conserves_merge {ar0 ar1 ar2 : ArenaState} {d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (h12 : ar0.Extends ar1) (h23 : ar1.Extends ar2)
    (hc1 : ar0.Conserves ar1 (fun _ => False) d1)
    (hc2 : ar1.Conserves ar2 (fun _ => False) d2) :
    ar0.Conserves ar2 (fun _ => False) (fun k => d1 k ∨ d2 k) := by
  intro k
  have h1 := hc1 k; have h2 := hc2 k
  have hcap2 : ar2.top < 2 ^ 58 := by have := hwf2.1; have := hwf2.2.1; omega
  have hd : ar0.Delta ar2 k ↔ ar0.Delta ar1 k ∨ ar1.Delta ar2 k := by
    unfold ArenaState.Delta
    have hbuf1 : ar1.bufPtr = ar0.bufPtr := h12.1
    have htop1 : ar0.top ≤ ar1.top := h12.2.2.1
    have htop2 : ar1.top ≤ ar2.top := h23.2.2.1
    rw [hbuf1]
    have hsum : ar2.top - ar0.top = (ar1.top - ar0.top) + (ar2.top - ar1.top) := by omega
    rw [hsum, inRange_add_iff (by omega)]
    have hadd : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (ar1.top - ar0.top) =
        ar0.bufPtr + BitVec.ofNat 64 ar1.top := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hadd]
  grind

private theorem qs_zPoly_const_simple_roots {P : FmpzPoly} (hnorm : zPolyIsNormal P)
    (hlen : P.length = 1) : ZPolySimpleRoots P := by
  intro z hpz _
  cases hPc : P with
  | nil => rw [hPc] at hlen; simp at hlen
  | cons c cs =>
    cases cs with
    | cons _ _ => rw [hPc] at hlen; simp at hlen
    | nil =>
      have hcnz : c ≠ 0 := by
        have hl := zPolyIsNormal_last_ne_zero (hPc ▸ hnorm) (by simp); simpa using hl
      rw [hPc, evalZPolyC_eq_evalZPolyComplex] at hpz
      have hev : evalZPolyComplex [c] z = (CReal.ofRat (c : Rat), 0) := by
        unfold evalZPolyComplex evalComplexPoly; simp
        change CComplex.cAdd (CReal.ofRat (c : Rat), 0) (CComplex.cMul z CComplex.zero) = _
        rw [CComplex.cMul_zero, CComplex.cAdd_zero]
      rw [hev] at hpz
      exact hcnz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp (congrArg Prod.fst hpz)))

private theorem qs_zPolyPrimitivePart_gcd_eq {P1 G D : FmpzPoly}
    (hprim : zPolyIsPrimitive P1) (hG : zPolyIsGcd G P1 D) :
    G ≠ [] ∧ G.length ≤ P1.length ∧ zPolyPrimitivePart G = G := by
  have hPnorm := hprim.1
  have hPne := hprim.2.1
  have hPcont := hprim.2.2.1
  obtain ⟨Q, hQ⟩ := hG.2.2.1
  rw [← hPnorm] at hQ
  have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hQ; exact hPne hQ
  have hQnNe : zPolyNormalise Q ≠ [] := fun h0 => by
    rw [← zPolyMul_normalise_left, h0] at hQ; exact hPne hQ
  have hGlen : G.length ≤ P1.length := by
    have hml := zPolyMul_lead_length (zPolyIsNormal_normalise Q) hG.1 hQnNe hGne
    rw [zPolyMul_normalise_left, ← hQ] at hml
    have : 1 ≤ (zPolyNormalise Q).length := List.length_pos_iff.mpr hQnNe; omega
  have hGlead : 0 < zPolyLead G := by
    rcases hG.2.1 with h0 | hpos; exact absurd h0 hGne; exact hpos
  have hsc := zPolyScale_content_primitivePart G; dsimp only at hsc
  have hnotneg : ¬ zPolyLead G < 0 := by omega
  have hGn : zPolyNormalise G = G := hG.1.symm
  simp only [hnotneg, ↓reduceIte] at hsc; rw [hGn] at hsc
  have hPsc : P1 = zPolyScale (zPolyContent G : Int) (zPolyMul Q (zPolyPrimitivePart G)) := by
    rw [hQ, ← hsc]
    apply zPoly_eq_of_normal_evalC (zPolyIsNormal_mul _ _) (zPolyIsNormal_scale _ _)
    intro z
    rw [evalZPolyComplex_mul, evalZPolyComplex_scale, evalZPolyComplex_scale, evalZPolyComplex_mul]
    grind
  have hcont1 : zPolyContent G = 1 := by
    have hc := congrArg zPolyContent hPsc
    rw [zPolyContent_scale, hPcont] at hc; simp only [Int.natAbs_natCast] at hc
    exact Nat.eq_one_of_mul_eq_one_right hc.symm
  rw [hcont1, show ((1 : Nat) : Int) = 1 from rfl] at hsc
  have hsc1 : zPolyScale 1 (zPolyPrimitivePart G) = zPolyPrimitivePart G := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_scale _ _) (zPolyPrimitivePart_normal G)
    intro i; rw [zPolyScale_getD, Int.one_mul]
  rw [hsc1] at hsc
  exact ⟨hGne, hGlen, hsc⟩

private theorem qs_fmpzPolyRawAtCap_withDom_pack {st : PoolState} {p cPtr : BitVec 64}
    {P : FmpzPoly} {hs tail : List (BitVec 64)} {alloc : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : hs.length = P.length) (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs P)
    (hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpzPolyRawAtCap st p P alloc) d ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, ?_⟩, hm2⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp
    (by framecalc using hm1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) m1)
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 P.length, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * alloc) mArr := by
    have hlenA : (hs ++ tail).length = alloc := by simp [hal]
    simpa [hlenA] using array64_to_region (by simp [hal]; omega) hArr
  intro k
  rw [hdEq k, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
    region_to_memDom (by omega) hAreg k]

private theorem qs_fmpzPoly_ne_of_sep {st : PoolState} {p1 p2 : BitVec 64}
    {P1 : FmpzPoly} {a1 a2 : Nat} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p1 a1) d1 ⋆ WithDom (FmpzPolyAtCap st p2 P1 a2) d2 ⋆ R) m) :
    p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨_, _, _, hBuf⟩ := q_fmpzPolySlotCap_to_bufAt_withDom (by framecalc using hm :
    (WithDom (FmpzPolySlotCap p1 a1) d1 ⋆ (WithDom (FmpzPolyAtCap st p1 P1 a2) d2 ⋆ R)) m)
  obtain ⟨c1, _, _, _, h1⟩ := q_fmpzPolyBufAt_withDom_unpack hBuf
  obtain ⟨c2, _, _, _, _, _, _, _, h2⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st p1 P1 a2) d2 ⋆ _) m))
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p1 c1 ⋆ cell64 p1 c2 ⋆ _) m) rfl

private theorem qs_prim_inplace_call {rs : List Ty} {Γ : Env}
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartFullSpec)
    {ctxPtr poolPtr arenaPtr pPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {alloc : Nat} {dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hle : A.length ≤ alloc)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolyAtCap st pPtr A alloc) dA ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
        WithDom (FmpzPolyAtCap st' pPtr (zPolyPrimitivePart A) alloc) dA ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
        WithDom (FmpzPolySlotCap pPtr alloc) dA ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
      (Arg.var ctxPtr, Arg.var pPtr, Arg.var pPtr, ()) k) m := by
  refine wp_call_spec hPrim (Or.inr ?_); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, alloc, alloc, dA, dA, R, hwf, har,
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dA' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hm')

private theorem qs_deriv_disj_call {rs : List Ty} {Γ : Env}
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    {ctxPtr poolPtr arenaPtr dpPtr outPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {allocDp allocOut : Nat} {dDp dOut : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hle : A.length - 1 ≤ allocDp)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap dpPtr allocDp) dDp ⋆
      WithDom (FmpzPolyAtCap st outPtr A allocOut) dOut ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
        WithDom (FmpzPolyAtCap st' dpPtr (zPolyDeriv A) allocDp) dDp ⋆
        WithDom (FmpzPolyAtCap st' outPtr A allocOut) dOut ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
        MemDom dDp ⋆ WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_derivative"
      (Arg.var ctxPtr, Arg.var dpPtr, Arg.var outPtr, ()) k) m := by
  have hne : dpPtr ≠ outPtr := qs_fmpzPoly_ne_of_sep (by framecalc using hm :
    (WithDom (FmpzPolySlotCap dpPtr allocDp) dDp ⋆
      WithDom (FmpzPolyAtCap st outPtr A allocOut) dOut ⋆ _) m)
  refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, allocDp, allocOut, dDp, dOut, R, hwf, har,
    by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dDp' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    obtain ⟨h1, h2, h3⟩ := hNo hle; rw [h1, h2, h3] at hm'
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
    have h1' :=
      withDom_toMemDom (by
      framecalc using hm' : (WithDom (FmpzPolySlotCap dpPtr allocDp) dDp ⋆ _) m')
    have h2' := sep_mono (P' := WithDom (FmpzPolySlotCap outPtr allocOut) dOut)
      (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
      (by framecalc using h1' : (WithDom (FmpzPolyAtCap st' outPtr A allocOut) dOut ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using h2')

private theorem qs_gcd_disj_call {rs : List Ty} {Γ : Env}
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    {ctxPtr poolPtr arenaPtr gPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {allocG allocA allocB : Nat} {dG dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hAne : A ≠ []) (hle : A.length ≤ allocG)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap gPtr allocG) dG ⋆
      WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G : FmpzPoly, zPolyIsGcd G A B →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
          WithDom (FmpzPolyAtCap st' gPtr G allocG) dG ⋆
          WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆ MemDom dB ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
          MemDom (fun k => dB k ∨ dG k) ⋆ WithDom (FmpzPolySlotCap aPtr allocA) dA ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_gcd"
      (Arg.var ctxPtr, Arg.var gPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have hga : gPtr ≠ aPtr := qs_fmpzPoly_ne_of_sep (by framecalc using hm :
    (WithDom (FmpzPolySlotCap gPtr allocG) dG ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ _) m)
  have hgb : gPtr ≠ bPtr := qs_fmpzPoly_ne_of_sep (by framecalc using hm :
    (WithDom (FmpzPolySlotCap gPtr allocG) dG ⋆ WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ _) m)
  have hab : aPtr ≠ bPtr := by
    intro heq; subst heq
    obtain ⟨c1, _, _, _, _, _, _, _, h1⟩ := fmpzPolyAtCap_unpack
      (withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ _) m))
    obtain ⟨c2, _, _, _, _, _, _, _, h2⟩ := fmpzPolyAtCap_unpack
      (withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st aPtr B allocB) dB ⋆ _) m))
    exact cell64_sep_ne (by framecalc using h2 : (cell64 aPtr c1 ⋆ cell64 aPtr c2 ⋆ _) m) rfl
  have hneed : (if A = [] then B.length else if B = [] then A.length else min A.length B.length) ≤
      allocG := by simp only [hAne, ↓reduceIte]; split <;> omega
  refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocG, allocA, allocB, dG, dA, dB, R, hwf, har,
    by unfold FmpzPolyBinCapPre; simp only [hga, hgb, hab, ↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dG' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl G hG hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hneed
    unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'
    simp only [hga, hgb, hab, ↓reduceIte] at hm'
    have hdB :=
      withDom_toMemDom (by
      framecalc using hm' : (WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl G hG (by framecalc using hdB)
  · rintro rfl hm'
    obtain ⟨h1, h2, h3⟩ := hNo hneed; rw [h1, h2, h3] at hm'
    unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'
    simp only [hga, hgb, hab, ↓reduceIte] at hm'
    have h1' :=
      withDom_toMemDom (by
      framecalc using hm' : (WithDom (FmpzPolyAtCap st' bPtr B allocB) dB ⋆ _) m')
    have h2' :=
      withDom_toMemDom (by framecalc using h1' : (WithDom (FmpzPolySlotCap gPtr allocG) dG ⋆ _) m')
    have h3' := memDom_merge (by framecalc using h2' : (MemDom dB ⋆ MemDom dG ⋆ _) m')
    have h4' := sep_mono (P' := WithDom (FmpzPolySlotCap aPtr allocA) dA)
      (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
      (by framecalc using h3' : (WithDom (FmpzPolyAtCap st' aPtr A allocA) dA ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using h4')

private theorem qs_divexact_inplaceL_call {rs : List Ty} {Γ : Env}
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactFullSpec)
    {ctxPtr poolPtr arenaPtr outPtr gPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {allocOut allocG : Nat} {dOut dG : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hAne : A ≠ []) (hBne : B ≠ []) (hle : A.length ≤ allocOut)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolyAtCap st outPtr A allocOut) dOut ⋆
      WithDom (FmpzPolyAtCap st gPtr B allocG) dG ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Qp : FmpzPoly, zPolyMul Qp B = A →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
          WithDom (FmpzPolyAtCap st' outPtr Qp allocOut) dOut ⋆ MemDom dG ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
          WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ MemDom dG ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
      (Arg.var ctxPtr, Arg.var outPtr, Arg.var outPtr, Arg.var gPtr, ()) k) m := by
  have hog : outPtr ≠ gPtr := by
    intro heq; subst heq
    obtain ⟨c1, _, _, _, _, _, _, _, h1⟩ := fmpzPolyAtCap_unpack
      (withDom_elim (by
        framecalc using hm : (WithDom (FmpzPolyAtCap st outPtr A allocOut) dOut ⋆ _) m))
    obtain ⟨c2, _, _, _, _, _, _, _, h2⟩ := fmpzPolyAtCap_unpack
      (withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st outPtr B allocG) dG ⋆ _) m))
    exact cell64_sep_ne (by framecalc using h2 : (cell64 outPtr c1 ⋆ cell64 outPtr c2 ⋆ _) m) rfl
  have hneed : (if A = [] then 0 else A.length - B.length + 1) ≤ allocOut := by
    simp only [hAne, ↓reduceIte]
    have : 1 ≤ A.length := List.length_pos_iff.mpr hAne
    have : 1 ≤ B.length := List.length_pos_iff.mpr hBne; omega
  refine wp_call_spec hDivex (Or.inr ?_); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, allocOut, allocOut, allocG, dOut, dOut, dG, R, hwf, har,
    by unfold FmpzPolyBinCapPre; simp only [hog, ↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dOut' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl Qp _ hmul hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hneed
    unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm'; simp only [hog, ↓reduceIte] at hm'
    have hG :=
      withDom_toMemDom (by
      framecalc using hm' : (WithDom (FmpzPolyAtCap st' gPtr B allocG) dG ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl Qp hmul (by framecalc using hG)
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hneed
    unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm'; simp only [hog, ↓reduceIte] at hm'
    have hG :=
      withDom_toMemDom (by
      framecalc using hm' : (WithDom (FmpzPolyAtCap st' gPtr B allocG) dG ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hG)

private theorem qs_pack_polyCtx {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; framecalc using hm

private def qsSqfreeGt1Expr {rs : List Ty} (ctxPtr outPtr dp g : BitVec 64)
    (J : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (Arg.var dp, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                 args := (Arg.var g, Arg.imm 0, ()) } fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_derivative"
          (Arg.var ctxPtr, Arg.var dp, Arg.var outPtr, ()) fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_gcd"
             (Arg.var ctxPtr, Arg.var g, Arg.var outPtr, Arg.var dp, ()) fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                       args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
                (Arg.var ctxPtr, Arg.var g, Arg.var g, ()) fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.group (sig := [[i64]])
                  (fun _Js => Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ())) Blocks.nil)
                  fun Js =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var g, Arg.imm 8, ()) } fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                              args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.group (sig := [[i64]])
                      (fun _Js1 => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                        Blocks.nil)
                      fun Js =>
                      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
                        (Arg.var ctxPtr, Arg.var outPtr, Arg.var outPtr, Arg.var g, ()) fun p =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                  args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.call (as := [i64, i64, i64]) (bs := [i64])
                           "fmpz_poly_primitive_part"
                           (Arg.var ctxPtr, Arg.var outPtr, Arg.var outPtr, ()) fun p =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                     args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                         Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                           (Expr.jump Js.fst (Arg.imm 0, ())))
                        (Expr.jump Js.fst (Arg.imm 0, ())))
                    (Expr.jump Js.fst (Arg.imm 1, ())))
                (Expr.jump J (Arg.imm 0, ())))
             (Expr.jump J (Arg.imm 0, ())))
          (Expr.jump J (Arg.imm 0, ())))
       (Expr.jump J (Arg.imm 0, ())))
    (Expr.jump J (Arg.imm 0, ()))

private theorem qs_sqfree_gt1_body_wp {rs : List Ty} {Γ : Env}
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartFullSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactFullSpec)
    {ctxPtr poolPtr arenaPtr outPtr pPtr dp g : BitVec 64}
    {st stP : PoolState} {ar1 arG : ArenaState} {P : FmpqPoly} {P1 : FmpzPoly}
    {ws1 : List (BitVec 64)} {dOut1 dDp0 dG0 : BitVec 64 → Prop}
    {PDp PG R : Mem 64 → Prop} {mG : Mem 64} {Q : Post rs} {X : XPost} {J : Cont [i64]}
    (hwfP : stP.Wf) (harG : arG.Wf) (hExtP : st.Extends stP)
    (hPlenLt : P.length < 2 ^ 54) (hP1lenP : P1.length = P.length)
    (hP1ge2 : 2 ≤ P1.length) (hP1leAlloc : P1.length ≤ ws1.length)
    (hP1prim : zPolyIsNormal P1 ∧ P1 ≠ [] ∧ zPolyContent P1 = 1 ∧ 0 < zPolyLead P1)
    (hP1roots : ∀ z : CComplex, evalZPolyC P1 z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hDpT : dp ≠ 0#64 → PDp = WithDom (FmpzPolySlotCap dp P1.length) dDp0)
    (hDpF : dp = 0#64 → PDp = MemDom dDp0)
    (hGT : g ≠ 0#64 → PG = WithDom (FmpzPolySlotCap g P1.length) dG0)
    (hGF : g = 0#64 → PG = MemDom dG0)
    (hmG : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stP arG ⋆ PDp ⋆ PG ⋆
      MemDom ar1.retired ⋆ WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆
      FmpqPolyAt stP pPtr P ⋆ R) mG)
    (hJ : ∀ ok mJ,
      (∃ stJ : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
        (ok = 1#64 → ∃ Out : FmpzPoly,
          Out ≠ [] ∧ Out.length ≤ P.length ∧ 2 ≤ Out.length ∧
          zPolyContent Out = 1 ∧ 0 < zPolyLead Out ∧ ZPolySimpleRoots Out ∧
          (∀ z : CComplex, evalZPolyC Out z = (0, 0) ↔ evalQPolyC P z = (0, 0)) ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
           MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
           WithDom (FmpzPolyAtCap stJ outPtr Out ws1.length) dOut1 ⋆
           FmpqPolyAt stJ pPtr P ⋆ R) mJ) ∧
        (ok = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
           MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
           WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1 ⋆
           FmpqPolyAt stJ pPtr P ⋆ R) mJ)) → J (ok, ()) mJ) :
    wp Γ Q X (qsSqfreeGt1Expr ctxPtr outPtr dp g J) mG := by
  unfold qsSqfreeGt1Expr
  fbranch hdpNz hdpZ
  · rw [hDpT hdpNz] at hmG
    fbranch hgNz hgZ
    · rw [hGT hgNz] at hmG
      refine qs_deriv_disj_call hDeriv hwfP harG (A := P1) (allocDp := P1.length)
        (by omega) (by framecalc using hmG) (fun r1 st1 m1 _ hwf1 hExtP1 => ⟨?_, ?_⟩)
      · rintro rfl hm1
        have hExt01 := PoolState.Extends.trans hExtP hExtP1
        have hm1' := sep_mono (P' := FmpqPolyAt st1 pPtr P)
          (fun _ h => FmpqPolyAt.mono hExtP1 h)
          (by framecalc using hm1 : (FmpqPolyAt stP pPtr P ⋆ _) m1)
        fbranch hdOk hdFail
        · refine qs_gcd_disj_call hGcd hwf1 harG hP1prim.2.1 (Nat.le_refl _)
            (by framecalc using hm1') (fun r2 st2 m2 _ hwf2 hExt12 => ⟨?_, ?_⟩)
          · rintro rfl G hG hm2
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            have hm2' := sep_mono (P' := FmpqPolyAt st2 pPtr P)
              (fun _ h => FmpqPolyAt.mono hExt12 h)
              (by framecalc using hm2 : (FmpqPolyAt st1 pPtr P ⋆ _) m2)
            obtain ⟨hGne, hGlenLe, hGprimEq⟩ := qs_zPolyPrimitivePart_gcd_eq hP1prim hG
            fbranch hgOk hgFail
            · refine qs_prim_inplace_call hPrim hwf2 harG hGlenLe
                (by framecalc using hm2') (fun r3 st3 m3 _ hwf3 hExt23 => ⟨?_, ?_⟩)
              · rintro rfl hm3
                have hExt03 := PoolState.Extends.trans hExt02 hExt23
                rw [hGprimEq] at hm3
                have hm3a := sep_mono
                  (P' := WithDom (FmpzPolyAtCap st3 outPtr P1 ws1.length) dOut1)
                  (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
                  (by framecalc using hm3 :
                    (WithDom (FmpzPolyAtCap st2 outPtr P1 ws1.length) dOut1 ⋆ _) m3)
                have hm3b := sep_mono (P' := FmpqPolyAt st3 pPtr P)
                  (fun _ h => FmpqPolyAt.mono hExt23 h)
                  (by framecalc using hm3a : (FmpqPolyAt st2 pPtr P ⋆ _) m3)
                fbranch hpGok hpGfail
                · have hJtop := hJ
                  refine wp_join_vars1 (fun ok mJ =>
                    ∃ stJ : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
                      (ok = 1#64 → ∃ Out : FmpzPoly,
                        Out ≠ [] ∧ Out.length ≤ P.length ∧ 2 ≤ Out.length ∧
                        zPolyContent Out = 1 ∧ 0 < zPolyLead Out ∧ ZPolySimpleRoots Out ∧
                        (∀ z : CComplex, evalZPolyC Out z = (0, 0) ↔ evalQPolyC P z = (0, 0)) ∧
                        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                         MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
                         WithDom (FmpzPolyAtCap stJ outPtr Out ws1.length) dOut1 ⋆
                         FmpqPolyAt stJ pPtr P ⋆ R) mJ) ∧
                      (ok = 0#64 →
                        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                         MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
                         WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1 ⋆
                         FmpqPolyAt stJ pPtr P ⋆ R) mJ)) ?_ ?_
                  · intro _ ok mJ hM; wp_unfold; exact hJtop ok mJ hM
                  · intro _ hJ
                    obtain ⟨_, _, _, _, _, _, _, _, hGflat⟩ := fmpzPolyAtCap_unpack
                      (withDom_elim (by framecalc using hm3b :
                        (WithDom (FmpzPolyAtCap st3 g G P1.length) dG0 ⋆ _) m3))
                    have hldGlen : loadVal m3 i64 (g + 8#64) =
                        some (BitVec.ofNat 64 G.length) :=
                      loadVal_cell64 (by framecalc using hGflat)
                    wp_unfold; refine ⟨BitVec.ofNat 64 G.length, hldGlen, ?_⟩
                    fbranch hGgt1 hGle1
                    · have hJmid := hJ
                      refine wp_join_vars1 (fun ok mJ =>
                        ∃ stJ : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
                          (ok = 1#64 → ∃ Out : FmpzPoly,
                            Out ≠ [] ∧ Out.length ≤ P.length ∧ 2 ≤ Out.length ∧
                            zPolyContent Out = 1 ∧ 0 < zPolyLead Out ∧ ZPolySimpleRoots Out ∧
                            (∀ z : CComplex, evalZPolyC Out z = (0, 0) ↔ evalQPolyC P z = (0, 0)) ∧
                            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                             MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
                             WithDom (FmpzPolyAtCap stJ outPtr Out ws1.length) dOut1 ⋆
                             FmpqPolyAt stJ pPtr P ⋆ R) mJ) ∧
                          (ok = 0#64 →
                            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                             MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
                             WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1 ⋆
                             FmpqPolyAt stJ pPtr P ⋆ R) mJ)) ?_ ?_
                      · intro _ ok mJ hM; wp_unfold; exact hJmid ok mJ hM
                      · intro _ hJ
                        refine qs_divexact_inplaceL_call hDivex hwf3 harG
                          (allocOut := ws1.length) hP1prim.2.1 hGne (by omega)
                          (by framecalc using hm3b)
                          (fun r4 st4 m4 _ hwf4 hExt34 => ⟨?_, ?_⟩)
                        · rintro rfl Qp hmul hm4
                          have hExt04 := PoolState.Extends.trans hExt03 hExt34
                          have hm4a := sep_mono (P' := FmpqPolyAt st4 pPtr P)
                            (fun _ h => FmpqPolyAt.mono hExt34 h)
                            (by framecalc using hm4 : (FmpqPolyAt st3 pPtr P ⋆ _) m4)
                          have hm4c := memDom_merge (by framecalc using hm4a :
                            (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) m4)
                          obtain ⟨_, _, _, hQpNorm, _, _, _, _, _⟩ := fmpzPolyAtCap_unpack
                            (withDom_elim (by framecalc using hm4c :
                              (WithDom (FmpzPolyAtCap st4 outPtr Qp ws1.length) dOut1 ⋆ _) m4))
                          have hQpGe2 : 2 ≤ Qp.length :=
                            zPoly_sqfree_length_ge_two hP1prim.1 (by omega) hG hQpNorm hmul
                          have hQpNe : Qp ≠ [] := List.ne_nil_of_length_pos (by omega)
                          have hQpLeP1 : Qp.length ≤ P1.length := by
                            have hml := zPolyMul_lead_length hQpNorm hG.1 hQpNe hGne
                            rw [hmul] at hml
                            have : 1 ≤ G.length := List.length_pos_iff.mpr hGne; omega
                          fbranch hdivOk hdivFail
                          · refine qs_prim_inplace_call hPrim hwf4 harG
                              (A := Qp) (alloc := ws1.length)
                              (by omega) (by framecalc using hm4c)
                              (fun r5 st5 m5 _ hwf5 hExt45 => ⟨?_, ?_⟩)
                            · rintro rfl hm5
                              have hExt05 := PoolState.Extends.trans hExt04 hExt45
                              have hm5a := sep_mono (P' := FmpqPolyAt st5 pPtr P)
                                (fun _ h => FmpqPolyAt.mono hExt45 h)
                                (by framecalc using hm5 : (FmpqPolyAt st4 pPtr P ⋆ _) m5)
                              obtain ⟨hOutPrim, hOutLen⟩ := zPolyPrimitivePart_props
                                (by rw [← hQpNorm]; exact hQpNe)
                              rw [← hQpNorm] at hOutLen
                              have hOutSimple := zPolyPrimitivePart_simple_roots
                                (zPoly_sqfree_simple_roots hP1prim.1 hP1prim.2.1 hG hQpNorm hmul)
                              have hOutRoots : ∀ z : CComplex,
                                  evalZPolyC (zPolyPrimitivePart Qp) z = (0, 0) ↔
                                    evalQPolyC P z = (0, 0) := fun z => by
                                rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff z,
                                  zPoly_sqfree_rad_root_iff hP1prim.1 hP1prim.2.1 hG hmul z,
                                  ← evalZPolyC_eq_evalZPolyComplex, hP1roots z]
                              fbranch hp2Ok hp2Fail
                              · wp_unfold
                                exact hJ 1#64 m5 ⟨st5, Or.inr rfl, hwf5, hExt05,
                                  fun _ => ⟨zPolyPrimitivePart Qp, hOutPrim.2.1,
                                    by omega, by omega, hOutPrim.2.2.1,
                                    hOutPrim.2.2.2, hOutSimple, hOutRoots,
                                    by framecalc using hm5a⟩,
                                  fun h => absurd h (by decide)⟩
                              · exact absurd hp2Fail (by decide)
                            · rintro rfl hm5
                              have hExt05 := PoolState.Extends.trans hExt04 hExt45
                              have hm5a := sep_mono (P' := FmpqPolyAt st5 pPtr P)
                                (fun _ h => FmpqPolyAt.mono hExt45 h)
                                (by framecalc using hm5 : (FmpqPolyAt st4 pPtr P ⋆ _) m5)
                              fbranch hp2Ok hp2Fail
                              · exact absurd rfl hp2Ok
                              · wp_unfold
                                exact hJ 0#64 m5 ⟨st5, Or.inl rfl, hwf5, hExt05,
                                  fun h => absurd h (by decide),
                                  fun _ => by framecalc using hm5a⟩
                          · exact absurd hdivFail (by decide)
                        · rintro rfl hm4
                          have hExt04 := PoolState.Extends.trans hExt03 hExt34
                          have hm4a := sep_mono (P' := FmpqPolyAt st4 pPtr P)
                            (fun _ h => FmpqPolyAt.mono hExt34 h)
                            (by framecalc using hm4 : (FmpqPolyAt st3 pPtr P ⋆ _) m4)
                          have hm4c := memDom_merge (by framecalc using hm4a :
                            (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) m4)
                          fbranch hdivOk hdivFail
                          · exact absurd rfl hdivOk
                          · wp_unfold
                            exact hJ 0#64 m4 ⟨st4, Or.inl rfl, hwf4, hExt04,
                              fun h => absurd h (by decide),
                              fun _ => by framecalc using hm4c⟩
                    · have hG1 : G.length ≤ 1 := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                          show (1 : BitVec 64).toNat = 1 from rfl] at hGle1; omega
                      have hm3d := withDom_toMemDom (by framecalc using hm3b :
                        (WithDom (FmpzPolyAtCap st3 g G P1.length) dG0 ⋆ _) m3)
                      have hm3e := memDom_merge (by framecalc using hm3d :
                        (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) m3)
                      exact hJ 1#64 m3 ⟨st3, Or.inr rfl, hwf3, hExt03,
                        fun _ => ⟨P1, hP1prim.2.1, by omega, by omega,
                          hP1prim.2.2.1, hP1prim.2.2.2,
                          zPoly_gcd_const_simple_roots hP1prim.1 hP1prim.2.1 hG hG1,
                          hP1roots, by framecalc using hm3e⟩,
                        fun h => absurd h (by decide)⟩
                · exact absurd hpGfail (by decide)
              · rintro rfl hm3
                have hExt03 := PoolState.Extends.trans hExt02 hExt23
                have hm3a := sep_mono (P' := WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1)
                  (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
                  (by framecalc using hm3 :
                    (WithDom (FmpzPolyAtCap st2 outPtr P1 ws1.length) dOut1 ⋆ _) m3)
                have hm3b := sep_mono (P' := FmpqPolyAt st3 pPtr P)
                  (fun _ h => FmpqPolyAt.mono hExt23 h)
                  (by framecalc using hm3a : (FmpqPolyAt st2 pPtr P ⋆ _) m3)
                have hm3c := withDom_toMemDom (by framecalc using hm3b :
                  (WithDom (FmpzPolySlotCap g P1.length) dG0 ⋆ _) m3)
                have hm3e := memDom_merge (by framecalc using hm3c :
                  (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) m3)
                fbranch hpGok hpGfail
                · exact absurd rfl hpGok
                · wp_unfold
                  exact hJ 0#64 m3 ⟨st3, Or.inl rfl, hwf3, hExt03,
                    fun h => absurd h (by decide), fun _ => by framecalc using hm3e⟩
            · exact absurd hgFail (by decide)
          · rintro rfl hm2
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            have hm2b := sep_mono (P' := FmpqPolyAt st2 pPtr P)
              (fun _ h => FmpqPolyAt.mono hExt12 h)
              (by framecalc using hm2 : (FmpqPolyAt st1 pPtr P ⋆ _) m2)
            fbranch hgOk hgFail
            · exact absurd rfl hgOk
            · wp_unfold
              exact hJ 0#64 m2 ⟨st2, Or.inl rfl, hwf2, hExt02,
                fun h => absurd h (by decide), fun _ => by framecalc using hm2b⟩
        · exact absurd hdFail (by decide)
      · rintro rfl hm1
        have hExt01 := PoolState.Extends.trans hExtP hExtP1
        have hm1b := sep_mono (P' := FmpqPolyAt st1 pPtr P)
          (fun _ h => FmpqPolyAt.mono hExtP1 h)
          (by framecalc using hm1 : (FmpqPolyAt stP pPtr P ⋆ _) m1)
        have hm1d := withDom_toMemDom (by framecalc using hm1b :
          (WithDom (FmpzPolySlotCap g P1.length) dG0 ⋆ _) m1)
        have hm1e := memDom_merge (by framecalc using hm1d :
          (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) m1)
        fbranch hdOk hdFail
        · exact absurd rfl hdOk
        · wp_unfold
          exact hJ 0#64 m1 ⟨st1, Or.inl rfl, hwf1, hExt01,
            fun h => absurd h (by decide), fun _ => by framecalc using hm1e⟩
    · wp_unfold
      rw [hGF hgZ] at hmG
      have hmGa := withDom_toMemDom (by framecalc using hmG :
        (WithDom (FmpzPolySlotCap dp P1.length) dDp0 ⋆ _) mG)
      have hmGb := memDom_merge (by framecalc using hmGa :
        (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) mG)
      have hmGc := sep_mono (P' := WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1)
        (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
        (by framecalc using hmGb :
          (WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆ _) mG)
      exact hJ 0#64 mG ⟨stP, Or.inl rfl, hwfP, hExtP,
        fun h => absurd h (by decide), fun _ => by framecalc using hmGc⟩
  · wp_unfold
    rw [hDpF hdpZ] at hmG
    by_cases hg0 : g = 0#64
    · rw [hGF hg0] at hmG
      have hmGb := memDom_merge (by framecalc using hmG :
        (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) mG)
      have hmGc := sep_mono (P' := WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1)
        (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
        (by framecalc using hmGb :
          (WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆ _) mG)
      exact hJ 0#64 mG ⟨stP, Or.inl rfl, hwfP, hExtP,
        fun h => absurd h (by decide), fun _ => by framecalc using hmGc⟩
    · rw [hGT hg0] at hmG
      have h1 := withDom_toMemDom (by framecalc using hmG :
        (WithDom (FmpzPolySlotCap g P1.length) dG0 ⋆ _) mG)
      have hmGb := memDom_merge (by framecalc using h1 :
        (MemDom dDp0 ⋆ MemDom dG0 ⋆ _) mG)
      have hmGc := sep_mono (P' := WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1)
        (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
        (by framecalc using hmGb :
          (WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆ _) mG)
      exact hJ 0#64 mG ⟨stP, Or.inl rfl, hwfP, hExtP,
        fun h => absurd h (by decide), fun _ => by framecalc using hmGc⟩

/-! ## Fn 2: `qqbar_fmpq_poly_to_sqfree_z` -/

theorem qqbar_fmpq_poly_to_sqfree_z_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseFullSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactFullSpec) :
    ∀ xs m Q X, qqbarFmpqPolyToSqfreeZSpec xs m Q X →
      Func.wp Γ qqbar_fmpq_poly_to_sqfree_z.body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, allocOut, dOut, R, hwf, har, hPlenLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_fmpq_poly_to_sqfree_z, qqbar_fmpq_poly_to_sqfree_z_body]
  obtain ⟨cs, den, cPtrP, hdP, hsP, tailP, hdenPos, hcsNorm, hcsNil, hcsGcd, hPeq,
    hhsLen, hPcapLt, hdenP, hddP, hmP⟩ := fmpqPolyAt_unpackR
    (by framecalc using hm : (FmpqPolyAt st pPtr P ⋆ _) m)
  have hcsLenEq : cs.length = P.length := by rw [hPeq, qPolyOfZPoly_length hcsNorm hdenPos]
  have hldLen : loadVal m i64 (pPtr + 16#64) = some (BitVec.ofNat 64 cs.length) :=
    loadVal_cell64 (by framecalc using hmP)
  wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldLen, ?_⟩
  fbranch hlen0 hlenNz
  · exact (hQ 0#64 st ar allocOut dOut m (Or.inl rfl) hwf (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)
      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hm
  · have hcsPos : 0 < cs.length := by
      cases hcs : cs.length with
      | zero => rw [hcs] at hlenNz; exact absurd rfl hlenNz
      | succ _ => omega
    have hcsNe : cs ≠ [] := List.ne_nil_of_length_pos hcsPos
    have hPne : P ≠ [] := by
      rw [hPeq]; exact fun h0 => hcsNe ((qPolyOfZPoly_eq_nil_iff hcsNorm hdenPos).mp h0)
    have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      flintPolyCtxPtrs_load_arena (by framecalc using hm :
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
    obtain ⟨nOld, wsOld, hwsLen, hBuf0⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
      (by framecalc using hmP : (WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ _) m)
    refine ⟨arenaPtr, hldAr, BitVec.ofNat 64 cs.length, hldLen, ?_⟩
    unfold FlintPolyCtxPtrs at hBuf0
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, nOld, wsOld, dOut,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      cell64 pPtr cPtrP ⋆ cell64 (pPtr + 8#64) hdP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
      array64 cPtrP (hsP ++ tailP) ⋆ R,
      har, by framecalc using hBuf0,
      fun rc1 ar1 ws1 dOut1 m1 hrc1 har1 hExtAr1 hCons1 hNoAlloc1 => ⟨?_, ?_⟩⟩
    · rintro rfl hwsLe hlenLe _ hm1; dsimp only
      have hlenBvNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hlenBvNat] at hNoAlloc1 hlenLe
      have hNoRe1 : P.length ≤ allocOut → ar1 = ar ∧ dOut1 = dOut ∧ ws1.length = allocOut := by
        intro hle; obtain ⟨ha, hd, hw⟩ := hNoAlloc1 (by omega)
        exact ⟨ha, hd, by rw [hw, hwsLen]⟩
      fbranch hfitFail hfitOk
      · exact absurd hfitFail (by decide)
      · obtain ⟨cPtrO, _, hws1Lt, hdOut1Eq, hm1U⟩ := q_fmpzPolyBufAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt outPtr nOld ws1) dOut1 ⋆ _) m1)
        refine wp_loop_vars1 (fun i => cs.length - i.toNat)
          (fun i mL =>
            ∃ wsL : List (BitVec 64), i.toNat ≤ cs.length ∧ wsL.length = ws1.length ∧
              wsL.take i.toNat = hsP.take i.toNat ∧
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
               BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆
               cell64 outPtr cPtrO ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 nOld) ⋆
               cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cPtrO wsL ⋆
               cell64 pPtr cPtrP ⋆ cell64 (pPtr + 8#64) hdP ⋆
               cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
               cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
               array64 cPtrP (hsP ++ tailP) ⋆ R) mL) ?_ ?_
        · rintro J i mL hBack ⟨wsL, hiLe, hwsLLen, htakeL, hmL⟩
          dsimp only [Blocks.get]
          fbranch hilt hige
          · have hiNat : i.toNat < cs.length := by rw [hlenBvNat] at hilt; exact hilt
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hldCP : loadVal mL i64 pPtr = some cPtrP := loadVal_cell64 (by framecalc using hmL)
            have hiLtP : i.toNat < (hsP ++ tailP).length := by simp [hhsLen]; omega
            have hpiEq : (hsP ++ tailP)[i.toNat]'hiLtP = hsP[i.toNat]'(by omega) :=
              List.getElem_append_left (by omega)
            have hldPi : loadVal mL i64 (cPtrP + i * 8) = some (hsP[i.toNat]'(by omega)) := by
              rw [hi8, ← hpiEq]; exact loadVal_array64 hiLtP (by framecalc using hmL)
            have hldCO : loadVal mL i64 outPtr = some cPtrO :=
              loadVal_cell64 (by framecalc using hmL)
            obtain ⟨hokSt, hmSt⟩ := store_array64 (hsP[i.toNat]'(by omega))
              (by omega : i.toNat < wsL.length) (by
                framecalc using hmL : (array64 cPtrO wsL ⋆ _) mL)
            wp_unfold; rw [hi8]
            refine ⟨cPtrO, hldCO, cPtrP, hldCP, hsP[i.toNat]'(by omega), hi8 ▸ hldPi, hokSt, ?_⟩
            have htake' : (wsL.set i.toNat (hsP[i.toNat]'(by omega))).take (i.toNat + 1) =
                hsP.take (i.toNat + 1) :=
              q_list_take_set_eq htakeL (by omega) rfl (by omega)
            exact hBack (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
              ⟨wsL.set i.toNat (hsP[i.toNat]'(by omega)),
                by rw [q_bv64_add1_toNat (by omega)]; omega, by simp [hwsLLen],
                by rw [q_bv64_add1_toNat (by omega)]; exact htake', by framecalc using hmSt⟩
          · have hiEq : i.toNat = cs.length := by rw [hlenBvNat] at hige; omega
            rw [hiEq, show hsP.take cs.length = hsP from List.take_of_length_le (by
              omega)] at htakeL
            have hwsEq : wsL = hsP ++ wsL.drop cs.length := by rw [← htakeL, List.take_append_drop]
            obtain ⟨hokLen, hmLen⟩ := store_cell64 (BitVec.ofNat 64 cs.length)
              (by framecalc using hmL : (cell64 (outPtr + 8#64) (BitVec.ofNat 64 nOld) ⋆ _) mL)
            wp_unfold; refine ⟨hokLen, ?_⟩
            generalize storeMem mL i64 (outPtr + 8#64) (BitVec.ofNat 64 cs.length) = mLen at hmLen ⊢
            rw [hwsEq] at hmLen
            have hRawOut := qs_fmpzPolyRawAtCap_withDom_pack hhsLen
              (by simp [hhsLen]; omega : hsP.length + (wsL.drop cs.length).length = ws1.length)
              hws1Lt hdenP hdOut1Eq (by framecalc using hmLen : (cell64 outPtr cPtrO ⋆
                cell64 (outPtr + 8#64) (BitVec.ofNat 64 cs.length) ⋆
                cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                array64 cPtrO (hsP ++ wsL.drop cs.length) ⋆ _) mLen)
            have hPback := fmpqPolyAt_pack hdenPos hcsNorm hcsNil hcsGcd hPeq hhsLen hPcapLt
              hdenP hddP (by framecalc using hRawOut : (cell64 pPtr cPtrP ⋆
                cell64 (pPtr + 8#64) hdP ⋆ cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
                cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
                array64 cPtrP (hsP ++ tailP) ⋆ _) mLen)
            have hPback0 := qs_pack_polyCtx (by framecalc using hPback :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
               FlintArenaAt arenaPtr ar1 ⋆
               (WithDom (FmpzPolyRawAtCap st outPtr cs ws1.length) dOut1 ⋆
                (FmpqPolyAt st pPtr P ⋆ R))) mLen)
            rw [sep_comm_l] at hPback0
            refine wp_call_spec hNorm (Or.inr ?_); dsimp only [vals, Arg.val]
            refine ⟨st, cs, ws1.length, dOut1,
              FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar1 ⋆ (FmpqPolyAt st pPtr P ⋆ R),
              hwf, hPback0, fun mN hmN => ?_⟩
            rw [← hcsNorm, sep_comm_l] at hmN
            have hctxN : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar1 ⋆
                WithDom (FmpzPolyAtCap st outPtr cs ws1.length) dOut1 ⋆
                FmpqPolyAt st pPtr P ⋆ R) mN := by
              rw [← sep_assoc, ← sep_assoc] at hmN; exact hmN
            obtain ⟨_, _, _, _, _, _, _, _, hOutFlat⟩ := fmpzPolyAtCap_unpack
              (withDom_elim (by framecalc using hctxN :
                (WithDom (FmpzPolyAtCap st outPtr cs ws1.length) dOut1 ⋆ _) mN))
            have hldOutLen : loadVal mN i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cs.length) :=
              loadVal_cell64 (by framecalc using hOutFlat)
            wp_unfold; refine ⟨BitVec.ofNat 64 cs.length, hldOutLen, ?_⟩
            fbranch hcsLe1 hcsGt1
            · have hcs1 : cs.length = 1 := by
                rw [hlenBvNat, show (1 : BitVec 64).toNat = 1 from rfl] at hcsLe1; omega
              exact (hQ 1#64 st ar1 ws1.length dOut1 mN (Or.inr rfl) hwf (PoolState.Extends.refl st)
                har1 hExtAr1 hCons1 hNoRe1).1 rfl cs hPne hcsNe (by omega) (fun _ => hcs1)
                (fun h2 => by omega) (qs_zPoly_const_simple_roots hcsNorm hcs1)
                (fun z => by rw [hPeq, evalQPolyC_ofZPoly_iff hdenPos]) hctxN
            · have hcsGe2 : 2 ≤ cs.length := by
                rw [hlenBvNat, show (1 : BitVec 64).toNat = 1 from rfl] at hcsGt1; omega
              refine qs_prim_inplace_call hPrim hwf har1 hlenLe (by framecalc using hctxN)
                (fun rcP stP mP _ hwfP hExtP => ⟨?_, ?_⟩)
              · rintro rfl hmP1
                have hmP1' := sep_mono (P' := FmpqPolyAt stP pPtr P)
                  (fun _ h => FmpqPolyAt.mono hExtP h)
                  (by framecalc using hmP1 : (FmpqPolyAt st pPtr P ⋆ _) mP)
                let P1 := zPolyPrimitivePart cs
                obtain ⟨hP1prim, hP1len⟩ :=
                  zPolyPrimitivePart_props (by rw [← hcsNorm]; exact hcsNe)
                rw [← hcsNorm] at hP1len
                have hP1len' : P1.length = cs.length := hP1len
                have hP1roots : ∀ z : CComplex, evalZPolyC P1 z = (0, 0) ↔
                  evalQPolyC P z = (0, 0) :=
                  fun z => by
                    rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff z,
                      ← evalZPolyC_eq_evalZPolyComplex, hPeq, evalQPolyC_ofZPoly_iff hdenPos]
                fbranch hpFail hpOk
                · exact absurd hpFail (by decide)
                · have hldTop : loadVal mP i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
                    flintPolyCtxPtrs_load_arena_top (by framecalc using hmP1' :
                      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stP ar1 ⋆ _) mP)
                  obtain ⟨_, _, _, _, _, _, _, _, hP1flat⟩ := fmpzPolyAtCap_unpack
                    (withDom_elim (by framecalc using hmP1' :
                      (WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆ _) mP))
                  have hldP1Len : loadVal mP i64 (outPtr + 8#64) =
                    some (BitVec.ofNat 64 P1.length) :=
                    loadVal_cell64 (by framecalc using hP1flat)
                  have hEnt := flintPolyCtxPtrs_enter_frame (by framecalc using hmP1' :
                    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stP ar1 ⋆ _) mP)
                  have hP1lenBv : (BitVec.ofNat 64 P1.length).toNat = P1.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hP1ne0 : P1.length ≠ 0 := by omega
                  wp_unfold; refine ⟨BitVec.ofNat 64 ar1.top, hldTop, BitVec.ofNat 64 P1.length,
                    hldP1Len, ?_⟩
                  unfold FlintPolyCtxPtrs at hEnt
                  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
                  refine ⟨ar1.clearRetired,
                    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                    BiPool.At poolPtr stP ⋆ MemDom ar1.retired ⋆
                    WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆
                    FmpqPolyAt stP pPtr P ⋆ R,
                    har1, by rw [hP1lenBv]; omega,
                    by framecalc using hEnt, fun dp arD mD harD hExtD hdpRes => ?_⟩
                  dsimp only; rw [hP1lenBv] at hdpRes; simp only [hP1ne0, ↓reduceIte] at hdpRes
                  have hldP1Len2 : loadVal mD i64 (outPtr + 8#64) =
                    some (BitVec.ofNat 64 P1.length) := by
                    rcases hdpRes with ⟨_, _, hmD⟩ | ⟨_, _, _, _, _, hmD⟩
                    · obtain ⟨_, _, _, _, _, _, _, _, hfl⟩ := fmpzPolyAtCap_unpack
                        (withDom_elim (by framecalc using hmD :
                          (WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆ _) mD))
                      exact loadVal_cell64 (by framecalc using hfl)
                    · obtain ⟨_, _, _, _, _, _, _, _, hfl⟩ := fmpzPolyAtCap_unpack
                        (withDom_elim (by framecalc using hmD :
                          (WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆ _) mD))
                      exact loadVal_cell64 (by framecalc using hfl)
                  wp_unfold; refine ⟨BitVec.ofNat 64 P1.length, hldP1Len2, ?_⟩
                  have hDpU : ∃ (dDp0 : BitVec 64 → Prop) (PDp : Mem 64 → Prop),
                      ar1.clearRetired.Conserves arD (fun _ => False) dDp0 ∧
                      (dp ≠ 0#64 → PDp = WithDom (FmpzPolySlotCap dp P1.length) dDp0) ∧
                      (dp = 0#64 → PDp = MemDom dDp0) ∧
                      (FlintArenaAt arenaPtr arD ⋆ PDp ⋆ cell64 ctxPtr poolPtr ⋆
                       cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stP ⋆
                       MemDom ar1.retired ⋆
                       WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆
                       FmpqPolyAt stP pPtr P ⋆ R) mD := by
                    rcases hdpRes with ⟨hdp0, hcons0, hmD⟩ | ⟨hdpEq, hdpNe, harDeq, wsD, hwsDlen,
                      hmD⟩
                    · exact ⟨fun _ => False, MemDom (fun _ => False), hcons0,
                        fun h => absurd hdp0 h, fun _ => rfl,
                        by rw [memDom_empty]; framecalc using hmD⟩
                    · have hmD' := sep_mono (P' := WithDom (FmpzPolySlotCap dp P1.length)
                          (inRange dp (24 + 8 * P1.length)))
                        (fun _ h => ⟨⟨0, wsD, hwsDlen, h.1⟩, h.2⟩)
                        (by framecalc using hmD :
                          (WithDom (FmpzPolyBufAt dp 0 wsD) (inRange dp (24 + 8 * P1.length)) ⋆
                            _) mD)
                      exact ⟨inRange dp (24 + 8 * P1.length),
                        WithDom (FmpzPolySlotCap dp P1.length) (inRange dp (24 + 8 * P1.length)),
                        by rw [harDeq]; exact qs_conserves_bump (fun a => by rw [hdpEq]),
                        fun _ => rfl, fun h => absurd h hdpNe, by framecalc using hmD'⟩
                  obtain ⟨dDp0, PDp, hConsD, hDpT, hDpF, hmD⟩ := hDpU
                  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
                  refine ⟨arD,
                    PDp ⋆ cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                    BiPool.At poolPtr stP ⋆ MemDom ar1.retired ⋆
                    WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆
                    FmpqPolyAt stP pPtr P ⋆ R,
                    harD, by rw [hP1lenBv]; omega, by framecalc using hmD,
                    fun g arG mG harG hExtDG hgRes => ?_⟩
                  dsimp only; rw [hP1lenBv] at hgRes; simp only [hP1ne0, ↓reduceIte] at hgRes
                  have hExt0G := ArenaState.Extends.trans hExtD hExtDG
                  have hGU : ∃ (dG0 : BitVec 64 → Prop) (PG : Mem 64 → Prop),
                      arD.Conserves arG (fun _ => False) dG0 ∧
                      (g ≠ 0#64 → PG = WithDom (FmpzPolySlotCap g P1.length) dG0) ∧
                      (g = 0#64 → PG = MemDom dG0) ∧
                      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stP arG ⋆ PDp ⋆ PG ⋆
                       MemDom ar1.retired ⋆
                       WithDom (FmpzPolyAtCap stP outPtr P1 ws1.length) dOut1 ⋆
                       FmpqPolyAt stP pPtr P ⋆ R) mG := by
                    rcases hgRes with ⟨hg0, hconsG, hmG⟩ | ⟨hgEq, hgNe, harGeq, wsG, hwsGlen, hmG⟩
                    · exact ⟨fun _ => False, MemDom (fun _ => False), hconsG,
                        fun h => absurd hg0 h, fun _ => rfl,
                        by unfold FlintPolyCtxPtrs; rw [memDom_empty]; framecalc using hmG⟩
                    · have hmG' := sep_mono (P' := WithDom (FmpzPolySlotCap g P1.length)
                          (inRange g (24 + 8 * P1.length)))
                        (fun _ h => ⟨⟨0, wsG, hwsGlen, h.1⟩, h.2⟩)
                        (by framecalc using hmG :
                          (WithDom (FmpzPolyBufAt g 0 wsG) (inRange g (24 + 8 * P1.length)) ⋆ _) mG)
                      exact ⟨inRange g (24 + 8 * P1.length),
                        WithDom (FmpzPolySlotCap g P1.length) (inRange g (24 + 8 * P1.length)),
                        by rw [harGeq]; exact qs_conserves_bump (fun a => by rw [hgEq]),
                        fun _ => rfl, fun h => absurd h hgNe,
                        by unfold FlintPolyCtxPtrs; framecalc using hmG'⟩
                  obtain ⟨dG0, PG, hConsG, hGT, hGF, hmG⟩ := hGU
                  have hConsDG := qs_conserves_merge harG hExtD hExtDG hConsD hConsG
                  refine wp_join_vars1 (fun ok mJ =>
                    ∃ stJ : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
                      (ok = 1#64 → ∃ Out : FmpzPoly,
                        Out ≠ [] ∧ Out.length ≤ P.length ∧ 2 ≤ Out.length ∧
                        zPolyContent Out = 1 ∧ 0 < zPolyLead Out ∧ ZPolySimpleRoots Out ∧
                        (∀ z : CComplex, evalZPolyC Out z = (0, 0) ↔ evalQPolyC P z = (0, 0)) ∧
                        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                         MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
                         WithDom (FmpzPolyAtCap stJ outPtr Out ws1.length) dOut1 ⋆
                         FmpqPolyAt stJ pPtr P ⋆ R) mJ) ∧
                      (ok = 0#64 →
                        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                         MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆
                         WithDom (FmpzPolySlotCap outPtr ws1.length) dOut1 ⋆
                         FmpqPolyAt stJ pPtr P ⋆ R) mJ)) ?_ ?_
                  · rintro _ ok mJ ⟨stJ, hok01, hwfJ, hExt0J, hOkJ, hFlJ⟩
                    have hcov : ∀ a, ((dDp0 a ∨ dG0 a) ∨ arG.retired a) ↔
                        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arG.top - ar1.top) a :=
                      fun a => by simpa [ArenaState.clearRetired, ArenaState.Delta] using hConsDG a
                    rcases hok01 with rfl | rfl
                    · have hmFl := hFlJ rfl
                      obtain ⟨hokRel, hmRel⟩ := flintPolyCtxPtrs_release_frame (ar0 := ar1) harG
                        hExt0G.1 hExt0G.2.1 hExt0G.2.2.1 hcov
                        (by framecalc using hmFl :
                          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                           MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆ _) mJ)
                      wp_unfold; refine ⟨hokRel, ?_⟩
                      exact (hQ 0#64 stJ ar1 ws1.length dOut1 _ (Or.inl rfl) hwfJ hExt0J
                        har1 hExtAr1 hCons1 hNoRe1).2 rfl (by framecalc using hmRel)
                    · obtain ⟨Out, hOne, hOle, hOge2, hOcont, hOlead, hOsimp, hOroots, hmOk⟩ :=
                        hOkJ rfl
                      obtain ⟨hokRel, hmRel⟩ := flintPolyCtxPtrs_release_frame (ar0 := ar1) harG
                        hExt0G.1 hExt0G.2.1 hExt0G.2.2.1 hcov
                        (by framecalc using hmOk :
                          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stJ arG ⋆
                           MemDom (fun k => dDp0 k ∨ dG0 k) ⋆ MemDom ar1.retired ⋆ _) mJ)
                      wp_unfold; refine ⟨hokRel, ?_⟩
                      exact (hQ 1#64 stJ ar1 ws1.length dOut1 _ (Or.inr rfl) hwfJ hExt0J
                        har1 hExtAr1 hCons1 hNoRe1).1 rfl Out hPne hOne hOle
                        (fun h1 => by omega) (fun _ => ⟨hOge2, hOcont, hOlead⟩)
                        hOsimp hOroots (by framecalc using hmRel)
                  · intro J hJ
                    exact qs_sqfree_gt1_body_wp hPrim hDeriv hGcd hDivex
                      hwfP harG hExtP hPlenLt (by omega) (by omega) (by omega)
                      hP1prim hP1roots hDpT hDpF hGT hGF hmG hJ
              · rintro rfl hmP1
                have hmP1' := sep_mono (P' := FmpqPolyAt stP pPtr P)
                  (fun _ h => FmpqPolyAt.mono hExtP h)
                  (by framecalc using hmP1 : (FmpqPolyAt st pPtr P ⋆ _) mP)
                fbranch hpFail hpOk
                · exact (hQ 0#64 stP ar1 ws1.length dOut1 mP (Or.inl rfl) hwfP hExtP
                    har1 hExtAr1 hCons1 hNoRe1).2 rfl (by framecalc using hmP1')
                · exact absurd rfl hpOk
        · intro J hJ; wp_unfold
          exact hJ 0#64 m1 ⟨ws1, Nat.zero_le _, rfl, by simp, by framecalc using hm1U⟩
    · rintro rfl _ _ hm1; dsimp only
      fbranch hfitFail hfitOk
      · have hSlot0 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
            WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ FmpqPolyAt st pPtr P ⋆ R) m1 := by
          obtain ⟨ma, mb, hu, hd, ⟨hbuf, hdm⟩, hR0⟩ := sep_iff.mp
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt outPtr nOld wsOld) dOut ⋆ _) m1)
          have hsl : FmpzPolySlotCap outPtr allocOut ma := by
            rw [← hwsLen]; exact ⟨nOld, wsOld, rfl, hbuf⟩
          have h1 : (WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ _) m1 :=
            sep_iff.mpr ⟨ma, mb, hu, hd, ⟨hsl, hdm⟩, hR0⟩
          have hPback := fmpqPolyAt_pack hdenPos hcsNorm hcsNil hcsGcd hPeq hhsLen hPcapLt
            hdenP hddP (by framecalc using h1 :
              (cell64 pPtr cPtrP ⋆ cell64 (pPtr + 8#64) hdP ⋆
               cell64 (pPtr + 16#64) (BitVec.ofNat 64 cs.length) ⋆
               cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hsP.length + tailP.length)) ⋆
               array64 cPtrP (hsP ++ tailP) ⋆ _) m1)
          unfold FlintPolyCtxPtrs; framecalc using hPback
        exact (hQ 0#64 st ar allocOut dOut m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hSlot0
      · exact absurd rfl hfitOk

end

end LeanQbe.T.Examples.Flint.Proofs
