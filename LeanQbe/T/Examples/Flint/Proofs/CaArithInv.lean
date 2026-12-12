/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaCore
public import LeanQbe.T.Examples.Flint.Proofs.CaArith
public import LeanQbe.T.Examples.Flint.Proofs.CaArithOps
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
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
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium `ca_mul`, `ca_inv_quad_monomial_fast`, `ca_inv` (`18`,`20`,`21`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for multiplication and exact inversion in `Flint/Src/Ca.lean`:
* `ca_mul` (Fn 18)
* `ca_inv_quad_monomial_fast` (Fn 20)
* `ca_inv` (Fn 21).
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

private def caMulJoinedInv (L : CaCtxLayout) (ctx res fslot lx ly out : BitVec 64)
    (st : PoolState) (ar : ArenaState) (cs cs1 : CaCtxState)
    (xv yv : CaElemRef) (fi : Nat) (R : Mem 64 → Prop)
    (ok : Val i64) (ml : Mem 64) : Prop :=
  (ok = 0#64 ∨ ok = 1#64) ∧
  ∃ (st' : PoolState) (ar' : ArenaState) (outE : CaElemRef),
    CaStep st st' ar ar' cs cs1 ∧
    (ok = 1#64 →
      CaElemWf cs1 outE ∧
      (caFieldScale cs (caElemFieldIdx xv) = 1 → caFieldScale cs (caElemFieldIdx yv) = 1 →
        caFieldScale cs1 (caElemFieldIdx outE) = 1) ∧
      (CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
        (∀ zx zy, caDen cs.toRef xv = some zx → caDen cs.toRef yv = some zy →
          caDen cs1.toRef outE = some (CComplex.cMul zx zy)) ∧
        (∀ zx, caDen cs.toRef xv = some zx → zx ≠ (0, 0) → CaIsPole cs yv →
          CaIsPole cs1 outE)) ∧
      (CaCtxFullAt L ctx st' ar' cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullAt st' out outE ⋆ CaFullSlot res ⋆ R) ml) ∧
    (ok = 0#64 →
      (CaCtxFullAt L ctx st' ar' cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
        CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaFullSlot res ⋆ R) ml)


private theorem caMulJoinedInv_of_nf {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi e0 : Nat} {nfMod Px Py : FmpqPoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hfiLt : fi < cs1.fields.length) (hfiGet : cs1.fields[fi]? = some (.nf e0 nfMod))
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hDenX : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zx, caDen cs.toRef xv = some zx → caDen cs1.toRef (.nf fi Px) = some zx)
    (hDenY : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zy, caDen cs.toRef yv = some zy → caDen cs1.toRef (.nf fi Py) = some zy)
    (hPoleY : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      CaIsPole cs yv → CaIsPole cs1 (.nf fi Py))
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpqPolyAt st2 (out + 32#64) (qPolyMul Px Py) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.nf fi Px) ⋆
       CaFullAt st1 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    caMulJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi R 1#64 m := by
  refine ⟨Or.inr rfl, st2, ar6, .nf fi (qPolyMul Px Py),
    CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
      CaCtxState.Extends.refl cs1, id, id⟩, fun _ => ?_, fun h => absurd h (by decide)⟩
  refine ⟨⟨hfiLt, ⟨e0, nfMod, hfiGet⟩, (qPolyNormalise_idem_ops _).symm⟩,
    fun _ _ => by simp only [caFieldScale, caElemFieldIdx, hfiGet, Option.map_some,
      CaFieldEntry.scale, Option.getD_some],
    fun hcomp => ⟨fun zx zy hzx hzy => ?_, fun _ _ _ hp => False.elim (hPoleY hcomp hp)⟩,
    ca_binop_nf_ok_core hPoly hMonoP hReP hm⟩
  have hdx := hDenX hcomp zx hzx; have hdy := hDenY hcomp zy hzy
  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some] at hdx hdy ⊢
  cases hdx; cases hdy; exact congrArg some (evalQPolyC_mulC Px Py _)

private theorem caMulJoinedInv_of_nf_oom {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi : Nat} {Px Py : FmpqPoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆ FmpqPolySlot (out + 32#64) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.nf fi Px) ⋆
       CaFullAt st1 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆ CaFullSlot res ⋆ R)) m) :
    caMulJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi R 0#64 m :=
  ⟨Or.inl rfl, st2, ar6, .rat 0, CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
    CaCtxState.Extends.refl cs1, id, id⟩, fun h => absurd h (by decide),
    fun _ => ca_binop_nf_oom_core hPoly hMonoP hReP hm⟩

private theorem caMulJoinedInv_of_mq {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi : Nat} {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool}
    {sc : Int} {vp : FmpzPoly} {Nx Dx Ny Dy : FmpzMpoly} {resQ : FmpzMpolyQ}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hfiGet : cs1.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (hfScale : caFieldScale cs (caElemFieldIdx xv) = 1 →
      caFieldScale cs (caElemFieldIdx yv) = 1 → (CaFieldEntry.mpoly es ideal iv sc vp).scale = 1)
    (hnvR : resQ.num.nvars = es.length)
    (hevR : ∀ v, evalMpolyC Dx v ≠ (0, 0) → evalMpolyC Dy v ≠ (0, 0) →
      evalMpolyC resQ.den v ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
        CComplex.cMul (caComplexDiv (evalMpolyC Nx v) (evalMpolyC Dx v))
          (caComplexDiv (evalMpolyC Ny v) (evalMpolyC Dy v)))
    (hpoleR : ∀ v, evalMpolyC Nx v ≠ (0, 0) → evalMpolyC Dx v ≠ (0, 0) →
      evalMpolyC Ny v ≠ (0, 0) → evalMpolyC Dy v = (0, 0) →
      evalMpolyC resQ.num v ≠ (0, 0) ∧ evalMpolyC resQ.den v = (0, 0))
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hDenX : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zx, caDen cs.toRef xv = some zx → caDen cs1.toRef (.mpolyQ fi Nx Dx) = some zx)
    (hDenY : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      ∀ zy, caDen cs.toRef yv = some zy → caDen cs1.toRef (.mpolyQ fi Ny Dy) = some zy)
    (hPoleY : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
      CaIsPole cs yv → CaIsPole cs1 (.mpolyQ fi Ny Dy))
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆
      FmpzMpolyQAt st2 (out + 64#64) resQ ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaFullSlot res ⋆ R)) m) :
    caMulJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi R 1#64 m := by
  obtain ⟨hCanQ, hU32N, hU32D, hCtx⟩ := ca_binop_mq_ok_core hPoly hMonoP hReP hm
  refine ⟨Or.inr rfl, st2, ar6, .mpolyQ fi resQ.num resQ.den,
    CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
      CaCtxState.Extends.refl cs1, id, id⟩, fun _ => ?_, fun h => absurd h (by decide)⟩
  refine ⟨⟨es, ideal, iv, sc, vp, hfiGet, hnvR, hCanQ.1.symm.trans hnvR, hCanQ, hU32N, hU32D⟩,
    fun hsx hsy => by
      simp only [caFieldScale, caElemFieldIdx, hfiGet, Option.map_some, hfScale hsx hsy,
        Option.getD_some],
    fun hcomp => ⟨fun zx zy hzx hzy => ?_, fun zx hzx hzxNe hpy => ?_⟩, hCtx⟩
  · have hdx := hDenX hcomp zx hzx; have hdy := hDenY hcomp zy hzy
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some] at hdx hdy ⊢
    split at hdx
    · cases hdx
    · split at hdy
      · cases hdy
      · rename_i hdXne hdYne; obtain ⟨hdRne, heqR⟩ := hevR _ hdXne hdYne
        simp only [hdRne, ↓reduceIte, heqR, Option.some.inj hdx, Option.some.inj hdy]
  · have hdx := hDenX hcomp zx hzx
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some] at hdx
    split at hdx
    · cases hdx
    · rename_i hdXne
      have hNxNe : evalMpolyC Nx ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs1.exts).env ≠
          (0, 0) := fun h0 => by
        rw [h0, caComplexDiv_zero_num] at hdx; exact hzxNe (Option.some.inj hdx).symm
      obtain ⟨f', hf', hNyNe, hDy0⟩ := hPoleY hcomp hpy; rw [hfiGet] at hf'; cases hf'
      obtain ⟨hRn, hRd⟩ := hpoleR _ hNxNe hdXne hNyNe hDy0
      exact ⟨.mpoly es ideal iv sc vp, hfiGet, hRn, hRd⟩

private theorem caMulJoinedInv_of_mq_oom {L : CaCtxLayout} {ctx res fslot lx ly out : BitVec 64}
    {st st1 st2 : PoolState} {ar ar5 ar6 : ArenaState} {cs cs1 : CaCtxState}
    {xv yv : CaElemRef} {fi : Nat} {Nx Dx Ny Dy : FmpzMpoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hStep15 : CaStep st st1 ar ar5 cs cs1) (hPoly : CaPolyStep st1 st2 ar5 ar6)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' a' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar6 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      (FP st1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st1 lx (.mpolyQ fi Nx Dx) ⋆
       CaFullAt st1 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
       cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaFullSlot res ⋆ R)) m) :
    caMulJoinedInv L ctx res fslot lx ly out st ar cs cs1 xv yv fi R 0#64 m :=
  ⟨Or.inl rfl, st2, ar6, .rat 0, CaStep.trans hStep15 ⟨hPoly.1, hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2,
    CaCtxState.Extends.refl cs1, id, id⟩, fun h => absurd h (by decide),
    fun _ => ca_binop_mq_oom_core hPoly hMonoP hReP hm⟩


private theorem ca_mul_zero_den {cs : CaCtxState} {xv yv : CaElemRef}
    (hz0 : xv = .rat 0 ∨ yv = .rat 0) (hnsY : ∀ t, yv ≠ .special t) :
    (∀ zx zy, caDen cs.toRef xv = some zx → caDen cs.toRef yv = some zy →
      caDen cs.toRef (.rat 0) = some (CComplex.cMul zx zy)) ∧
    (∀ zx, caDen cs.toRef xv = some zx →
      ((zx ≠ (0, 0) ∧ CaIsPole cs yv) ∨ ∃ t, yv = .special t) →
      caDen cs.toRef (.rat 0) = none) := by
  refine ⟨fun zx zy hzx hzy => ?_, fun zx hzx hbad => ?_⟩
  · rcases hz0 with rfl | rfl <;> simp only [caDen] at hzx hzy ⊢
    · cases hzx; congr 1; rcases zy with ⟨bx, by_⟩
      simp only [CComplex.cMul, CReal.ofRat_zero]; apply Prod.ext <;> grind
    · cases hzy; congr 1; rcases zx with ⟨ax, ay⟩
      simp only [CComplex.cMul, CReal.ofRat_zero]; apply Prod.ext <;> grind
  · rcases hbad with ⟨hzxNe, hpy⟩ | ⟨t, rfl⟩
    · rcases hz0 with rfl | rfl
      · simp only [caDen, CReal.ofRat_zero] at hzx; cases hzx; exact absurd rfl hzxNe
      · cases hpy
    · exact absurd rfl (hnsY t)

public section

/-! ## 18. `ca_mul_wp` -/

theorem ca_mul_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hJoin : Γ.Has "ca_field_join" caFieldJoinFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hQpMul : Γ.Has "fmpq_poly_mul" CaDeps.fmpqPolyMulSpec)
    (hMqMul : Γ.Has "fmpz_mpoly_q_mul" CaDeps.fmpzMpolyQMulSpec)
    (hRed : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec) :
    ∀ xs m Q X, caMulFullSpec xs m Q X → Func.wp Γ ca_mul.body xs m Q X := by
  rintro ⟨ctx, res, x, y, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm, hQ⟩
  have hwf0 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hrx : CaReads st m x xv := caBinPre_reads_x (F := emp) (by framecalc using hm)
  have hry : CaReads st m y yv := caBinPre_reads_y (F := emp) (by framecalc using hm)
  dsimp only [Func.wp, ca_mul, ca_mul_body]
  refine wp_join_group
    (fun _ m0 => m0 = m ∧ ((∃ t, xv = .special t) ∨ (∃ t, yv = .special t)))
    (fun _ _ m0 ⟨hm0, hsp⟩ => by
      subst m0
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
        (by framecalc using hm : (CaBinPre L st cs res x y xv yv R ⋆ _) m)
      obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har
        (by framecalc using hSl : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ R) m)
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
      dsimp only; obtain ⟨hokS, hstS⟩ := caInitAt_set_special (tag := 1) hm1
      wp_unfold; refine ⟨hokS, ?_⟩
      have hStep1 : CaStep st st ar ar1 cs cs :=
        ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
      exact (hQ 1#64 st ar1 cs (.special 1) _ (Or.inr rfl) hStep1).1 rfl ⟨by decide, by decide⟩
        (fun _ _ => caFieldScale_zeroA hwf0)
        (fun _ => ⟨fun _ _ hzx hzy => by
            rcases hsp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [caDen] at hzx hzy,
          fun _ _ _ => rfl⟩) (fun _ => ⟨1, rfl⟩) (by framecalc using hstS)) ?_
  intro Js hJs; wp_unfold; refine ⟨caElemSpecBv xv, caReads_load_special hrx, ?_⟩
  fbranch hSpX hNoSpX; · exact hJs () m ⟨rfl, Or.inl (ca_binop_spec_exists hSpX)⟩
  have hnsX := ca_binop_spec_nonneg hxwf hNoSpX
  refine ⟨caElemSpecBv yv, caReads_load_special hry, ?_⟩
  fbranch hSpY hNoSpY; · exact hJs () m ⟨rfl, Or.inr (ca_binop_spec_exists hSpY)⟩
  have hnsY := ca_binop_spec_nonneg hywf hNoSpY
  clear Js hJs hNoSpX hNoSpY
  refine wp_join_group (fun _ m0 => m0 = m ∧ (xv = .rat 0 ∨ yv = .rat 0))
    (fun _ _ m0 ⟨hm0, hz0⟩ => by
      subst m0
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
        (by framecalc using hm : (CaBinPre L st cs res x y xv yv R ⋆ _) m)
      obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har
        (by framecalc using hSl : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ R) m)
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
      dsimp only; wp_unfold
      have hAt0 := sep_mono (P' := CaFullAt st res (.rat 0)) (fun _ h => caInitAt_to_rat0 h) hm1
      have hStep1 : CaStep st st ar ar1 cs cs :=
        ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
      exact (hQ 1#64 st ar1 cs (.rat 0) m1 (Or.inr rfl) hStep1).1 rfl trivial
        (fun _ _ => caFieldScale_zeroA hwf0) (fun _ => ca_mul_zero_den hz0 hnsY)
        (ca_binop_not_special hnsX hnsY) (by framecalc using hAt0)) ?_
  intro Jz hJz
  refine wp_join_group (fun _ m0 => m0 = m) (fun _ _ m0 hm0 => by
    subst m0
    refine wp_join_group (fun _ m1 => m1 = m) (fun _ _ m1 hm1 => by
      subst m1
      refine wp_join_group
        (fun _ m2 => m2 = m ∧ ¬(BitVec.ofNat 64 (caElemFieldIdx xv) = 0#64 ∧
          BitVec.ofNat 64 (caElemFieldIdx yv) = 0#64))
        (fun _ _ m2 ⟨hm2, hNotBothQ⟩ => by
          subst m2
          refine wp_join_group (fun _ m3 => m3 = m) (fun _ _ m3 hm3 => by
            subst m3
            refine wp_join_group (fun _ m4 => m4 = m) (fun _ _ m4 hm4 => by
              subst m4
              obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
                (R := CaBinPre L st cs res x y xv yv R) (by framecalc using hm)
              wp_unfold; refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
                L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar, FA ⋆ CaBinPre L st cs res x y xv yv R, har, by framecalc using hSpA,
                fun fslot mA1 hA1 => ?_⟩
              obtain ⟨ar1, har1, hE1, hmA1⟩ := ca_alloc_to_opt (al := 8) har (by decide) hA1
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar1, caOptReg fslot 8 ⋆ FA ⋆ CaBinPre L st cs res x y xv yv R, har1,
                by framecalc using hmA1, fun lx mA2 hA2 => ?_⟩
              obtain ⟨ar2, har2, hE2, hmA2⟩ := ca_alloc_to_opt (al := 144) har1 (by decide) hA2
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar2, caOptReg lx 144 ⋆ caOptReg fslot 8 ⋆ FA ⋆
                CaBinPre L st cs res x y xv yv R, har2, by framecalc using hmA2,
                fun ly mA3 hA3 => ?_⟩
              obtain ⟨ar3, har3, hE3, hmA3⟩ := ca_alloc_to_opt (al := 144) har2 (by decide) hA3
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar3, caOptReg ly 144 ⋆ caOptReg lx 144 ⋆ caOptReg fslot 8 ⋆ FA ⋆
                CaBinPre L st cs res x y xv yv R, har3, by framecalc using hmA3,
                fun out mA4 hA4 => ?_⟩
              obtain ⟨ar4, har4, hE4, hmA4⟩ := ca_alloc_to_opt (al := 144) har3 (by decide) hA4
              have hE14 : ar.Extends ar4 := ArenaState.Extends.trans hE1
                (ArenaState.Extends.trans hE2 (ArenaState.Extends.trans hE3 hE4))
              have hCtx4 := hReA ar4 (caOptReg fslot 8 ⋆ caOptReg lx 144 ⋆ caOptReg ly 144 ⋆
                caOptReg out 144 ⋆ CaBinPre L st cs res x y xv yv R) mA4 (by framecalc using hmA4)
              clear hSpA hReA FA hA1 hA2 hA3 hA4 hmA1 hmA2 hmA3 hmA4
              have hOom : Q (0#64, ()) mA4 := by
                obtain ⟨ar5, hStep0, hSl⟩ := ca_binop_oom4_retire hst har4 hE14 hCtx4
                exact (hQ 0#64 st ar5 cs (.rat 0) mA4 (Or.inl rfl) hStep0).2 rfl hSl
              wp_unfold
              fbranch hf0 hfNe; · exact hOom
              fbranch hlx0 hlxNe; · exact hOom
              fbranch hly0 hlyNe; · exact hOom
              fbranch hout0 houtNe; · exact hOom
              clear hOom
              obtain ⟨wf0, hReady4⟩ := ca_unp4_ready hfNe hlxNe hlyNe houtNe hCtx4
              have hrx4 := caBinPre_reads_x (by framecalc using hReady4 :
                ((CaCtxFullAt L ctx st ar4 cs ⋆ CaBinPre L st cs res x y xv yv R) ⋆ _) mA4)
              have hry4 := caBinPre_reads_y (by framecalc using hReady4 :
                ((CaCtxFullAt L ctx st ar4 cs ⋆ CaBinPre L st cs res x y xv yv R) ⋆ _) mA4)
              refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx4,
                BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry4, ?_⟩
              have hfxNat : (BitVec.ofNat 64 (caElemFieldIdx xv)).toNat = caElemFieldIdx xv := by
                have := (caElemWf_field_lt hwf0 hxwf).2
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hfyNat : (BitVec.ofNat 64 (caElemFieldIdx yv)).toNat = caElemFieldIdx yv := by
                have := (caElemWf_field_lt hwf0 hywf).2
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine wp_call_spec hJoin ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st, ar4, cs, wf0,
                CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot out ⋆ CaBinPre L st cs res x y xv yv R,
                hst, har4, by rw [hfxNat]; exact (caElemWf_field_lt hwf0 hxwf).1,
                by rw [hfyNat]; exact (caElemWf_field_lt hwf0 hywf).1,
                by framecalc using hReady4, fun rcJ st1 ar5 cs1 fi m5 hrcJ hStepJ => ?_⟩
              have hStep15 : CaStep st st1 ar ar5 cs cs1 :=
                ⟨hStepJ.1, hStepJ.2.1, hStepJ.2.2.1, ArenaState.Extends.trans hE14 hStepJ.2.2.2.1,
                  hStepJ.2.2.2.2.1, hStepJ.2.2.2.2.2.1, hStepJ.2.2.2.2.2.2⟩
              dsimp only; refine ⟨fun h1j hFjoin hm5 => ?_, fun h0j hm5 => ?_⟩
              · subst h1j; fbranch hbadj _hj; · exact absurd hbadj (by decide)
                obtain ⟨f, hfiGet, hfNonQ, hfScale, hfCompat, _, _⟩ := hFjoin
                have hNotQQ : f ≠ .qq := hfNonQ (by
                  by_cases hx0 : BitVec.ofNat 64 (caElemFieldIdx xv) = 0#64
                  · exact Or.inr fun hy0 => hNotBothQ ⟨hx0, hy0⟩
                  · exact Or.inl hx0)
                obtain ⟨hwf1, hfiLt, hfiNat, hldFi, hPreLx⟩ :=
                  ca_binop_prep_lift_lx hStepJ.2.1 hStepJ.2.2.2.2.1 hfiGet hm5
                wp_unfold; refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
                refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
                refine ⟨L, st1, ar5, cs1, xv, f,
                  CaBinPre L st1 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                    CaFullSlot ly ⋆ CaFullSlot out,
                  hStepJ.1, hStepJ.2.2.1, caElemWf_mono_ctx hStepJ.2.2.2.2.1 hxwf,
                  by rw [hfiNat]; exact hfiGet, hPreLx, fun rcLx st2 ar6 lxE m6 hrcLx hPolyLx => ?_⟩
                have hStep16 := CaStep.trans hStep15 ⟨hPolyLx.1, hPolyLx.2.1, hPolyLx.2.2.1,
                  hPolyLx.2.2.2, CaCtxState.Extends.refl cs1, id, id⟩
                dsimp only; refine ⟨fun h1lx hwfLx hNsLx _ hSemLx hm6 => ?_, fun h0lx hm6 => ?_⟩
                · subst h1lx; fbranch hbadlx _hlx; · exact absurd hbadlx (by decide)
                  refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, st2, ar6, cs1, yv, f,
                    CaBinPre L st2 cs1 res x y xv yv R ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                      CaFullAt st2 lx lxE ⋆ CaFullSlot out,
                    hPolyLx.1, hPolyLx.2.2.1, caElemWf_mono_ctx hStepJ.2.2.2.2.1 hywf,
                    by rw [hfiNat]; exact hfiGet, ca_binop_prep_lift_ly hPolyLx.2.1 hm6,
                    fun rcLy st3 ar7 lyE m7 hrcLy hPolyLy => ?_⟩
                  have hStep17 := CaStep.trans hStep16 ⟨hPolyLy.1, hPolyLy.2.1, hPolyLy.2.2.1,
                    hPolyLy.2.2.2, CaCtxState.Extends.refl cs1, id, id⟩
                  dsimp only; refine ⟨fun h1ly hwfLy hNsLy _ hSemLy hm7 => ?_, fun h0ly hm7 => ?_⟩
                  · subst h1ly; fbranch hbadly _hly; · exact absurd hbadly (by decide)
                    obtain ⟨ar8, har8, hE8, hOutH⟩ := ca_binop_prep_out_init hPolyLy.2.2.1
                      hPolyLy.2.1 hm7
                    have hStep18 := CaStep.trans hStep17 ⟨hPolyLy.1, PoolState.Extends.refl st3,
                      har8, hE8, CaCtxState.Extends.refl cs1, id, id⟩
                    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
                    refine ⟨st3, CaCtxFullAt L ctx st3 ar8 cs1 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                      CaFullAt st3 lx lxE ⋆ CaFullAt st3 ly lyE ⋆ CaFullSlot res ⋆ R,
                      hPolyLy.1, by framecalc using hOutH, fun m8 hm8 => ?_⟩
                    dsimp only
                    obtain ⟨hokF, hldFs, hldFk, hldPoly, hstNf, hstMq⟩ :=
                      ca_binop_prep_fkind hfiLt hfiGet (by framecalc using hm8 :
                        (CaInitAt st3 out ⋆ CaCtxFullAt L ctx st3 ar8 cs1 ⋆
                          (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st3 lx lxE ⋆
                           CaFullAt st3 ly lyE ⋆ CaFullSlot res ⋆ R)) m8)
                    obtain ⟨hDenLx, hDenLy, hPoleLy⟩ := ca_binop_lift_sem hwf0 hStepJ.2.2.2.2.1
                      hfxNat hfyNat hfiNat hfCompat hSemLx hSemLy
                    obtain ⟨hNsLx', hFiLx⟩ := hNsLx hnsX; obtain ⟨hNsLy', hFiLy⟩ := hNsLy hnsY
                    rw [hfiNat] at hFiLx hFiLy
                    have hFscale : caFieldScale cs (caElemFieldIdx xv) = 1 →
                        caFieldScale cs (caElemFieldIdx yv) = 1 → f.scale = 1 :=
                      fun hsx hsy => hfScale (by rw [hfxNat]; exact hsx) (by rw [hfyNat]; exact hsy)
                    wp_unfold; refine ⟨hokF, L.fieldsPtr, hldFs, caFieldKindBv f, hldFk, ?_⟩
                    fjoin_vars (inv := fun ok ml => caMulJoinedInv L ctx res fslot lx ly out
                      st ar cs cs1 xv yv fi R ok ml)
                    · rintro ⟨hrcOk, st4, ar9, outE, hStep19, h1ok, h0ok⟩
                      rcases hrcOk with rfl | rfl
                      · fbranch _hok hbadok
                        · obtain ⟨ar10, hStep0, hC10⟩ := ca_binop_retire_oom hStep19 (h0ok rfl)
                          exact (hQ 0#64 st4 ar10 cs1 (.rat 0) _ (Or.inl rfl) hStep0).2 rfl hC10
                        · exact absurd rfl hbadok
                      · fbranch hbadok _hok; · exact absurd hbadok (by decide)
                        obtain ⟨hwfO, hscO, hdenO, hmO⟩ := h1ok rfl
                        refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
                        refine ⟨L, st4, ar9, cs1, outE, cell64 fslot (BitVec.ofNat 64 fi) ⋆
                          CaFullSlot lx ⋆ CaFullSlot ly ⋆ CaFullSlot res ⋆ R,
                          hStep19.1, hStep19.2.2.1, caElemWf_to_reduceWf hwfO,
                          by have h := sep_mono (P' := CaFullReduceAt st4 out outE)
                              (fun _ hx => caFullAt_to_caFullReduceAt hx)
                              (by framecalc using hmO : (CaFullAt st4 out outE ⋆ _) ml)
                             framecalc using h,
                          fun rcR st5 ar10 outR mR hrcR hPolyR => ?_⟩
                        have hStep110 := CaStep.trans hStep19 ⟨hPolyR.1, hPolyR.2.1, hPolyR.2.2.1,
                          hPolyR.2.2.2, CaCtxState.Extends.refl cs1, id, id⟩
                        dsimp only
                        refine ⟨fun h1r hwfR hscR hdenR hpoleR hmR => ?_, fun h0r hmR => ?_⟩
                        · subst h1r; fbranch hbadr _hr; · exact absurd hbadr (by decide)
                          refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                          refine Or.inl ⟨L, st5, ar10, cs1, outR, CaFullAt st5 out outR ⋆
                            (cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullSlot lx ⋆ CaFullSlot ly ⋆ R),
                            hPolyR.1, hPolyR.2.2.1, hwfR,
                            ca_binop_prep_copy_out (by framecalc using hmR),
                            fun rcC ar11 mC hrcC har11 hE11 => ?_⟩
                          dsimp only; refine ⟨fun h1c hmC => ?_, fun h0c hmC => ?_⟩
                          · subst h1c; wp_unfold
                            obtain ⟨ar12, hStepFin, hC12⟩ := ca_binop_retire_copy (m := mC)
                              (R := CaFullAt st5 res outR ⋆ R) hStep110 har11 hE11
                              (by framecalc using hmC)
                            exact (hQ 1#64 st5 ar12 cs1 outR mC (Or.inr rfl) hStepFin).1 rfl hwfR
                              (fun hsx hsy => hscR (hscO hsx hsy))
                              (fun hcomp => ⟨fun zx zy hzx hzy =>
                                  hdenR _ ((hdenO hcomp).1 zx zy hzx hzy),
                                fun zx hzx hbad => by
                                  rcases hbad with ⟨hzxNe, hpy⟩ | ⟨t, rfl⟩
                                  · exact caIsPole_den_none
                                      (hpoleR ((hdenO hcomp).2 zx hzx hzxNe hpy))
                                  · exact absurd rfl (hnsY t)⟩)
                              (ca_binop_not_special hnsX hnsY) (by framecalc using hC12)
                          · subst h0c; wp_unfold
                            obtain ⟨ar12, hStepFin, hC12⟩ := ca_binop_retire_copy (m := mC)
                              (R := CaFullSlot res ⋆ R) hStep110 har11 hE11
                              (by framecalc using hmC)
                            exact (hQ 0#64 st5 ar12 cs1 (.rat 0) mC (Or.inl rfl) hStepFin).2 rfl
                              (by framecalc using hC12)
                        · subst h0r; fbranch _hr hbadr
                          · obtain ⟨ar11, hStepFin, hC11⟩ := ca_binop_retire_oom (m := mR)
                              (res := res) (R := R) hStep110 (by framecalc using hmR)
                            exact (hQ 0#64 st5 ar11 cs1 (.rat 0) mR (Or.inl rfl) hStepFin).2 rfl
                              hC11
                          · exact absurd rfl hbadr
                    · cases hfEq : f with
                      | qq => exact absurd hfEq hNotQQ
                      | nf e0 nfMod =>
                        rw [hfEq] at hfiGet; simp only [caFieldKindBv]
                        obtain ⟨Px, rfl⟩ := ca_elem_of_nf_field hwfLx hNsLx' hFiLx hfiGet
                          hwf1.2.2.2.2.1
                        obtain ⟨Py, rfl⟩ := ca_elem_of_nf_field hwfLy hNsLy' hFiLy hfiGet
                          hwf1.2.2.2.2.1
                        obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
                          (m := storeMem m8 i64 out (BitVec.ofNat 64 fi))
                          (R := cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullAt st3 lx (.nf fi Px) ⋆
                            CaFullAt st3 ly (.nf fi Py) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
                            cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
                            FmpqPolySlot (out + 32#64) ⋆ region (out + 64#64) 80 ⋆
                            CaFullSlot res ⋆ R) (by framecalc using hstNf)
                        have hQpPre := ca_binop_nf_pre_pack hSpP
                        fbranch _hnf hbadnf
                        · wp_unfold; refine ⟨L.polyPtr, hldPoly, ?_⟩
                          refine wp_call_spec hQpMul ?_; dsimp only [vals, Arg.val]
                          refine ⟨L.poolPtr, L.arenaPtr, st3, ar8, Px, Py, _,
                            hPolyLy.1, har8, hQpPre, fun rcQ st4 ar9 mQ hrcQ hPolyQ => ?_⟩
                          dsimp only; refine ⟨fun h1q hmQ => ?_, fun h0q hmQ => ?_⟩
                          · subst h1q; exact hJ 1#64 mQ (caMulJoinedInv_of_nf hStep18 hPolyQ
                              hfiLt hfiGet hMonoP hReP hDenLx hDenLy hPoleLy hmQ)
                          · subst h0q; exact hJ 0#64 mQ (caMulJoinedInv_of_nf_oom hStep18
                              hPolyQ hMonoP hReP hmQ)
                        · exact absurd rfl hbadnf
                      | mpoly es ideal iv sc vp =>
                        rw [hfEq] at hfiGet hFscale; simp only [caFieldKindBv]
                        obtain ⟨Nx, Dx, rfl⟩ := ca_elem_of_mpoly_field hwfLx hNsLx' hFiLx hfiGet
                          hwf1.2.2.2.2.1
                        obtain ⟨Ny, Dy, rfl⟩ := ca_elem_of_mpoly_field hwfLy hNsLy' hFiLy hfiGet
                          hwf1.2.2.2.2.1
                        have hnvNx : Nx.nvars = es.length := by
                          obtain ⟨_, _, _, _, _, h1g, hn1, _⟩ := hwfLx
                          rw [hfiGet] at h1g; cases h1g; exact hn1
                        have hnvEq : Nx.nvars = Ny.nvars := by
                          obtain ⟨_, _, _, _, _, h2g, hn2, _⟩ := hwfLy
                          rw [hfiGet] at h2g; cases h2g; rw [hnvNx, hn2]
                        obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
                          (m := storeMem m8 i64 out (BitVec.ofNat 64 fi))
                          (R := cell64 fslot (BitVec.ofNat 64 fi) ⋆
                            CaFullAt st3 lx (.mpolyQ fi Nx Dx) ⋆
                            CaFullAt st3 ly (.mpolyQ fi Ny Dy) ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆
                            cell64 (out + 8#64) 0#64 ⋆ BigRat.Slot (out + 16#64) ⋆
                            region (out + 32#64) 32 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
                            CaFullSlot res ⋆ R) (by framecalc using hstMq)
                        have hMqPre := ca_binop_mq_pre_pack hSpP
                        fbranch hbadnf _hmp; · exact absurd hbadnf (by decide)
                        wp_unfold; refine ⟨L.polyPtr, hldPoly, ?_⟩
                        refine wp_call_spec hMqMul ?_; dsimp only [vals, Arg.val]
                        refine ⟨L.poolPtr, L.arenaPtr, st3, ar8, ⟨Nx, Dx⟩, ⟨Ny, Dy⟩, _,
                          hPolyLy.1, har8, hnvEq, hMqPre,
                          fun rcQ st4 ar9 resQ mQ hrcQ hPolyQ => ?_⟩
                        dsimp only; refine ⟨fun h1q hnvQ hevQ hpoleQ hmQ => ?_, fun h0q hmQ => ?_⟩
                        · subst h1q; exact hJ 1#64 mQ (caMulJoinedInv_of_mq hStep18 hPolyQ
                            hfiGet hFscale (hnvQ.trans hnvNx) hevQ hpoleQ
                            hMonoP hReP hDenLx hDenLy hPoleLy hmQ)
                        · subst h0q; exact hJ 0#64 mQ (caMulJoinedInv_of_mq_oom hStep18
                            hPolyQ hMonoP hReP hmQ)
                  · subst h0ly; fbranch _hly hbadly
                    · obtain ⟨ar8, hStep0, hC8⟩ := ca_binop_retire_ly_oom hStep17 hm7
                      exact (hQ 0#64 st3 ar8 cs1 (.rat 0) m7 (Or.inl rfl) hStep0).2 rfl hC8
                    · exact absurd rfl hbadly
                · subst h0lx; fbranch _hlx hbadlx
                  · obtain ⟨ar7, hStep0, hC7⟩ := ca_binop_retire_lx_oom hStep16 hm6
                    exact (hQ 0#64 st2 ar7 cs1 (.rat 0) m6 (Or.inl rfl) hStep0).2 rfl hC7
                  · exact absurd rfl hbadlx
              · subst h0j; fbranch _hj hbadj
                · obtain ⟨ar6, hStep0, hC6⟩ := ca_binop_retire_join_oom (m := m5) hStep15
                    (by framecalc using hm5)
                  exact (hQ 0#64 st1 ar6 cs1 (.rat 0) m5 (Or.inl rfl) hStep0).2 rfl hC6
                · exact absurd rfl hbadj) ?_
            intro Jy1 hJy1
            wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry, ?_⟩
            fbranch hy0 hyNz
            · obtain ⟨qy, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hywf hnsY).mp hy0
              obtain ⟨qyn, qyd, hldYn, hldYd, hqyn, hqyd⟩ := caReads_rat_unpack hry
              refine ⟨qyn, hldYn, ?_⟩; fbranch hyn1 hynN1
              · refine ⟨qyd, hldYd, ?_⟩; fbranch hyd1 hydN1
                · have hqy1 : qy = 1 := (bi_one_one_iff_rat_one hqyn hqyd).mp ⟨hyn1, hyd1⟩
                  subst hqy1
                  have hUx := sep_mono (P' := CaUnaryPre L st cs res x xv R)
                    (fun _ h => caBinPre_drop_y_to_unary_x h)
                    (by framecalc using hm : (CaBinPre L st cs res x y xv (.rat 1) R ⋆ _) m)
                  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                  refine Or.inl ⟨L, st, ar, cs, xv, R, hst, har, hxwf, by framecalc using hUx,
                    fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
                  have hStep1 : CaStep st st ar ar1 cs cs :=
                    ⟨hst, PoolState.Extends.refl st, har1, hExt1,
                      CaCtxState.Extends.refl cs, id, id⟩
                  dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
                  · subst h1; wp_unfold
                    exact (hQ 1#64 st ar1 cs xv m1 (Or.inr rfl) hStep1).1 rfl hxwf (fun h _ => h)
                      (fun _ => ⟨fun zx zy hzx hzy => by
                          simp only [caDen] at hzy; cases hzy; rw [hzx]; congr 1
                          rcases zx with ⟨ax, ay⟩
                          simp only [CComplex.cMul, CReal.ofRat_one]; apply Prod.ext <;> grind,
                        fun _ _ hbad => by rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h⟩)
                      (ca_binop_not_special_rat_r hnsX) hm1
                  · subst h0; wp_unfold
                    exact (hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
                · exact hJy1 () m rfl
              · exact hJy1 () m rfl
            · exact hJy1 () m rfl) ?_
          intro Jx1 hJx1
          wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx, ?_⟩
          fbranch hx0 hxNz
          · obtain ⟨qx, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hxwf hnsX).mp hx0
            obtain ⟨qxn, qxd, hldXn, hldXd, hqxn, hqxd⟩ := caReads_rat_unpack hrx
            refine ⟨qxn, hldXn, ?_⟩; fbranch hxn1 hxnN1
            · refine ⟨qxd, hldXd, ?_⟩; fbranch hxd1 hxdN1
              · have hqx1 : qx = 1 := (bi_one_one_iff_rat_one hqxn hqxd).mp ⟨hxn1, hxd1⟩
                subst hqx1
                have hUy := sep_mono (P' := CaUnaryPre L st cs res y yv R)
                  (fun _ h => caBinPre_drop_x_to_unary_y h)
                  (by framecalc using hm : (CaBinPre L st cs res x y (.rat 1) yv R ⋆ _) m)
                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                refine Or.inl ⟨L, st, ar, cs, yv, R, hst, har, hywf, by framecalc using hUy,
                  fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
                have hStep1 : CaStep st st ar ar1 cs cs :=
                  ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
                dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
                · subst h1; wp_unfold
                  exact (hQ 1#64 st ar1 cs yv m1 (Or.inr rfl) hStep1).1 rfl hywf (fun _ h => h)
                    (fun _ => ⟨fun zx zy hzx hzy => by
                        simp only [caDen] at hzx; cases hzx; rw [hzy]; congr 1
                        rcases zy with ⟨bx, by_⟩
                        simp only [CComplex.cMul, CReal.ofRat_one]; apply Prod.ext <;> grind,
                      fun _ _ hbad => by
                        rcases hbad with ⟨_, hpy⟩ | ⟨t, rfl⟩
                        · exact caIsPole_den_none hpy
                        · exact absurd rfl (hnsY t)⟩) (ca_binop_not_special_rat_l hnsY) hm1
                · subst h0; wp_unfold
                  exact (hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
              · exact hJx1 () m rfl
            · exact hJx1 () m rfl
          · exact hJx1 () m rfl) ?_
      intro Jnq hJnq
      wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx, ?_⟩
      fbranch hx0 hxNz
      · refine ⟨BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry, ?_⟩
        fbranch hy0 hyNz
        · obtain ⟨qx, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hxwf hnsX).mp hx0
          obtain ⟨qy, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hywf hnsY).mp hy0
          obtain ⟨ar1, w0, w1, FP, har1, hExt1, hMonoP, hBrPre, hReP⟩ :=
            caBinPre_rat_to_brPre har hm
          refine ⟨L.polyPtr, caCtxFullAt_load_poly (m := m) (by framecalc using hm),
            L.poolPtr, caCtxFullAt_load_pool (m := m) (by framecalc using hm), ?_⟩
          refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
          refine ⟨st, qx, qy, _, hst, trivial, hBrPre, fun rc st1 m1 hrc hPool1 => ?_⟩
          have hStep1 : CaStep st st1 ar ar1 cs cs :=
            ⟨hPool1.1, hPool1.2, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
          dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
          · subst h1
            have hm1' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPool1.2 h)
              (by framecalc using hm1 : (FP st ⋆ _) m1)
            obtain ⟨s0, s1, hAt⟩ := ca_br_post_pack_rat (m' := m1) hReP (by framecalc using hm1')
            wp_unfold; exact ⟨s0, s1, (hQ 1#64 st1 ar1 cs (.rat (qx * qy)) _ (Or.inr rfl) hStep1).1
              rfl trivial (fun _ _ => caFieldScale_zeroA hwf0)
              (fun _ => ⟨fun zx zy hzx hzy => by
                  simp only [caDen] at hzx hzy ⊢; cases hzx; cases hzy; congr 1
                  rw [CReal.ofRat_mul]; simp only [CComplex.cMul]; apply Prod.ext <;> grind,
                fun _ _ hbad => by rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h⟩)
              ca_binop_not_special_rat2 hAt⟩
          · subst h0
            have hm1' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPool1.2 h)
              (by framecalc using hm1 : (FP st ⋆ _) m1)
            obtain ⟨s0, s1, hSl⟩ := ca_br_post_pack_slot (m' := m1) hReP (by framecalc using hm1')
            wp_unfold; exact ⟨s0, s1, (hQ 0#64 st1 ar1 cs (.rat 0) _ (Or.inl rfl) hStep1).2 rfl hSl⟩
        · exact hJnq () m ⟨rfl, fun ⟨_, h⟩ => hyNz h⟩
      · exact hJnq () m ⟨rfl, fun ⟨h, _⟩ => hxNz h⟩) ?_
    intro Jnz hJnz
    wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx yv), caReads_load_field hnsY hry, ?_⟩
    fbranch hy0 hyNz
    · obtain ⟨qy, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hywf hnsY).mp hy0
      obtain ⟨qyn, _, hldYn, _, hqyn, _⟩ := caReads_rat_unpack hry
      refine ⟨qyn, hldYn, ?_⟩; fbranch hynZ hynNz
      · have hqy0 : qy = 0 := (bi_zero_iff_rat_zero hqyn).mp hynZ; subst hqy0
        exact hJz () m ⟨rfl, Or.inr rfl⟩
      · exact hJnz () m rfl
    · exact hJnz () m rfl) ?_
  intro Jcy hJcy
  wp_unfold; refine ⟨BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx, ?_⟩
  fbranch hx0 hxNz
  · obtain ⟨qx, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hxwf hnsX).mp hx0
    obtain ⟨qxn, _, hldXn, _, hqxn, _⟩ := caReads_rat_unpack hrx
    refine ⟨qxn, hldXn, ?_⟩; fbranch hxnZ hxnNz
    · have hqx0 : qx = 0 := (bi_zero_iff_rat_zero hqxn).mp hxnZ; subst hqx0
      exact hJz () m ⟨rfl, Or.inl rfl⟩
    · exact hJcy () m rfl
  · exact hJcy () m rfl

/-! ## 20. `ca_inv_quad_monomial_fast_wp` (Fn 20) & Algebra / Shallow-Copy Helpers -/

private theorem evalMonomialCAux_all_zero (env : Nat → CComplex) :
    ∀ (base : Nat) (exps : List Nat),
      (∀ j, j < exps.length → exps[j]? = some 0) →
      evalMonomialCAux env base exps = (1, 0)
  | _, [], _ => rfl
  | base, e :: es, hz => by
    have he0 : e = 0 := Option.some.inj (hz 0 (by simp))
    subst he0
    have hrest : evalMonomialCAux env (base + 1) es = (1, 0) :=
      evalMonomialCAux_all_zero env (base + 1) es fun j hj => by
        simpa using hz (j + 1) (by simp; omega)
    simp only [evalMonomialCAux, caComplexPow, hrest, cMul_one_pair]

private theorem evalMonomialCAux_single (env : Nat → CComplex) :
    ∀ (base : Nat) (exps : List Nat) (k : Nat),
      k < exps.length → exps[k]? = some 1 →
      (∀ j, j < exps.length → j ≠ k → exps[j]? = some 0) →
      evalMonomialCAux env base exps = env (base + k)
  | _, [], _, hk, _, _ => nomatch hk
  | base, e :: es, 0, _, hk1, hz => by
    have he1 : e = 1 := Option.some.inj hk1
    subst he1
    have hrest : evalMonomialCAux env (base + 1) es = (1, 0) :=
      evalMonomialCAux_all_zero env (base + 1) es fun j hj => by
        simpa using hz (j + 1) (by simp; omega) (by omega)
    simp only [evalMonomialCAux, caComplexPow, one_cMul_pair, hrest, cMul_one_pair, Nat.add_zero]
  | base, e :: es, k + 1, hk, hk1, hz => by
    have he0 : e = 0 := Option.some.inj (hz 0 (by simp) (by omega))
    subst he0
    have hrec := evalMonomialCAux_single env (base + 1) es k (by simp at hk; omega)
      (by simpa using hk1) (fun j hj hne => by
        simpa using hz (j + 1) (by simp; omega) (by omega))
    simp only [evalMonomialCAux, caComplexPow, one_cMul_pair, hrec,
      show base + 1 + k = base + (k + 1) by omega]

private theorem evalMpolyC_single_var (nv : Nat) (c : Int) (exps : List Nat) (sv : Nat)
    (env : Nat → CComplex) (hsv : sv < exps.length) (h1 : exps[sv]? = some 1)
    (h0 : ∀ j, j < exps.length → j ≠ sv → exps[j]? = some 0) :
    evalMpolyC ⟨nv, [⟨c, exps⟩]⟩ env = CComplex.cMul (CReal.ofRat (c : Rat), 0) (env sv) := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, zero_cAdd_pair]
  rw [evalMonomialCAux_single env 0 exps sv hsv h1 h0, Nat.zero_add]

private theorem evalMpolyC_mpolyOne (nv : Nat) (env : Nat → CComplex) :
    evalMpolyC (mpolyOne nv) env = (1, 0) := by
  simp only [mpolyOne, evalMpolyC, List.foldl_cons, List.foldl_nil, zero_cAdd_pair]
  rw [evalMonomialCAux_zeros env nv]
  simp only [cMul_one_pair, show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one]

private theorem evalZPolyC_quad_sq {c0 : Int} {z : CComplex}
    (hev : evalZPolyC [c0, 0, 1] z = (0, 0)) :
    CComplex.cMul z z = (CReal.ofRat ((-c0 : Int) : Rat), 0) := by
  rcases z with ⟨zx, zy⟩
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  have h1 : ((1 : Int) : Rat) = 1 := rfl
  have hn : ((-c0 : Int) : Rat) = -(c0 : Rat) := by grind
  simp only [evalZPolyC, h0, h1, hn, CReal.ofRat_zero, CReal.ofRat_one, CReal.ofRat_neg,
    CComplex.cAdd, CComplex.cMul, Prod.mk.injEq] at hev ⊢
  constructor <;> grind

theorem cReal_ofRat_ne_zero {q : Rat} (hq : q ≠ 0) : CReal.ofRat q ≠ 0 := by
  intro h0
  have h1 : CReal.ofRat q = CReal.ofRat 0 := by rwa [CReal.ofRat_zero]
  by_cases hlt : q < 0
  · have := (cReal_ofRat_lt_iff q 0).mpr hlt; rw [h1] at this; grind
  · have hgt : 0 < q := by grind
    have := (cReal_ofRat_lt_iff 0 q).mpr hgt; rw [h1] at this; grind

private theorem cComplex_mul_ne_zero {a b : CComplex} (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    CComplex.cMul a b ≠ (0, 0) := by
  intro h0
  have h1 : CComplex.cMul (caComplexInv a) (CComplex.cMul a b) = (0, 0) := by
    rw [h0, CComplex.cMul_comm, zero_cMul_pair]
  rw [← CComplex.cMul_assoc, cComplex_cInv_mul_self ha, one_cMul_pair] at h1
  exact hb h1

private theorem ca_quad_inv_algebra {c d : Int} {z dz : CComplex}
    (hc : c ≠ 0) (hd : d ≠ 0) (hsq : CComplex.cMul z z = (CReal.ofRat (d : Rat), 0))
    (hdz : dz ≠ (0, 0)) :
    CComplex.cMul (CReal.ofRat (c : Rat), 0) z ≠ (0, 0) ∧
    caComplexDiv (CComplex.cMul (CReal.ofRat (c : Rat), 0) z) dz ≠ (0, 0) ∧
    CComplex.cMul (CComplex.cMul dz z) (CReal.ofRat (1 / ((c * d : Int) : Rat)), 0) =
      caComplexInv (caComplexDiv (CComplex.cMul (CReal.ofRat (c : Rat), 0) z) dz) := by
  have hcR : (c : Rat) ≠ 0 := by exact_mod_cast hc
  have hdR : (d : Rat) ≠ 0 := by exact_mod_cast hd
  have hcdR : ((c * d : Int) : Rat) ≠ 0 := by exact_mod_cast Int.mul_ne_zero hc hd
  have hcC : (CReal.ofRat (c : Rat), (0 : CReal)) ≠ (0, 0) := fun h =>
    cReal_ofRat_ne_zero hcR (congrArg Prod.fst h)
  have hdC : (CReal.ofRat (d : Rat), (0 : CReal)) ≠ (0, 0) := fun h =>
    cReal_ofRat_ne_zero hdR (congrArg Prod.fst h)
  have hzNe : z ≠ (0, 0) := by
    intro hz0; subst hz0; rw [zero_cMul_pair] at hsq; exact hdC hsq.symm
  have hczNe : CComplex.cMul (CReal.ofRat (c : Rat), 0) z ≠ (0, 0) :=
    cComplex_mul_ne_zero hcC hzNe
  have hdivNe : caComplexDiv (CComplex.cMul (CReal.ofRat (c : Rat), 0) z) dz ≠ (0, 0) := by
    intro h0
    have := cComplex_cDiv_mul_cancel (z := CComplex.cMul (CReal.ofRat (c : Rat), 0) z) hdz
    rw [h0, zero_cMul_pair] at this; exact hczNe this.symm
  refine ⟨hczNe, hdivNe, ?_⟩
  have hprod : CComplex.cMul (caComplexDiv (CComplex.cMul (CReal.ofRat (c : Rat), 0) z) dz)
      (CComplex.cMul (CComplex.cMul dz z) (CReal.ofRat (1 / ((c * d : Int) : Rat)), 0)) =
      (1, 0) := by
    have hstep1 : CComplex.cMul (caComplexDiv (CComplex.cMul (CReal.ofRat (c : Rat), 0) z) dz)
        (CComplex.cMul dz z) =
        CComplex.cMul (CReal.ofRat (c : Rat), 0) (CReal.ofRat (d : Rat), 0) := by
      rw [← CComplex.cMul_assoc, cComplex_cDiv_mul_cancel hdz, CComplex.cMul_assoc, hsq]
    rw [← CComplex.cMul_assoc, hstep1]
    have hcdEq : CComplex.cMul (CReal.ofRat (c : Rat), 0) (CReal.ofRat (d : Rat), 0) =
        (CReal.ofRat ((c * d : Int) : Rat), 0) := by
      have hmR : ((c * d : Int) : Rat) = (c : Rat) * (d : Rat) := by grind
      rw [hmR, CReal.ofRat_mul]; simp only [CComplex.cMul]; apply Prod.ext <;> grind
    rw [hcdEq]
    have hinvR : ((c * d : Int) : Rat) * (1 / ((c * d : Int) : Rat)) = 1 := by grind
    simp only [CComplex.cMul]
    apply Prod.ext
    · rw [← CReal.ofRat_mul, hinvR, CReal.ofRat_one]; grind
    · grind
  have hinv := congrArg (CComplex.cMul
      (caComplexInv (caComplexDiv (CComplex.cMul (CReal.ofRat (c : Rat), 0) z) dz))) hprod
  rw [← CComplex.cMul_assoc, cComplex_cInv_mul_self hdivNe, one_cMul_pair, cMul_one_pair] at hinv
  exact hinv

theorem caElemWf_mpolyQ_one {cs : CaCtxState} {fi : Nat} {Nx Dx : FmpzMpoly}
    (hxwf : CaElemWf cs (.mpolyQ fi Nx Dx)) :
    CaElemWf cs (.mpolyQ fi Dx (mpolyOne Dx.nvars)) := by
  obtain ⟨es, id, iv, sc, vp, hget, hnvN, hnvD, hcan, _, hu32D⟩ := hxwf
  have honeCan : mpolyIsCanonical (mpolyOne Dx.nvars) := by
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [mpolyOne, List.mem_singleton] at ht; subst ht
      exact ⟨show (1 : Int) ≠ 0 by decide, List.length_replicate⟩
    · simp [mpolyOne, mpolyTermsSorted]
  have honeU32 : mpolyExpsU32 (mpolyOne Dx.nvars).terms := by
    intro t ht e he
    simp only [mpolyOne, List.mem_singleton] at ht; subst ht
    simp only [List.mem_replicate] at he; omega
  refine ⟨es, id, iv, sc, vp, hget, hnvD, hnvD, ?_, hu32D, honeU32⟩
  refine ⟨rfl, hcan.2.2.1, honeCan, by simp [mpolyOne], fun h => by
    exact absurd h hcan.2.2.2.1, by simp [mpolyOne]⟩

theorem ca_rat_inv_eq_div {q : Rat} (hq : q ≠ 0) :
    ((q.den : Int) : Rat) / ((q.num : Int) : Rat) = 1 / q := by
  have hqEq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    have h0 := (Rat.num_divInt_den q).symm
    rwa [Rat.divInt_eq_div] at h0
  have hqd : ((q.den : Int) : Rat) ≠ 0 := by
    have : q.den ≠ 0 := q.den_nz; exact_mod_cast this
  have hqn : (q.num : Rat) ≠ 0 := by
    intro h0; exact hq (by rw [hqEq, h0]; grind)
  rw [hqEq]; grind

theorem ca_nf_inv_algebra {a b : CComplex} (h : CComplex.cMul a b = (1, 0)) :
    a ≠ (0, 0) ∧ b = caComplexInv a := by
  have ha : a ≠ (0, 0) := by
    intro h0; subst h0; rw [zero_cMul_pair] at h
    have := congrArg Prod.fst h
    exact cReal_ofRat_ne_zero (by decide : (1 : Rat) ≠ 0)
      (by simpa [CReal.ofRat_one] using this.symm)
  refine ⟨ha, ?_⟩
  have h2 := congrArg (CComplex.cMul (caComplexInv a)) h
  rw [← CComplex.cMul_assoc, cComplex_cInv_mul_self ha, one_cMul_pair, cMul_one_pair] at h2
  exact h2

theorem fmpzMpolyAt_unpack_reads {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hm : FmpzMpolyReads st m p P) :
    ∃ (cPtr ePtr : BitVec 64) (hs cTail : List (BitVec 64)) (eTail : List (BitVec 32)),
      mpolyIsCanonical P ∧ mpolyExpsU32 P.terms ∧ hs.length = P.terms.length ∧
      let alloc := hs.length + cTail.length
      alloc < 2 ^ 56 ∧ eTail.length = cTail.length * P.nvars ∧
      BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 8#64) = some ePtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) ∧
      loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 alloc) ∧
      loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
      (∀ (i : Nat) (hi : i < hs.length),
        loadVal m i64 (cPtr + BitVec.ofNat 64 i * 8#64) = some (hs[i]'hi)) ∧
      (∀ (j : Nat) (hj : j < (mpolyEncodeExps P.terms).length),
        loadVal m i32 (ePtr + BitVec.ofNat 64 j * 4#64) =
          some ((mpolyEncodeExps P.terms)[j]'hj)) := by
  obtain ⟨mSub, hsub, cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hhs, halloc, het, hden, hAt⟩ := hm
  refine ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hhs, halloc, het, hden,
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    fun i hi => ?_, fun j hj => ?_⟩
  · have hi' : i < (hs ++ cTail).length := by simp; omega
    have hld := loadVal_array64 (i := i) hi' (by framecalc using hAt : (array64 cPtr _ ⋆ _) mSub)
    rw [List.getElem_append_left hi, ← bv64_mul_nat_ofNat 8 i] at hld
    exact loadVal_of_memSub hsub hld
  · have hj' : j < (mpolyEncodeExps P.terms ++ eTail).length := by simp; omega
    have hld := loadVal_array (t := i32) (by decide) (i := j) hj'
      (by framecalc using hAt : (array (t := i32) ePtr _ ⋆ _) mSub)
    rw [List.getElem_append_left hj] at hld
    have hmul : BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 j * 4#64 :=
      (bv64_mul_nat_ofNat 4 j).symm
    rw [show Ty.bytes i32 = 4 from rfl, hmul] at hld
    exact loadVal_of_memSub hsub hld

theorem caCtxFullAt_load_mpoly_ext_idx {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi sv : Nat}
    {es : List Nat} {id : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hget : cs.fields[fi]? = some (.mpoly es id iv sc vp)) (hsv : sv < es.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) = some extPtr ∧
      loadVal m i64 (extPtr + BitVec.ofNat 64 sv * 8#64) = some (BitVec.ofNat 64 (es[sv]'hsv)) := by
  have hfi : fi < cs.fields.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caFieldArrayAt_split_idx hfi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  have hfEq : cs.fields[fi]'hfi = .mpoly es id iv sc vp :=
    Option.some.inj ((List.getElem?_eq_getElem hfi).symm.trans hget)
  rw [hfEq] at hSp
  obtain ⟨mF, mRest, rfl, hd, ⟨extPtr, idealPtr, hSc, icap, _, _, _, hFm⟩, _⟩ := sep_iff.mp hSp
  refine ⟨extPtr,
    loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hFm)), ?_⟩
  have hld := loadVal_array64 (xs := es.map (BitVec.ofNat 64)) (i := sv)
    (by rw [List.length_map]; exact hsv)
    (by framecalc using hFm : (array64 extPtr _ ⋆ _) mF)
  rw [List.getElem_map, ← bv64_mul_nat_ofNat 8 sv] at hld
  exact loadVal_of_memSub (memSub_union_left hd) hld

theorem caCtxFullAt_load_ext_qqbar_poly {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {eidx : Nat}
    (hlt : eidx < cs.exts.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * eidx)) =
      some (caExtTag (cs.exts[eidx]'hlt).kind) ∧
    (∀ P z, (cs.exts[eidx]'hlt).kind = .qqbar P z →
      ∃ (cPtr : BitVec 64) (hs : List (BitVec 64)),
        hs.length = P.length ∧ BigIntListDenotes st hs P ∧
        loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * eidx) + 32#64) = some cPtr ∧
        loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * eidx) + 40#64) =
          some (BitVec.ofNat 64 P.length) ∧
        ∀ (i : Nat) (hi : i < hs.length),
          loadVal m i64 (cPtr + BitVec.ofNat 64 i * 8#64) = some (hs[i]'hi)) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caExtArrayAt_split_idx hlt
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, mRest, rfl, hd, ⟨hash, aux, hEm⟩, _⟩ := sep_iff.mp hSp
  refine ⟨loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hEm)),
    fun P z hk => ?_⟩
  rw [hk] at hEm; dsimp only at hEm
  obtain ⟨mP, mRest2, hu2, hd2, ⟨_, cPtr, hs, tail, hhs, _, hden, hPm⟩, _⟩ := sep_iff.mp
    (by framecalc using hEm : (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * eidx) + 32#64) P ⋆
      _) mE)
  have hsubP : memSub mP (mE.union mRest) :=
    memSub_trans (by rw [← hu2]; exact memSub_union_left hd2) (memSub_union_left hd)
  have ha40 : L.extsPtr + BitVec.ofNat 64 (224 * eidx) + 32#64 + 8#64 =
      L.extsPtr + BitVec.ofNat 64 (224 * eidx) + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨cPtr, hs, hhs, hden,
    loadVal_of_memSub hsubP (loadVal_cell64 (by framecalc using hPm)),
    by rw [← ha40]; exact loadVal_of_memSub hsubP (loadVal_cell64 (by framecalc using hPm)),
    fun i hi => ?_⟩
  have hld := loadVal_array64 (xs := hs ++ tail) (i := i) (by rw [List.length_append]; omega)
    (by framecalc using hPm : (array64 cPtr _ ⋆ _) mP)
  rw [List.getElem_append_left hi, ← bv64_mul_nat_ofNat 8 i] at hld
  exact loadVal_of_memSub hsubP hld

@[expose] def NumQOwned (st : PoolState) (p : BitVec 64) (fi nv : Nat)
    (dc de dl da : BitVec 64) : Mem 64 → Prop :=
  cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
  region (p + 32#64) 32 ⋆ cell64 (p + 64#64) dc ⋆ cell64 (p + 72#64) de ⋆
  cell64 (p + 80#64) dl ⋆ cell64 (p + 88#64) da ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 nv) ⋆
  FmpzMpolyAt st (p + 104#64) (mpolyOne nv)

theorem NumQOwned.mono {st st' : PoolState} {p dc de dl da : BitVec 64} {fi nv : Nat}
    {m : Mem 64} (hExt : st.Extends st') (h : NumQOwned st p fi nv dc de dl da m) :
    NumQOwned st' p fi nv dc de dl da m := by
  unfold NumQOwned at h ⊢
  have h1 := sep_mono (P' := BigRat.AtRat st' (p + 16#64) 0) (fun _ hb => BigRat.AtRat.mono hExt hb)
    (by framecalc using h : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  have h2 := sep_mono (P' := FmpzMpolyAt st' (p + 104#64) (mpolyOne nv))
    (fun _ hm => FmpzMpolyAt.mono hExt hm)
    (by framecalc using h1 : (FmpzMpolyAt st (p + 104#64) (mpolyOne nv) ⋆ _) m)
  framecalc using h2

theorem numQOwned_to_fullSlot {st : PoolState} {p dc de dl da : BitVec 64} {fi nv : Nat}
    {m : Mem 64} (h : NumQOwned st p fi nv dc de dl da m) : CaFullSlot p m := by
  unfold NumQOwned at h
  have hbr := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ hb => bigRatAtRat_to_slot hb)
    (by framecalc using h : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  obtain ⟨mMp, mRest, rfl, hdM,
      ⟨cPtr, ePtr, hs, cTail, eTail, _, _, _, halloc, _, _, hAt⟩, hRest⟩ :=
    sep_iff.mp (by framecalc using hbr : (FmpzMpolyAt st (p + 104#64) (mpolyOne nv) ⋆ _) m)
  obtain ⟨D, hD0⟩ := withDom_intro
    (R := cell64 (p + 104#64) cPtr ⋆ cell64 (p + 104#64 + 8#64) ePtr ⋆
      cell64 (p + 104#64 + 16#64) (BitVec.ofNat 64 (mpolyOne nv).terms.length) ⋆
      cell64 (p + 104#64 + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
      cell64 (p + 104#64 + 32#64) (BitVec.ofNat 64 (mpolyOne nv).nvars))
    (by framecalc using hAt :
      ((array64 cPtr (hs ++ cTail) ⋆
        array (t := i32) ePtr (mpolyEncodeExps (mpolyOne nv).terms ++ eTail)) ⋆ _) mMp)
  have hDD := withDom_toMemDom hD0
  have hArr10 : (array64 (p + 64#64) [dc, de, dl, da, BitVec.ofNat 64 nv, cPtr, ePtr,
      BitVec.ofNat 64 (mpolyOne nv).terms.length, BitVec.ofNat 64 (hs.length + cTail.length),
      BitVec.ofNat 64 (mpolyOne nv).nvars] ⋆
      (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
       region (p + 32#64) 32 ⋆ MemDom D)) (mMp.union mRest) := by
    have h0 := sep_iff.mpr ⟨mMp, mRest, rfl, hdM, hDD, hRest⟩
    simp only [array64]; framecalc using h0
  have hR80 := sep_mono (P' := region (p + 64#64) 80)
    (fun _ ha => array64_to_region (by simp) ha) hArr10
  have r0 := sep_mono (P' := region p 8) (fun _ hc => cell64_to_region hc)
    (by framecalc using hR80 : (cell64 p (BitVec.ofNat 64 fi) ⋆ _) (mMp.union mRest))
  have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ hc => cell64_to_region hc)
    (by framecalc using r0 : (cell64 (p + 8#64) 0#64 ⋆ _) (mMp.union mRest))
  have r2 := sep_mono (P' := region (p + 16#64) 16) (fun _ hb => bigRatSlot_to_region16 hb)
    (by framecalc using r1 : (BigRat.Slot (p + 16#64) ⋆ _) (mMp.union mRest))
  have rm1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
    (by framecalc using r2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) (mMp.union mRest))
  have rm2 := region_merge_step (p := p) (a := 16) (b := 16) (by decide)
    (by framecalc using rm1 : (region p 16 ⋆ region (p + 16#64) 16 ⋆ _) (mMp.union mRest))
  have rm3 := region_merge_step (p := p) (a := 32) (b := 32) (by decide)
    (by framecalc using rm2 : (region p 32 ⋆ region (p + 32#64) 32 ⋆ _) (mMp.union mRest))
  have rm4 := region_merge_step (p := p) (a := 64) (b := 80) (m := mMp.union mRest) (by decide)
    (by framecalc using rm3 : (region p 64 ⋆ region (p + 64#64) 80 ⋆ MemDom D) (mMp.union mRest))
  exact ⟨D, by simpa only [CaHdrSlot] using rm4⟩

private theorem ca_shallow_mpoly_reads {st : PoolState} {q s dc de dl da : BitVec 64}
    {P : FmpzMpoly} {mHdr mSrc mAll : Mem 64}
    (hHdr : (cell64 q dc ⋆ cell64 (q + 8#64) de ⋆ cell64 (q + 16#64) dl ⋆
      cell64 (q + 24#64) da ⋆ cell64 (q + 32#64) (BitVec.ofNat 64 P.nvars)) mHdr)
    (hSrc : FmpzMpolyAt st s P mSrc)
    (hdc : loadVal mSrc i64 s = some dc) (hde : loadVal mSrc i64 (s + 8#64) = some de)
    (hdl : loadVal mSrc i64 (s + 16#64) = some dl) (hda : loadVal mSrc i64 (s + 24#64) = some da)
    (hd : mHdr.inter mSrc = ∅) (hsubH : memSub mHdr mAll) (hsubS : memSub mSrc mAll) :
    FmpzMpolyReads st mAll q P := by
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hhs, halloc, het, hden, hAt⟩ := hSrc
  have hcEq : cPtr = dc :=
    Option.some.inj ((loadVal_cell64 (by framecalc using hAt)).symm.trans hdc)
  have heEq : ePtr = de :=
    Option.some.inj ((loadVal_cell64 (by framecalc using hAt)).symm.trans hde)
  have hlEq : BitVec.ofNat 64 P.terms.length = dl :=
    Option.some.inj ((loadVal_cell64 (by framecalc using hAt)).symm.trans hdl)
  have haEq : BitVec.ofNat 64 (hs.length + cTail.length) = da :=
    Option.some.inj ((loadVal_cell64 (by framecalc using hAt)).symm.trans hda)
  subst hcEq; subst heEq; subst hlEq; subst haEq
  obtain ⟨mArr, mSH, huS, hdS, hArr, _⟩ := sep_iff.mp
    (by framecalc using hAt :
      ((array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) ⋆
       _) mSrc)
  have hsubA : memSub mArr mSrc := by rw [← huS]; exact memSub_union_left hdS
  have hdHA : mHdr.inter mArr = ∅ := by
    rw [inter_eq]; ext k; simp only [getElem?_inter]
    by_cases hk : k ∈ mArr
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk)
      have hsV : mSrc[k]? = some v := hsubA k v hv
      have hnH : mHdr[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmH =>
        (eq_empty_iff_forall_not_mem.mp hd k) (by
          rw [inter_eq, mem_inter_iff]
          exact ⟨hmH, Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsV]; rfl)⟩)
      simp only [hk, ↓reduceIte, hnH, getElem?_empty]
    · simp only [hk, ↓reduceIte, getElem?_empty]
  have hsubU : memSub (mHdr.union mArr) mAll := by
    intro k v hk; simp only [union_eq, getElem?_union] at hk
    cases ha : mArr[k]? with
    | some w => rw [ha] at hk; cases hk; exact hsubS k v (hsubA k v ha)
    | none => rw [ha] at hk; dsimp only [Option.or] at hk; exact hsubH k v hk
  refine ⟨mHdr.union mArr, hsubU, cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hhs, halloc, het, hden,
    ?_⟩
  have h0 := sep_iff.mpr ⟨mHdr, mArr, rfl, hdHA, hHdr, hArr⟩; framecalc using h0

theorem ca_store5_mpoly_hdr {p w0 w1 w2 w3 w4 v0 v1 v2 v3 v4 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (p + 64#64) w0 ⋆ cell64 (p + 72#64) w1 ⋆ cell64 (p + 80#64) w2 ⋆
      cell64 (p + 88#64) w3 ⋆ cell64 (p + 96#64) w4 ⋆ F) m) :
    let m1 := storeMem m i64 (p + 64#64) v0
    let m2 := storeMem m1 i64 (p + 72#64) v1
    let m3 := storeMem m2 i64 (p + 80#64) v2
    let m4 := storeMem m3 i64 (p + 88#64) v3
    let m5 := storeMem m4 i64 (p + 96#64) v4
    storeOk m i64 (p + 64#64) ∧ storeOk m1 i64 (p + 72#64) ∧ storeOk m2 i64 (p + 80#64) ∧
    storeOk m3 i64 (p + 88#64) ∧ storeOk m4 i64 (p + 96#64) ∧
    (∃ mF, F mF ∧ memSub mF m ∧ memSub mF m1 ∧ memSub mF m2 ∧ memSub mF m3 ∧
      memSub mF m4 ∧ memSub mF m5) ∧
    (cell64 (p + 64#64) v0 ⋆ cell64 (p + 72#64) v1 ⋆ cell64 (p + 80#64) v2 ⋆
      cell64 (p + 88#64) v3 ⋆ cell64 (p + 96#64) v4 ⋆ F) m5 := by
  obtain ⟨mA, mF, hu0, hd0, hA, hF⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 (p + 64#64) w0 ⋆ cell64 (p + 72#64) w1 ⋆ cell64 (p + 80#64) w2 ⋆
        cell64 (p + 88#64) w3 ⋆ cell64 (p + 96#64) w4) ⋆ F) m)
  obtain ⟨hok0, hst0⟩ := store_cell64 v0
    (by framecalc using hA : (cell64 (p + 64#64) w0 ⋆ _) mA)
  obtain ⟨hok1, hst1⟩ := store_cell64 v1
    (by framecalc using hst0 : (cell64 (p + 72#64) w1 ⋆ _) (storeMem mA i64 (p + 64#64) v0))
  obtain ⟨hok2, hst2⟩ := store_cell64 v2
    (by framecalc using hst1 : (cell64 (p + 80#64) w2 ⋆ _)
      (storeMem (storeMem mA i64 (p + 64#64) v0) i64 (p + 72#64) v1))
  obtain ⟨hok3, hst3⟩ := store_cell64 v3
    (by framecalc using hst2 : (cell64 (p + 88#64) w3 ⋆ _)
      (storeMem (storeMem (storeMem mA i64 (p + 64#64) v0) i64 (p + 72#64) v1)
        i64 (p + 80#64) v2))
  obtain ⟨hok4, hst4⟩ := store_cell64 v4
    (by framecalc using hst3 : (cell64 (p + 96#64) w4 ⋆ _)
      (storeMem (storeMem (storeMem (storeMem mA i64 (p + 64#64) v0) i64 (p + 72#64) v1)
        i64 (p + 80#64) v2) i64 (p + 88#64) v3))
  have hEq0 : (Eq mA ⋆ Eq mF) m := sep_iff.mpr ⟨mA, mF, hu0, hd0, rfl, rfl⟩
  have hEq1 := storeMem_frame hEq0 hok0 v0
  have hEq2 := storeMem_frame hEq1 hok1 v1
  have hEq3 := storeMem_frame hEq2 hok2 v2
  have hEq4 := storeMem_frame hEq3 hok3 v3
  have hEq5 := storeMem_frame hEq4 hok4 v4
  have hsubEq : ∀ {mX M : Mem 64}, (Eq mX ⋆ Eq mF) M → memSub mF M := fun h => by
    obtain ⟨_, m2, hu, _, _, rfl⟩ := sep_iff.mp h; rw [← hu]; exact memSub_union_right
  refine ⟨storeOk_frame hEq0 hok0, storeOk_frame hEq1 hok1, storeOk_frame hEq2 hok2,
    storeOk_frame hEq3 hok3, storeOk_frame hEq4 hok4,
    ⟨mF, hF, hsubEq hEq0, hsubEq hEq1, hsubEq hEq2, hsubEq hEq3, hsubEq hEq4, hsubEq hEq5⟩, ?_⟩
  obtain ⟨_, _, hu5, hd5, rfl, rfl⟩ := sep_iff.mp hEq5
  have hTot := sep_iff.mpr ⟨_, mF, hu5, hd5, hst4, hF⟩; framecalc using hTot

theorem ca_init_num_q_store3 {st : PoolState} {p : BitVec 64} {fi nv : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaInitAt st p ⋆ F) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 fi)
    let m2 := storeMem m1 i64 (p + 96#64) (BitVec.ofNat 64 nv)
    let m3 := storeMem m2 i64 (p + 136#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 96#64) ∧ storeOk m2 i64 (p + 136#64) ∧
    (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
     region (p + 32#64) 32 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
     cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 0#64 ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 nv) ⋆
     (fun m0 => ∃ c e : BitVec 64,
       (cell64 (p + 104#64) c ⋆ cell64 (p + 104#64 + 8#64) e ⋆
        cell64 (p + 104#64 + 16#64) 0#64 ⋆ cell64 (p + 104#64 + 24#64) 0#64 ⋆
        cell64 (p + 104#64 + 32#64) (BitVec.ofNat 64 nv)) m0) ⋆ F) m3 := by
  unfold CaInitAt at hm
  have hr32 := sep_mono (P' := region (p + 32#64) 32)
    (fun m0 ⟨cPtr, hd, hf⟩ =>
      array64_to_region (by simp)
        (by simp only [array64]; framecalc using hf :
          array64 (p + 32#64) [cPtr, hd, 0#64, 0#64] m0))
    (by framecalc using hm : (FmpqPolyEmptySlot (p + 32#64) ⋆ _) m)
  obtain ⟨hok0, hst0⟩ := store_cell64 (BitVec.ofNat 64 fi)
    (by framecalc using hr32 : (cell64 p 0#64 ⋆ _) m)
  obtain ⟨hok1, hst1⟩ := store_cell64 (BitVec.ofNat 64 nv)
    (by framecalc using hst0 : (cell64 (p + 96#64) 0#64 ⋆ _)
      (storeMem m i64 p (BitVec.ofNat 64 fi)))
  obtain ⟨hok2, hst2⟩ := store_cell64 (BitVec.ofNat 64 nv)
    (by framecalc using hst1 : (cell64 (p + 136#64) 0#64 ⋆ _)
      (storeMem (storeMem m i64 p (BitVec.ofNat 64 fi)) i64 (p + 96#64) (BitVec.ofNat 64 nv)))
  refine ⟨hok0, hok1, hok2, ?_⟩
  have h5 : ((cell64 (p + 104#64) 0#64 ⋆ cell64 (p + 104#64 + 8#64) 0#64 ⋆
      cell64 (p + 104#64 + 16#64) 0#64 ⋆ cell64 (p + 104#64 + 24#64) 0#64 ⋆
      cell64 (p + 104#64 + 32#64) (BitVec.ofNat 64 nv)) ⋆
      (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
       region (p + 32#64) 32 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
       cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 0#64 ⋆
       cell64 (p + 96#64) (BitVec.ofNat 64 nv) ⋆ F))
      (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 fi)) i64 (p + 96#64)
        (BitVec.ofNat 64 nv)) i64 (p + 136#64) (BitVec.ofNat 64 nv)) := by
    rw [show p + 104#64 + 8#64 = p + 112#64 by rw [BitVec.add_assoc]; rfl,
        show p + 104#64 + 16#64 = p + 120#64 by rw [BitVec.add_assoc]; rfl,
        show p + 104#64 + 24#64 = p + 128#64 by rw [BitVec.add_assoc]; rfl,
        show p + 104#64 + 32#64 = p + 136#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hst2
  have h5' := sep_mono
    (P' := fun m0 => ∃ c e : BitVec 64,
      (cell64 (p + 104#64) c ⋆ cell64 (p + 104#64 + 8#64) e ⋆
       cell64 (p + 104#64 + 16#64) 0#64 ⋆ cell64 (p + 104#64 + 24#64) 0#64 ⋆
       cell64 (p + 104#64 + 32#64) (BitVec.ofNat 64 nv)) m0)
    (fun _ h => ⟨0#64, 0#64, h⟩) h5
  framecalc using h5'

theorem ca_num_q_oom_to_slot {st : PoolState} {p : BitVec 64} {fi nv : Nat} {m : Mem 64}
    (hm : (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
     region (p + 32#64) 32 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
     cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 0#64 ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 nv) ⋆
     FmpzMpolySlot (p + 104#64)) m) : CaFullSlot p m := by
  have hbr := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ hb => bigRatAtRat_to_slot hb)
    (by framecalc using hm : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  have hmk : ∀ m0, (cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
      cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 0#64 ⋆
      cell64 (p + 96#64) (BitVec.ofNat 64 nv)) m0 → FmpzMpolySlot (p + 64#64) m0 :=
    fun m0 h5 => ⟨0, 0#64, 0#64, BitVec.ofNat 64 nv, 0, [], [], Nat.le_refl 0, rfl, by decide,
      by simp,
      by simp only [array64, array]
         rw [show p + 64#64 + 8#64 = p + 72#64 by rw [BitVec.add_assoc]; rfl,
             show p + 64#64 + 16#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
             show p + 64#64 + 24#64 = p + 88#64 by rw [BitVec.add_assoc]; rfl,
             show p + 64#64 + 32#64 = p + 96#64 by rw [BitVec.add_assoc]; rfl]
         framecalc using h5⟩
  have hmq := sep_mono (P' := FmpzMpolySlot (p + 64#64)) hmk
    (by framecalc using hbr :
      ((cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆ cell64 (p + 80#64) 0#64 ⋆
        cell64 (p + 88#64) 0#64 ⋆ cell64 (p + 96#64) (BitVec.ofNat 64 nv)) ⋆ _) m)
  exact ca_mq_slot_to_fullSlot (by
    unfold FmpzMpolyQSlot
    rw [show p + 64#64 + 40#64 = p + 104#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hmq)

theorem ca_num_q_binPre_pack {L : CaCtxLayout} {ctx tmp num_q gen den_ca res x
    dc de dl da : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi nv : Nat} {Nx Dx : FmpzMpoly} {genE denE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hxwf : CaElemWf cs (.mpolyQ fi Nx Dx)) (hnv : Dx.nvars = nv)
    (hdc : loadVal m i64 (x + 104#64) = some dc) (hde : loadVal m i64 (x + 112#64) = some de)
    (hdl : loadVal m i64 (x + 120#64) = some dl) (hda : loadVal m i64 (x + 128#64) = some da)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot tmp ⋆
      NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆
      CaFullAt st den_ca denE ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs tmp num_q gen (.mpolyQ fi Dx (mpolyOne nv)) genE
        (NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆
         CaFullAt st den_ca denE ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m := by
  have hneN : tmp ≠ num_q := by
    intro h; subst h
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm : (CaFullSlot tmp ⋆ (NumQOwned st tmp fi nv dc de dl da ⋆ _)) m)
    obtain ⟨mN, _, huN, _, hN, _⟩ := sep_iff.mp h2
    have hm1 : tmp ∈ m1 := caFullSlot_head_mem h1
    have hm2 : tmp ∈ m2 := by
      rw [← huN, union_eq, mem_union_iff]
      exact Or.inl (caFullSlot_head_mem (numQOwned_to_fullSlot hN))
    exact (eq_empty_iff_forall_not_mem.mp hd tmp)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)
  have hneG : tmp ≠ gen := by
    intro h; subst h
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm : (CaFullSlot tmp ⋆ (CaFullAt st tmp genE ⋆ _)) m)
    obtain ⟨mG, _, huG, _, hG, _⟩ := sep_iff.mp h2
    have hm1 : tmp ∈ m1 := caFullSlot_head_mem h1
    have hm2 : tmp ∈ m2 := by
      rw [← huG, union_eq, mem_union_iff]
      exact Or.inl (caFullAt_head_mem hG)
    exact (eq_empty_iff_forall_not_mem.mp hd tmp)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)
  obtain ⟨mCtx, mAll, huC, hdC, hCtx, hAll⟩ := sep_iff.mp
    (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot tmp ⋆
       (NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆
        CaFullAt st den_ca denE ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R))) m)
  obtain ⟨mTmp, mR, huT, hdT, hTmp, hR⟩ := sep_iff.mp hAll
  have hsubR : memSub mR m :=
    memSub_trans (m2 := mAll) (by rw [← huT]; exact memSub_union_right)
      (by rw [← huC]; exact memSub_union_right)
  have hsubC : memSub mCtx m := by rw [← huC]; exact memSub_union_left hdC
  have hReadG : CaReadable L st cs mR gen genE :=
    Or.inl (caFullAt_to_caReads (by framecalc using hR : (CaFullAt st gen genE ⋆ _) mR))
  obtain ⟨mNQ, mRestR, huNQ, hdNQ, hNQ, hRestR⟩ := sep_iff.mp
    (by framecalc using hR :
      (NumQOwned st num_q fi nv dc de dl da ⋆
       (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆
        CaFullAt st gen genE ⋆ CaFullAt st den_ca denE)) mR)
  have hsubNQ : memSub mNQ mR := by rw [← huNQ]; exact memSub_union_left hdNQ
  have hld0 : loadVal mR i64 num_q = some (BitVec.ofNat 64 fi) :=
    loadVal_of_memSub hsubNQ (loadVal_cell64 (by unfold NumQOwned at hNQ; framecalc using hNQ))
  have hld8 : loadVal mR i64 (num_q + 8#64) = some 0#64 :=
    loadVal_of_memSub hsubNQ (loadVal_cell64 (by unfold NumQOwned at hNQ; framecalc using hNQ))
  have hldQ : ∃ qn qd : BitVec 64,
      loadVal mR i64 (num_q + 16#64) = some qn ∧ loadVal mR i64 (num_q + 24#64) = some qd := by
    obtain ⟨mB, _, huB, hdB, ⟨qn, qd, hB, _, _⟩, _⟩ := sep_iff.mp
      (by unfold NumQOwned at hNQ; framecalc using hNQ :
        (BigRat.AtRat st (num_q + 16#64) 0 ⋆ _) mNQ)
    have hsubB : memSub mB mR := memSub_trans (by rw [← huB]; exact memSub_union_left hdB) hsubNQ
    have ha24 : num_q + 16#64 + 8#64 = num_q + 24#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨qn, qd, loadVal_of_memSub hsubB (loadVal_cell64 (by framecalc using hB)),
      by rw [← ha24]; exact loadVal_of_memSub hsubB (loadVal_cell64 (by framecalc using hB))⟩
  have hDenOne : FmpzMpolyReads st mR (num_q + 104#64) (mpolyOne nv) := by
    obtain ⟨mO, _, huO, hdO, hO, _⟩ := sep_iff.mp
      (by unfold NumQOwned at hNQ; framecalc using hNQ :
        (FmpzMpolyAt st (num_q + 104#64) (mpolyOne nv) ⋆ _) mNQ)
    exact ⟨mO, memSub_trans (by rw [← huO]; exact memSub_union_left hdO) hsubNQ, hO⟩
  have hCanQ : mpolyQIsCanonical ⟨Dx, mpolyOne nv⟩ := by
    have hwf1 := caElemWf_mpolyQ_one hxwf
    rw [hnv] at hwf1; exact hwf1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  obtain ⟨mHdr, mNQ2, huH, hdH, hHdr, _⟩ := sep_iff.mp
    (by unfold NumQOwned at hNQ
        rw [show num_q + 64#64 + 8#64 = num_q + 72#64 by rw [BitVec.add_assoc]; rfl,
            show num_q + 64#64 + 16#64 = num_q + 80#64 by rw [BitVec.add_assoc]; rfl,
            show num_q + 64#64 + 24#64 = num_q + 88#64 by rw [BitVec.add_assoc]; rfl,
            show num_q + 64#64 + 32#64 = num_q + 96#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using hNQ :
          ((cell64 (num_q + 64#64) dc ⋆ cell64 (num_q + 64#64 + 8#64) de ⋆
            cell64 (num_q + 64#64 + 16#64) dl ⋆ cell64 (num_q + 64#64 + 24#64) da ⋆
            cell64 (num_q + 64#64 + 32#64) (BitVec.ofNat 64 nv)) ⋆ _) mNQ)
  rw [← hnv] at hHdr
  have hsubHdrNQ : memSub mHdr mNQ := by rw [← huH]; exact memSub_union_left hdH
  have hsubHdrR : memSub mHdr mR := memSub_trans hsubHdrNQ hsubNQ
  have hFromSubR : ∀ mSrc, memSub mSrc mRestR → FmpzMpolyAt st (x + 104#64) Dx mSrc →
      FmpzMpolyReads st mR (num_q + 64#64) Dx := by
    intro mSrc hsubS hSrc
    have hsubSM : memSub mSrc m :=
      memSub_trans (memSub_trans hsubS (by rw [← huNQ]; exact memSub_union_right)) hsubR
    have hldSrc : ∀ off v, loadVal m i64 (x + off) = some v →
        (∃ w, loadVal mSrc i64 (x + off) = some w) → loadVal mSrc i64 (x + off) = some v := by
      intro off v hmV ⟨w, hw⟩
      have := Option.some.inj ((loadVal_of_memSub hsubSM hw).symm.trans hmV); subst this; exact hw
    obtain ⟨c0, e0, hs0, cT0, eT0, _, _, _, _, _, _, hA0⟩ := hSrc
    have ha112 : x + 104#64 + 8#64 = x + 112#64 := by rw [BitVec.add_assoc]; rfl
    have ha120 : x + 104#64 + 16#64 = x + 120#64 := by rw [BitVec.add_assoc]; rfl
    have ha128 : x + 104#64 + 24#64 = x + 128#64 := by rw [BitVec.add_assoc]; rfl
    have hSrc' : FmpzMpolyAt st (x + 104#64) Dx mSrc :=
      ⟨c0, e0, hs0, cT0, eT0, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, hA0⟩
    have hdHS : mHdr.inter mSrc = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter]
      by_cases hk : k ∈ mSrc
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk)
        have hrV : mRestR[k]? = some v := hsubS k v hv
        have hnH : mHdr[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmH => by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmH)
          have hnqV : mNQ[k]? = some w := hsubHdrNQ k w hw
          exact (eq_empty_iff_forall_not_mem.mp hdNQ k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hnqV]; rfl),
              Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hrV]; rfl)⟩)
        simp only [hk, ↓reduceIte, hnH, getElem?_empty]
      · simp only [hk, ↓reduceIte, getElem?_empty]
    exact ca_shallow_mpoly_reads hHdr hSrc'
      (hldSrc 104#64 dc hdc ⟨c0, loadVal_cell64 (by framecalc using hA0)⟩)
      (by rw [ha112]
          exact hldSrc 112#64 de hde
            ⟨e0, by rw [← ha112]; exact loadVal_cell64 (by framecalc using hA0)⟩)
      (by rw [ha120]
          exact hldSrc 120#64 dl hdl
            ⟨_, by rw [← ha120]; exact loadVal_cell64 (by framecalc using hA0)⟩)
      (by rw [ha128]
          exact hldSrc 128#64 da hda
            ⟨_, by rw [← ha128]; exact loadVal_cell64 (by framecalc using hA0)⟩)
      hdHS hsubHdrR (memSub_trans hsubS (by rw [← huNQ]; exact memSub_union_right))
  have hReadN : CaReadable L st cs mR num_q (.mpolyQ fi Dx (mpolyOne nv)) := by
    obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp
      (by framecalc using hRestR :
        (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆
          (CaFullAt st gen genE ⋆ CaFullAt st den_ca denE)) mRestR)
    have hsubUR : memSub mU mRestR := by rw [← huU]; exact memSub_union_left hdU
    unfold CaUnaryPre at hU
    obtain ⟨mRes, mRx, huRx, hdRx, hRes, hRdX, _⟩ := sep_iff.mp hU
    have ha104N : num_q + 64#64 + 40#64 = num_q + 104#64 := by rw [BitVec.add_assoc]; rfl
    by_cases hrx : res = x
    · subst hrx; simp only [↓reduceIte] at hRes
      obtain ⟨mQ, _, huQ, hdQ, ⟨_, hND⟩, _⟩ := sep_iff.mp
        (by dsimp only [CaFullAt] at hRes
            framecalc using hRes : (FmpzMpolyQAt st (res + 64#64) ⟨Nx, Dx⟩ ⋆ _) mRes)
      obtain ⟨_, mSrc, huS, _, _, hSrc⟩ := sep_iff.mp hND
      rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl] at hSrc
      have hsubS : memSub mSrc mRestR :=
        memSub_trans (m2 := mU)
          (memSub_trans (m2 := mRes)
            (memSub_trans (m2 := mQ) (by rw [← huS]; exact memSub_union_right)
              (by rw [← huQ]; exact memSub_union_left hdQ))
            (by rw [← huRx]; exact memSub_union_left hdRx)) hsubUR
      exact Or.inl ⟨hld0, hld8, hldQ, hCanQ, hFromSubR mSrc hsubS hSrc,
        by rw [ha104N]; exact hDenOne⟩
    · rcases hRdX hrx with hr | ⟨aidx, hlt, hp, ha⟩ |
        ⟨fi0, aidx, Nx0, Dx0, P0, _, _, _, hxeq, _, _, _, _, hden0, _⟩
      · obtain ⟨mSrc, hsubS, hSrc⟩ := hr.2.2.2.2.2
        have hsubSR : memSub mSrc mRestR :=
          memSub_trans (m2 := mU)
            (memSub_trans (m2 := mRx) hsubS (by rw [← huRx]; exact memSub_union_right)) hsubUR
        rw [show x + 64#64 + 40#64 = x + 104#64 by rw [BitVec.add_assoc]; rfl] at hSrc
        exact Or.inl ⟨hld0, hld8, hldQ, hCanQ, hFromSubR mSrc hsubSR hSrc,
          by rw [ha104N]; exact hDenOne⟩
      · have hmCtx : (CaCtxFullAt L ctx st ar cs ⋆ emp) mCtx := by framecalc using hCtx
        obtain ⟨_, huCtx⟩ := caCtxFullAt_unpack hmCtx
        obtain ⟨hsubSnapC, hSnapAt⟩ := caArgArrayAt_extract_snap (i := aidx) hlt
          (by framecalc using huCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
        have hargEq : cs.args[aidx]'hlt = .mpolyQ fi Nx Dx :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
        rw [hargEq, ← hp] at hSnapAt
        obtain ⟨mQ, _, huQ, hdQ, ⟨_, hND⟩, _⟩ := sep_iff.mp
          (by dsimp only [CaFullAt] at hSnapAt
              framecalc using hSnapAt :
                (FmpzMpolyQAt st (x + 64#64) ⟨Nx, Dx⟩ ⋆ _) (cs.argSnap aidx))
        obtain ⟨_, mSrc, huS, _, _, hSrc⟩ := sep_iff.mp hND
        rw [show x + 64#64 + 40#64 = x + 104#64 by rw [BitVec.add_assoc]; rfl] at hSrc
        have hsubSrcSnap : memSub mSrc (cs.argSnap aidx) :=
          memSub_trans (m2 := mQ) (by rw [← huS]; exact memSub_union_right)
            (by rw [← huQ]; exact memSub_union_left hdQ)
        have hsubSM : memSub mSrc m :=
          memSub_trans (m2 := mCtx)
            (memSub_trans (m2 := cs.argSnap aidx) hsubSrcSnap hsubSnapC) hsubC
        obtain ⟨c0, e0, hs0, cT0, eT0, h1, h2, h3, h4, h5, h6, hA0⟩ := hSrc
        have ha112 : x + 104#64 + 8#64 = x + 112#64 := by rw [BitVec.add_assoc]; rfl
        have ha120 : x + 104#64 + 16#64 = x + 120#64 := by rw [BitVec.add_assoc]; rfl
        have ha128 : x + 104#64 + 24#64 = x + 128#64 := by rw [BitVec.add_assoc]; rfl
        have hldSrc : ∀ off v, loadVal m i64 (x + off) = some v →
            (∃ w, loadVal mSrc i64 (x + off) = some w) → loadVal mSrc i64 (x + off) = some v := by
          intro off v hmV ⟨w, hw⟩
          have := Option.some.inj ((loadVal_of_memSub hsubSM hw).symm.trans hmV)
          subst this; exact hw
        have hSrc' : FmpzMpolyAt st (x + 104#64) Dx mSrc :=
          ⟨c0, e0, hs0, cT0, eT0, h1, h2, h3, h4, h5, h6, hA0⟩
        refine Or.inr (Or.inr ⟨fi, aidx, Nx, Dx, Dx, hlt, ha, Or.inr rfl,
          by rw [hnv]; rfl, hld0, hld8, hldQ, by rw [hnv]; exact hCanQ,
          by rw [hnv]; exact hDenOne, fun hdSnapR => ?_⟩)
        have hdHS : mHdr.inter mSrc = ∅ := by
          rw [inter_eq]; ext k; simp only [getElem?_inter]
          by_cases hk : k ∈ mSrc
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
              (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk)
            have hsnV : (cs.argSnap aidx)[k]? = some v := hsubSrcSnap k v hv
            have hnH : mHdr[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmH => by
              obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
                (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmH)
              have hrV : mR[k]? = some w := hsubHdrR k w hw
              exact (eq_empty_iff_forall_not_mem.mp hdSnapR k) (by
                rw [inter_eq, mem_inter_iff]
                exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsnV]; rfl),
                  Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hrV]; rfl)⟩)
            simp only [hk, ↓reduceIte, hnH, getElem?_empty]
          · simp only [hk, ↓reduceIte, getElem?_empty]
        exact ca_shallow_mpoly_reads hHdr hSrc'
          (hldSrc 104#64 dc hdc ⟨c0, loadVal_cell64 (by framecalc using hA0)⟩)
          (by rw [ha112]; exact hldSrc 112#64 de hde
                ⟨e0, by rw [← ha112]; exact loadVal_cell64 (by framecalc using hA0)⟩)
          (by rw [ha120]; exact hldSrc 120#64 dl hdl
                ⟨_, by rw [← ha120]; exact loadVal_cell64 (by framecalc using hA0)⟩)
          (by rw [ha128]; exact hldSrc 128#64 da hda
                ⟨_, by rw [← ha128]; exact loadVal_cell64 (by framecalc using hA0)⟩)
          hdHS (memSub_trans hsubHdrR memSub_union_right)
          (memSub_trans hsubSrcSnap (memSub_union_left hdSnapR))
      · cases hxeq
        obtain ⟨mSrc, hsubS, hSrc⟩ := hden0
        have hsubSR : memSub mSrc mRestR :=
          memSub_trans (m2 := mU)
            (memSub_trans (m2 := mRx) hsubS (by rw [← huRx]; exact memSub_union_right)) hsubUR
        exact Or.inl ⟨hld0, hld8, hldQ, hCanQ, hFromSubR mSrc hsubSR hSrc,
          by rw [ha104N]; exact hDenOne⟩
  have hBin : CaBinPre L st cs tmp num_q gen (.mpolyQ fi Dx (mpolyOne nv)) genE
      (NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆
       CaFullAt st den_ca denE ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) mAll := by
    unfold CaBinPre; simp only [hneN, hneG, ↓reduceIte]
    exact sep_iff.mpr ⟨mTmp, mR, huT, hdT, hTmp, fun _ => hReadN, fun _ => hReadG, hR⟩
  exact sep_iff.mpr ⟨mCtx, mAll, huC, hdC, hCtx, hBin⟩

theorem ca_fullSlot_pair_to_binPre {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res a b : BitVec 64} {va vb : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot res ⋆ CaFullAt st a va ⋆ CaFullAt st b vb ⋆ R) m) :
    CaBinPre L st cs res a b va vb (CaFullAt st a va ⋆ CaFullAt st b vb ⋆ R) m := by
  have hneA : res ≠ a := by
    intro h; subst h
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm : (CaFullSlot res ⋆ (CaFullAt st res va ⋆ _)) m)
    obtain ⟨mA, _, huA, _, hA, _⟩ := sep_iff.mp h2
    exact (eq_empty_iff_forall_not_mem.mp hd res) (by
      rw [inter_eq, mem_inter_iff]; refine ⟨caFullSlot_head_mem h1, ?_⟩
      rw [← huA, union_eq, mem_union_iff]; exact Or.inl (caFullAt_head_mem hA))
  have hneB : res ≠ b := by
    intro h; subst h
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
      (by framecalc using hm : (CaFullSlot res ⋆ (CaFullAt st res vb ⋆ _)) m)
    obtain ⟨mB, _, huB, _, hB, _⟩ := sep_iff.mp h2
    exact (eq_empty_iff_forall_not_mem.mp hd res) (by
      rw [inter_eq, mem_inter_iff]; refine ⟨caFullSlot_head_mem h1, ?_⟩
      rw [← huB, union_eq, mem_union_iff]; exact Or.inl (caFullAt_head_mem hB))
  obtain ⟨mS, mR, hu, hd, hS, hR⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot res ⋆ (CaFullAt st a va ⋆ CaFullAt st b vb ⋆ R)) m)
  unfold CaBinPre; simp only [hneA, hneB, ↓reduceIte]
  exact sep_iff.mpr ⟨mS, mR, hu, hd, hS,
    fun _ => Or.inl (caFullAt_to_caReads (R := CaFullAt st b vb ⋆ R) (by framecalc using hR)),
    fun _ => Or.inl (caFullAt_to_caReads (R := CaFullAt st a va ⋆ R) (by framecalc using hR)), hR⟩

theorem caCtxFullAt_retire_2slots {L : CaCtxLayout} {ctx p1 p2 : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p1 ⋆ CaFullSlot p2 ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, hE1, h1⟩ := caCtxFullAt_retire_slot har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p1 ⋆ (CaFullSlot p2 ⋆ R)) m)
  obtain ⟨ar2, har2, hE2, h2⟩ := caCtxFullAt_retire_region har1 (by decide)
    (by unfold CaHdrSlot at h1; framecalc using h1 :
      (CaCtxFullAt L ctx st ar1 cs ⋆ region p1 144 ⋆ (CaFullSlot p2 ⋆ R)) m)
  obtain ⟨ar3, har3, hE3, h3⟩ := caCtxFullAt_retire_slot har2
    (by framecalc using h2 : (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot p2 ⋆ R) m)
  obtain ⟨ar4, har4, hE4, h4⟩ := caCtxFullAt_retire_region har3 (by decide)
    (by unfold CaHdrSlot at h3; framecalc using h3 :
      (CaCtxFullAt L ctx st ar3 cs ⋆ region p2 144 ⋆ R) m)
  exact ⟨ar4, har4, ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 hE4)), h4⟩

theorem caCtxFullAt_retire_4slots {L : CaCtxLayout} {ctx p1 p2 p3 p4 : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p1 ⋆ CaFullSlot p2 ⋆
      CaFullSlot p3 ⋆ CaFullSlot p4 ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, hE1, h1⟩ := caCtxFullAt_retire_2slots har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p1 ⋆ CaFullSlot p2 ⋆
      (CaFullSlot p3 ⋆ CaFullSlot p4 ⋆ R)) m)
  obtain ⟨ar2, har2, hE2, h2⟩ := caCtxFullAt_retire_2slots har1
    (by framecalc using h1 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot p3 ⋆ CaFullSlot p4 ⋆ R) m)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, h2⟩

theorem ca_quad_alloc4_fail {L : CaCtxLayout} {ctx res x p1 p2 p3 p4 : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ caOptReg p1 144 ⋆ caOptReg p2 144 ⋆
      caOptReg p3 144 ⋆ caOptReg p4 144 ⋆ CaUnaryPre L st cs res x xv R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaFullSlot res ⋆ R) m := by
  obtain ⟨ar', har', hE', h'⟩ := caCtxFullAt_retire_opt4 (n1 := 144) (n2 := 144) (n3 := 144)
    (n4 := 144) har (by decide) (by decide) (by decide) (by decide) hm
  have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
    (by framecalc using h' : (CaUnaryPre L st cs res x xv R ⋆ _) m)
  exact ⟨ar', har', hE', by framecalc using hSl⟩

theorem ca_quad_den_ca_slot_to_fullSlot {p : BitVec 64} {m : Mem 64}
    (h0 : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      region (p + 32#64) 112) m) : CaFullSlot p m := by
  have r0 := sep_mono (P' := region p 8) (fun _ hc => cell64_to_region hc)
    (by framecalc using h0 : (cell64 p 0#64 ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ hc => cell64_to_region hc)
    (by framecalc using r0 : (cell64 (p + 8#64) 0#64 ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 16#64) 16) (fun _ hb => bigRatSlot_to_region16 hb)
    (by framecalc using r1 : (BigRat.Slot (p + 16#64) ⋆ _) m)
  have rm1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
    (by framecalc using r2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) m)
  have rm2 := region_merge_step (p := p) (a := 16) (b := 16) (by decide)
    (by framecalc using rm1 : (region p 16 ⋆ region (p + 16#64) 16 ⋆ _) m)
  have rm3 := region_merge_step (p := p) (a := 32) (b := 112) (R := emp) (m := m) (by decide)
    (by framecalc using rm2 : (region p 32 ⋆ region (p + 32#64) 112 ⋆ emp) m)
  rw [sep_emp] at rm3
  exact caHdrSlot_to_caFullSlot rm3

theorem ca_quad_sem_close {L : CaCtxLayout} {cs cs1 cs2 cs3 : CaCtxState}
    {fi sv eidx : Nat} {es : List Nat} {id : List FmpzMpoly} {iv : Bool} {sc : Int}
    {vp : FmpzPoly} {c c0 : Int} {exps : List Nat} {Dx : FmpzMpoly} {zSv : CComplex}
    {genE tmpE xr : CaElemRef}
    (hwf0 : cs.Wf L) (hE01 : cs.Extends cs1)
    (hget : cs.fields[fi]? = some (.mpoly es id iv sc vp))
    (hsv : sv < es.length) (heidx : es[sv]'hsv = eidx) (helt : eidx < cs.exts.length)
    (hexpsLen : exps.length = es.length) (h1 : exps[sv]? = some 1)
    (h0 : ∀ j, j < es.length → j ≠ sv → exps[j]? = some 0)
    (hExtK : (cs.exts[eidx]'helt).kind = .qqbar [c0, 0, 1] zSv)
    (hcNe : c ≠ 0) (hdNe : -c0 ≠ 0) (hcs1Exts : cs1.exts = cs.exts)
    (hgenDen : caDen cs1.toRef genE = some zSv)
    (htmpDen : caFieldScale cs fi = 1 →
      ∀ zx zy : CComplex, caDen cs1.toRef (.mpolyQ fi Dx (mpolyOne es.length)) = some zx →
        caDen cs1.toRef genE = some zy → caDen cs2.toRef tmpE = some (CComplex.cMul zx zy))
    (hxrDen : caFieldScale cs fi = 1 →
      ∀ zx zy : CComplex, caDen cs2.toRef tmpE = some zx →
        caDen cs2.toRef (.rat (1 / ((c * (-c0) : Int) : Rat))) = some zy →
        caDen cs3.toRef xr = some (CComplex.cMul zx zy)) :
    (caFieldScale cs fi = 1 →
      caDen cs.toRef (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) ≠ some (0, 0)) ∧
    (∀ z : CComplex, caDen cs.toRef (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) = some z →
      z ≠ (0, 0) → caFieldScale cs fi = 1 → caDen cs3.toRef xr = some (caComplexInv z)) := by
  have hfiLt : fi < cs.fields.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  have hExtWf := hwf0.2.2.2.2.2.1 eidx helt
  have hevP : evalZPolyC [c0, 0, 1] zSv = (0, 0) := by
    have hkwf := hExtWf.1; rw [hExtK] at hkwf; exact hkwf.2
  have hsq : CComplex.cMul zSv zSv = (CReal.ofRat ((-c0 : Int) : Rat), 0) :=
    evalZPolyC_quad_sq hevP
  have hEnvSv : caFieldScale cs fi = 1 →
      ((CaFieldEntry.mpoly es id iv sc vp).toRef cs.exts).env sv = zSv := by
    intro hsc1
    cases iv
    · simp only [CaFieldEntry.toRef, CaFieldRef.env, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_map, List.getElem?_eq_getElem hsv, Option.map_some, heidx,
        List.getElem?_eq_getElem helt, hExtK, CaExtKind.denote]
    · have hscEq : sc = 1 := by
        simp only [caFieldScale, hget, Option.map_some, CaFieldEntry.scale,
          Option.getD_some] at hsc1
        exact hsc1
      simp only [CaFieldEntry.toRef, CaFieldRef.env, ↓reduceIte, List.getElem?_map,
        List.getElem?_eq_getElem hsv, Option.map_some, heidx, List.getElem?_eq_getElem helt, hExtK,
        CaExtKind.denote, hscEq, show ((1 : Int) : Rat) = 1 from rfl,
        CReal.ofRat_one, one_cMul_pair]
  have hEvalN : caFieldScale cs fi = 1 →
      evalMpolyC ⟨es.length, [⟨c, exps⟩]⟩ ((CaFieldEntry.mpoly es id iv sc vp).toRef cs.exts).env =
        CComplex.cMul (CReal.ofRat (c : Rat), 0) zSv := by
    intro hsc1
    rw [evalMpolyC_single_var es.length c exps sv _ (by omega) h1 (by simpa [hexpsLen] using h0),
      hEnvSv hsc1]
  refine ⟨fun hsc1 => ?_, fun z hz _ hsc1 => ?_⟩
  · simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget, Option.map_some]
    split
    · intro h; cases h
    · rename_i hdzNe
      rw [hEvalN hsc1]; intro hEq
      exact (ca_quad_inv_algebra hcNe hdNe hsq hdzNe).2.1 (Option.some.inj hEq)
  · simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget, Option.map_some] at hz
    split at hz
    · cases hz
    · rename_i hdzNe
      have hzEq := Option.some.inj hz; subst hzEq; rw [hEvalN hsc1]
      have hget1 : cs1.fields[fi]? = some (.mpoly es id iv sc vp) :=
        (hE01.2.2.2.2.1 fi hfiLt).trans hget
      have hnumQDen : caDen cs1.toRef (.mpolyQ fi Dx (mpolyOne es.length)) =
          some (evalMpolyC Dx ((CaFieldEntry.mpoly es id iv sc vp).toRef cs.exts).env) := by
        simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget1, Option.map_some, hcs1Exts]
        rw [evalMpolyC_mpolyOne]
        have h10 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h =>
          cReal_ofRat_ne_zero (by decide : (1 : Rat) ≠ 0)
            (by simpa [CReal.ofRat_one] using congrArg Prod.fst h)
        simp only [h10, ↓reduceIte, cComplex_cDiv_one]
      have htmp := htmpDen hsc1 _ _ hnumQDen hgenDen
      have hratDen : caDen cs2.toRef (.rat (1 / ((c * (-c0) : Int) : Rat))) =
          some (CReal.ofRat (1 / ((c * (-c0) : Int) : Rat)), 0) := rfl
      rw [hxrDen hsc1 _ _ htmp hratDen, (ca_quad_inv_algebra hcNe hdNe hsq hdzNe).2.2]

@[expose] def caQuadDenPin (x dc de dl da : BitVec 64) (P : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m0 => P m0 ∧ loadVal m0 i64 (x + 104#64) = some dc ∧ loadVal m0 i64 (x + 112#64) = some de ∧
    loadVal m0 i64 (x + 120#64) = some dl ∧ loadVal m0 i64 (x + 128#64) = some da

theorem ca_quad_den_pin_split_pool {L : CaCtxLayout} {ctx res x num_q gen den_ca tmp
    dc de dl da : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi nv : Nat} {Nx Dx : FmpzMpoly} {genE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hdc : loadVal m i64 (x + 104#64) = some dc) (hde : loadVal m i64 (x + 112#64) = some de)
    (hdl : loadVal m i64 (x + 120#64) = some dl) (hda : loadVal m i64 (x + 128#64) = some da)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
      CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp ⋆
      CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) m) :
    ∃ FP : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ region den_ca 144 ⋆
        caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
          CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
          CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0) ∧
      ∀ s' R' m', (BiPool.At L.poolPtr s' ⋆ FP s' ⋆ R') m' →
        (CaCtxFullAt L ctx s' ar cs ⋆ R') m' := by
  obtain ⟨FP, hSp, hMono, hArg, hRe⟩ := caCtxFullAt_split_pool_with_args (m := m)
    (R := NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆ region den_ca 144 ⋆
      CaFullSlot tmp ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)
    (by framecalc using hm)
  obtain ⟨mPD, mRest, huPD, hdPD, hPD, hRest⟩ := sep_iff.mp
    (by framecalc using hSp :
      ((BiPool.At L.poolPtr st ⋆ region den_ca 144) ⋆
       (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m)
  have hsubR : memSub mRest m := by rw [← huPD]; exact memSub_union_right
  have hldR : ∀ off v, loadVal m i64 (x + off) = some v →
      (∃ w, loadVal mRest i64 (x + off) = some w) → loadVal mRest i64 (x + off) = some v := by
    intro off v hM ⟨w, hw⟩
    have := Option.some.inj ((loadVal_of_memSub hsubR hw).symm.trans hM); subst this; exact hw
  have hDenRest : FmpzMpolyReads st mRest (x + 104#64) Dx := by
    obtain ⟨mF, mB, huB, hdB, hF, hB⟩ := sep_iff.mp
      (by framecalc using hRest :
        (FP st ⋆ (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆
          NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆ CaFullSlot tmp)) mRest)
    obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp
      (by framecalc using hB :
        (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆
          (NumQOwned st num_q fi nv dc de dl da ⋆ CaFullAt st gen genE ⋆ CaFullSlot tmp)) mB)
    unfold CaUnaryPre at hU
    obtain ⟨mRes, mRx, huRx, hdRx, hRes, hRd, _⟩ := sep_iff.mp hU
    have ha104 : x + 64#64 + 40#64 = x + 104#64 := by rw [BitVec.add_assoc]; rfl
    by_cases hrx : res = x
    · subst hrx; simp only [↓reduceIte] at hRes
      have hcr := caFullAt_to_caReads (R := emp) (m := mRes) (by framecalc using hRes)
      have hden := hcr.2.2.2.2.2; rw [ha104] at hden
      exact FmpzMpolyReads.mono_mem (memSub_trans (m2 := mB)
        (memSub_trans (m2 := mU) (by rw [← huRx]; exact memSub_union_left hdRx)
          (by rw [← huU]; exact memSub_union_left hdU)) (by rw [← huB]; exact memSub_union_right))
        hden
    · rcases hRd hrx with hr | ⟨aidx, hlt, hp, ha⟩ |
        ⟨_, _, _, _, P0, _, _, _, hxeq, _, _, _, _, hden0, _⟩
      · have hden := hr.2.2.2.2.2; rw [ha104] at hden
        exact FmpzMpolyReads.mono_mem (memSub_trans (m2 := mB)
          (memSub_trans (m2 := mU) (by rw [← huRx]; exact memSub_union_right)
            (by rw [← huU]; exact memSub_union_left hdU)) (by rw [← huB]; exact memSub_union_right))
          hden
      · have harg := hArg mF hF aidx hlt
        have hxeq : cs.args[aidx]'hlt = .mpolyQ fi Nx Dx :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
        rw [← hp, hxeq] at harg
        have hden := harg.2.2.2.2.2; rw [ha104] at hden
        exact FmpzMpolyReads.mono_mem (by rw [← huB]; exact memSub_union_left hdB) hden
      · cases hxeq
        exact FmpzMpolyReads.mono_mem (memSub_trans (m2 := mB)
          (memSub_trans (m2 := mU) (by rw [← huRx]; exact memSub_union_right)
            (by rw [← huU]; exact memSub_union_left hdU)) (by rw [← huB]; exact memSub_union_right))
          hden0
  obtain ⟨dc0, de0, dhs0, dcT0, _, _, _, _, _, _, _, hld0, hld1, hld2, hld3, _, _, _⟩ :=
    fmpzMpolyAt_unpack_reads hDenRest
  have ha112 : x + 104#64 + 8#64 = x + 112#64 := by rw [BitVec.add_assoc]; rfl
  have ha120 : x + 104#64 + 16#64 = x + 120#64 := by rw [BitVec.add_assoc]; rfl
  have ha128 : x + 104#64 + 24#64 = x + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨FP, ?_, hMono, hRe⟩
  have hPin : caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
      CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
      CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) mRest :=
    ⟨hRest, hldR 104#64 dc hdc ⟨dc0, hld0⟩,
      hldR 112#64 de hde ⟨de0, by rwa [← ha112]⟩,
      hldR 120#64 dl hdl ⟨_, by rwa [← ha120]⟩,
      hldR 128#64 da hda ⟨_, by rwa [← ha128]⟩⟩
  have hTot := sep_iff.mpr ⟨mPD, mRest, huPD, hdPD, hPD, hPin⟩; framecalc using hTot

theorem ca_quad_den_pin_unpack {L : CaCtxLayout} {ctx res x num_q gen den_ca tmp
    dc de dl da : BitVec 64} {st st' : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi nv : Nat} {Nx Dx : FmpzMpoly} {genE denE : CaElemRef}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hMono : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hRe : ∀ s' R' m', (BiPool.At L.poolPtr s' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' ar cs ⋆ R') m')
    (hm : (BiPool.At L.poolPtr st' ⋆ CaFullAt st' den_ca denE ⋆
      caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
        CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m) :
    (CaCtxFullAt L ctx st' ar cs ⋆ CaFullSlot tmp ⋆
      NumQOwned st' num_q fi nv dc de dl da ⋆ CaFullAt st' gen genE ⋆
      CaFullAt st' den_ca denE ⋆ CaUnaryPre L st' cs res x (.mpolyQ fi Nx Dx) R) m ∧
    loadVal m i64 (x + 104#64) = some dc ∧ loadVal m i64 (x + 112#64) = some de ∧
    loadVal m i64 (x + 120#64) = some dl ∧ loadVal m i64 (x + 128#64) = some da := by
  obtain ⟨mBD, mPin, hu, hd, hBD, hP, hdc, hde, hdl, hda⟩ := sep_iff.mp
    (by framecalc using hm :
      ((BiPool.At L.poolPtr st' ⋆ CaFullAt st' den_ca denE) ⋆
       caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
         CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
         CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m)
  have hsubP : memSub mPin m := by rw [← hu]; exact memSub_union_right
  have h1 := sep_mono (P' := FP st') (fun _ h => hMono st st' _ hExt h)
    (by framecalc using hP : (FP st ⋆ _) mPin)
  have h2 := sep_mono (P' := NumQOwned st' num_q fi nv dc de dl da)
    (fun _ h => NumQOwned.mono hExt h)
    (by framecalc using h1 : (NumQOwned st num_q fi nv dc de dl da ⋆ _) mPin)
  have h3 := sep_mono (P' := CaFullAt st' gen genE) (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using h2 : (CaFullAt st gen genE ⋆ _) mPin)
  have h4 := sep_mono (P' := CaUnaryPre L st' cs res x (.mpolyQ fi Nx Dx) R)
    (fun _ h => caUnaryPre_monoA hExt (CaCtxState.Extends.refl cs) h)
    (by framecalc using h3 : (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆ _) mPin)
  have hTot := sep_iff.mpr ⟨mBD, mPin, hu, hd, hBD, h4⟩
  have hCtx := hRe st' (CaFullSlot tmp ⋆ NumQOwned st' num_q fi nv dc de dl da ⋆
    CaFullAt st' gen genE ⋆ CaFullAt st' den_ca denE ⋆
    CaUnaryPre L st' cs res x (.mpolyQ fi Nx Dx) R) m (by framecalc using hTot)
  exact ⟨by framecalc using hCtx, loadVal_of_memSub hsubP hdc, loadVal_of_memSub hsubP hde,
    loadVal_of_memSub hsubP hdl, loadVal_of_memSub hsubP hda⟩

theorem ca_quad_retire4_gen_numq_den_tmp {L : CaCtxLayout}
    {ctx res x num_q gen den_ca tmp dc de dl da : BitVec 64} {st st' : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fi nv : Nat} {Nx Dx : FmpzMpoly} {genE : CaElemRef}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hExt : st.Extends st')
    (hMono : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hRe : ∀ s' R' m', (BiPool.At L.poolPtr s' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' ar cs ⋆ R') m')
    (hm : (BiPool.At L.poolPtr st' ⋆ CaFullSlot den_ca ⋆
      caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
        CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot res ⋆ R) m := by
  obtain ⟨mBD, mPin, hu, hd, hBD, hP, _⟩ := sep_iff.mp
    (by framecalc using hm :
      ((BiPool.At L.poolPtr st' ⋆ CaFullSlot den_ca) ⋆
       caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi nv dc de dl da ⋆
         CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
         CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m)
  have h1 := sep_mono (P' := FP st') (fun _ h => hMono st st' _ hExt h)
    (by framecalc using hP : (FP st ⋆ _) mPin)
  have h2 := sep_mono (P' := CaFullSlot num_q) (fun _ h => numQOwned_to_fullSlot h)
    (by framecalc using h1 : (NumQOwned st num_q fi nv dc de dl da ⋆ _) mPin)
  have h3 := sep_mono (P' := CaFullSlot gen) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h2 : (CaFullAt st gen genE ⋆ _) mPin)
  have h4 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
    (by framecalc using h3 : (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆ _) mPin)
  have hTot := sep_iff.mpr ⟨mBD, mPin, hu, hd, hBD, h4⟩
  have hCtx := hRe st' (CaFullSlot den_ca ⋆ CaFullSlot num_q ⋆ CaFullSlot gen ⋆
    CaFullSlot tmp ⋆ CaFullSlot res ⋆ R) m (by framecalc using hTot)
  obtain ⟨ar', har', hE', hC'⟩ := caCtxFullAt_retire_4slots har
    (by framecalc using hCtx : (CaCtxFullAt L ctx st' ar cs ⋆ CaFullSlot den_ca ⋆
      CaFullSlot num_q ⋆ CaFullSlot gen ⋆ CaFullSlot tmp ⋆ (CaFullSlot res ⋆ R)) m)
  exact ⟨ar', har', hE', by framecalc using hC'⟩

end

end LeanQbe.T.Examples.Flint.Proofs
