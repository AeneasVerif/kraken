/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerCert
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `gb_linear_comb` (`Flint/Proofs/GroebnerComb.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
* `gb_linear_comb_wp`: proves `gb_linear_comb` satisfies `gbLinearCombSpec`
  (`res = ∑_{k < ngens} qs[k] * gs[k]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

theorem fmpzMpolyArrayAt_split_elem {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {k : Nat} (hk : k < Gs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆ F ⋆ R) m ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (FmpzMpolyAt st' (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆ F ⋆ R') m' →
        (FmpzMpolyArrayAt st' p Gs ⋆ R') m' := by
  induction Gs generalizing p k R with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    cases k with
    | zero =>
      refine ⟨FmpzMpolyArrayAt st (p + 40#64) gs, ?_, fun st' R' m' hExt hm' => ?_⟩
      · simpa using (by framecalc using hm :
          (FmpzMpolyAt st p g ⋆ FmpzMpolyArrayAt st (p + 40#64) gs ⋆ R) m)
      · simp only [FmpzMpolyArrayAt]
        simp only [Nat.mul_zero, List.getElem_cons_zero] at hm'
        have h0 : p + BitVec.ofNat 64 0 = p := by simp
        rw [h0] at hm'
        have htl := fmpzMpolyArrayAt_mono_sep hExt (by framecalc using hm' :
          (FmpzMpolyArrayAt st (p + 40#64) gs ⋆ _) m')
        framecalc using htl
    | succ k' =>
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨F, hF, hBack⟩ := ih (p := p + 40#64) (k := k') hk' (R := FmpzMpolyAt st p g ⋆ R)
        (by framecalc using hm)
      have haddr : p + 40#64 + BitVec.ofNat 64 (40 * k') = p + BitVec.ofNat 64 (40 * (k' + 1)) := by
        bv_omega
      rw [haddr] at hF
      refine ⟨FmpzMpolyAt st p g ⋆ F, by simp only [List.getElem_cons_succ]; framecalc using hF,
        fun st' R' m' hExt hm' => ?_⟩
      rw [← haddr] at hm'
      simp only [List.getElem_cons_succ] at hm'
      have h1 := hBack st' (FmpzMpolyAt st p g ⋆ R') m' hExt (by framecalc using hm')
      obtain ⟨m1, m2, hu, hd, hhd, htl⟩ := sep_iff.mp (by framecalc using h1 :
        (FmpzMpolyAt st p g ⋆ (FmpzMpolyArrayAt st' (p + 40#64) gs ⋆ R')) m')
      have hhd' := FmpzMpolyAt.mono hExt hhd
      have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, hhd', htl⟩
      simp only [FmpzMpolyArrayAt]
      framecalc using h2

theorem gbLinearComb_take_succ (nv : Nat) (Qs Gs : List FmpzMpoly) {k : Nat}
    (hkQ : k < Qs.length) (hkG : k < Gs.length) :
    gbLinearComb nv (Qs.take (k + 1)) (Gs.take (k + 1)) =
    mpolyAdd (gbLinearComb nv (Qs.take k) (Gs.take k))
      (mpolyMul (Qs[k]'hkQ) (Gs[k]'hkG)) := by
  unfold gbLinearComb
  have htakeQ : Qs.take (k + 1) = Qs.take k ++ [Qs[k]'hkQ] := List.take_succ_eq_append_getElem hkQ
  have htakeG : Gs.take (k + 1) = Gs.take k ++ [Gs[k]'hkG] := List.take_succ_eq_append_getElem hkG
  rw [htakeQ, htakeG, List.zip_append (by simp [List.length_take]; omega), List.foldl_append]
  rfl

theorem mpolyAt_zero_init {st : PoolState} {p : BitVec 64} {nv : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : nv < 2 ^ 64)
    (hm : (WithDom (FmpzMpolySlotCapNv p nv 0) D ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st p (mpolyZero nv) 0) D ⋆ R) m := by
  refine withDom_mono_pred (fun m0 h0 => ?_) hm
  obtain ⟨n, cs, es, hcsLen, cPtr, ePtr, hnLe, _, _, hesLen, hcells⟩ := h0
  have hn0 : n = 0 := by omega
  have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero hcsLen
  have hes0 : es = [] := by simp [hcsLen] at hesLen; exact hesLen
  subst hn0; subst hcs0; subst hes0
  refine ⟨mpolyZero_isCanonical nv, cPtr, ePtr, [], [], [], ?_, ?_, hnv, rfl, rfl,
    by decide, by simp, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · exact trivial
  · simpa [mpolyZero, mpolyEncodeExps] using hcells

private theorem gb_slot_nv_nvars {p : BitVec 64} {nv : Nat} {D : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotNv p nv) D ⋆ R) m) :
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nv) := by
  have h1 := withDom_elim hm
  obtain ⟨mA, mB, hu, hd, ⟨alloc, n, cs, es, _, cPtr, ePtr, _, _, _, _, hcells⟩, hB⟩ :=
    sep_iff.mp h1
  have h0 : (cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆ array64 cPtr cs ⋆
       array (t := i32) ePtr es)) mA := by
    framecalc using hcells
  have h2 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩
  exact loadVal_cell64 (by framecalc using h2)

private theorem mpolyAt_load_nvars_len {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) := by
  obtain ⟨mA, mB, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, _, _, hhsLen, _, _, _, hcells⟩, hB⟩ :=
    sep_iff.mp hm
  constructor
  · have h0 : (cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
         array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)))
        mA := by
      framecalc using hcells
    have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩
    exact loadVal_cell64 (by framecalc using h1)
  · have h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)))
        mA := by
      framecalc using hcells
    have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩
    exact loadVal_cell64 (by framecalc using h1)

private theorem mpolyAtCap_disj_ne {st1 st2 : PoolState} {p1 p2 : BitVec 64}
    {P1 P2 : FmpzMpoly} {al1 al2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyAtCap st1 p1 P1 al1 ⋆ FmpzMpolyAtCap st2 p2 P2 al2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨mA, mRest, hu1, hd1, hA, hRest⟩ := sep_iff.mp (by
    rw [sep_assoc] at hm; exact hm)
  obtain ⟨mB, mC, hu2, hd2, hB, hC⟩ := sep_iff.mp hRest
  obtain ⟨_, c1, e1, hs1, ct1, et1, _, _, _, _, _, _, _, _, hcs1⟩ := hA
  obtain ⟨_, c2, e2, hs2, ct2, et2, _, _, _, _, _, _, _, _, hcs2⟩ := hB
  have h1 : (cell64 p1 c1 ⋆
      (cell64 (p1 + 8#64) e1 ⋆ cell64 (p1 + 16#64) (BitVec.ofNat 64 P1.terms.length) ⋆
       cell64 (p1 + 24#64) (BitVec.ofNat 64 al1) ⋆ cell64 (p1 + 32#64) (BitVec.ofNat 64 P1.nvars) ⋆
       array64 c1 (hs1 ++ ct1) ⋆ array (t := i32) e1 (mpolyEncodeExps P1.terms ++ et1))) mA := by
    framecalc using hcs1
  have h2 : (cell64 p1 c2 ⋆
      (cell64 (p1 + 8#64) e2 ⋆ cell64 (p1 + 16#64) (BitVec.ofNat 64 P2.terms.length) ⋆
       cell64 (p1 + 24#64) (BitVec.ofNat 64 al2) ⋆ cell64 (p1 + 32#64) (BitVec.ofNat 64 P2.nvars) ⋆
       array64 c2 (hs2 ++ ct2) ⋆ array (t := i32) e2 (mpolyEncodeExps P2.terms ++ et2))) mB := by
    framecalc using hcs2
  have hBoth := sep_iff.mpr ⟨mA, mRest, hu1, hd1, h1, sep_iff.mpr ⟨mB, mC, hu2, hd2, h2, hC⟩⟩
  exact cell64_sep_ne (by framecalc using hBoth : (cell64 p1 c1 ⋆ cell64 p1 c2 ⋆ _) m) rfl

theorem mpolySlotCap_atCap_ne {st : PoolState} {p1 p2 : BitVec 64}
    {P : FmpzMpoly} {al1 al2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolySlotCap p1 al1 ⋆ FmpzMpolyAtCap st p2 P al2 ⋆ R) m) : p1 ≠ p2 := by
  obtain ⟨mA, mRest, hu1, hd1, hA, hRest⟩ := sep_iff.mp (by rw [sep_assoc] at hm; exact hm)
  obtain ⟨mB, mC, hu2, hd2, hB, hC⟩ := sep_iff.mp hRest
  exact fmpzMpolySlot_at_ne (by
    rw [sep_assoc]
    exact sep_iff.mpr ⟨mA, mRest, hu1, hd1, ⟨al1, hA⟩,
      sep_iff.mpr ⟨mB, mC, hu2, hd2, fmpzMpolyAtCap_to_at hB, hC⟩⟩)

private theorem gb_comb_mul_add_step
    {ctxPtr poolPtr arenaPtr resPtr accPtr prodPtr qsPtr gsPtr : BitVec 64}
    {st stL : PoolState} {ar arL : ArenaState} {nv alAcc alProd k : Nat}
    {Qs Gs : List FmpzMpoly} {dAcc dProd dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {Q postM postA : Post [i64]} {X : XPost} {nextP : Mem 64 → Prop}
    (hnv : nv < 2 ^ 64)
    (hstL : stL.Wf) (hExtStL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hkQ : k < Qs.length) (hkG : k < Gs.length)
    (hqNvEq : (Qs[k]'hkQ).nvars = nv) (hgNvEq : (Gs[k]'hkG).nvars = nv)
    (hAccNvM : (gbLinearComb nv (Qs.take k) (Gs.take k)).nvars = nv)
    (hstepEq : gbLinearComb nv (Qs.take (k + 1)) (Gs.take (k + 1)) =
      mpolyAdd (gbLinearComb nv (Qs.take k) (Gs.take k)) (mpolyMul (Qs[k]'hkQ) (Gs[k]'hkG)))
    (hml : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
      WithDom (FmpzMpolyAtCap stL accPtr (gbLinearComb nv (Qs.take k) (Gs.take k)) alAcc) dAcc ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
      FmpzMpolyArrayAt stL qsPtr Qs ⋆ FmpzMpolyArrayAt stL gsPtr Gs ⋆ R) ml)
    (hRet0 : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
       FmpzMpolyArrayAt st' qsPtr Qs ⋆ FmpzMpolyArrayAt st' gsPtr Gs ⋆ R) m' →
      Q (0#64, ()) m')
    (hNext : ∀ (stN : PoolState) (arN : ArenaState) (alAccN alProdN : Nat)
      (dAccN dProdN : BitVec 64 → Prop) (mN : Mem 64),
      stN.Wf → st.Extends stN → arN.Wf → ar.Extends arN →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stN arN ⋆
       WithDom (FmpzMpolyAtCap stN accPtr
         (gbLinearComb nv (Qs.take (k + 1)) (Gs.take (k + 1))) alAccN) dAccN ⋆
       WithDom (FmpzMpolySlotCap prodPtr alProdN) dProdN ⋆
       WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
       FmpzMpolyArrayAt stN qsPtr Qs ⋆ FmpzMpolyArrayAt stN gsPtr Gs ⋆ R) mN →
      nextP mN)
    (hPostM0 : ∀ mM, Q (0#64, ()) mM → postM (0#64, ()) mM)
    (hPostM1 : ∀ mM,
      fmpzMpolyAddCapSpec (ctxPtr, accPtr, accPtr, prodPtr, ()) mM postA X →
      postM (1#64, ()) mM)
    (hPostA0 : ∀ mA, Q (0#64, ()) mA → postA (0#64, ()) mA)
    (hPostA1 : ∀ mA, nextP mA → postA (1#64, ()) mA) :
    fmpzMpolyMulCapSpec
      (ctxPtr, prodPtr, qsPtr + BitVec.ofNat 64 (40 * k),
        gsPtr + BitVec.ofNat 64 (40 * k), ()) ml postM X := by
  obtain ⟨Fq2, hFq2, hFq2Back⟩ := fmpzMpolyArrayAt_split_elem hkQ
    (by framecalc using hml : (FmpzMpolyArrayAt stL qsPtr Qs ⋆ _) ml)
  obtain ⟨Fg2, hFg2, hFg2Back⟩ := fmpzMpolyArrayAt_split_elem hkG
    (by framecalc using hFq2 : (FmpzMpolyArrayAt stL gsPtr Gs ⋆ _) ml)
  obtain ⟨mQ, mQRest, huQ, hdQ, hQA, hQRest⟩ := sep_iff.mp (by framecalc using hFg2 :
    (FmpzMpolyAt stL (qsPtr + BitVec.ofNat 64 (40 * k)) (Qs[k]'hkQ) ⋆ _) ml)
  obtain ⟨alQ, hQCap⟩ := fmpzMpolyAt_to_atCap (hqNvEq.symm ▸ hnv) hQA
  have hmQCap := sep_iff.mpr ⟨mQ, mQRest, huQ, hdQ, hQCap, hQRest⟩
  obtain ⟨dQk, hmQDom⟩ := withDom_intro hmQCap
  obtain ⟨mG, mGRest, huG, hdG, hGA, hGRest⟩ := sep_iff.mp (by framecalc using hmQDom :
    (FmpzMpolyAt stL (gsPtr + BitVec.ofNat 64 (40 * k)) (Gs[k]'hkG) ⋆ _) ml)
  obtain ⟨alG, hGCap⟩ := fmpzMpolyAt_to_atCap (hgNvEq.symm ▸ hnv) hGA
  have hmGCap := sep_iff.mpr ⟨mG, mGRest, huG, hdG, hGCap, hGRest⟩
  obtain ⟨dGk, hmGDom⟩ := withDom_intro hmGCap
  have hProdNeQ : prodPtr ≠ qsPtr + BitVec.ofNat 64 (40 * k) := by
    have h1 := withDom_elim (by framecalc using hmGDom :
      (WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆ _) ml)
    have h2 := withDom_elim (by framecalc using h1 :
      (WithDom (FmpzMpolyAtCap stL (qsPtr + BitVec.ofNat 64 (40 * k))
        (Qs[k]'hkQ) alQ) dQk ⋆ _) ml)
    exact mpolySlotCap_atCap_ne (m := ml) (by framecalc using h2)
  have hProdNeG : prodPtr ≠ gsPtr + BitVec.ofNat 64 (40 * k) := by
    have h1 := withDom_elim (by framecalc using hmGDom :
      (WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆ _) ml)
    have h2 := withDom_elim (by framecalc using h1 :
      (WithDom (FmpzMpolyAtCap stL (gsPtr + BitVec.ofNat 64 (40 * k))
        (Gs[k]'hkG) alG) dGk ⋆ _) ml)
    exact mpolySlotCap_atCap_ne (m := ml) (by framecalc using h2)
  have hQNeG : qsPtr + BitVec.ofNat 64 (40 * k) ≠ gsPtr + BitVec.ofNat 64 (40 * k) := by
    have h1 := withDom_elim (by framecalc using hmGDom :
      (WithDom (FmpzMpolyAtCap stL (qsPtr + BitVec.ofNat 64 (40 * k))
        (Qs[k]'hkQ) alQ) dQk ⋆ _) ml)
    have h2 := withDom_elim (by framecalc using h1 :
      (WithDom (FmpzMpolyAtCap stL (gsPtr + BitVec.ofNat 64 (40 * k))
        (Gs[k]'hkG) alG) dGk ⋆ _) ml)
    exact mpolyAtCap_disj_ne (m := ml) (by framecalc using h2)
  refine ⟨poolPtr, arenaPtr, stL, arL, Qs[k]'hkQ, Gs[k]'hkG,
    alProd, alQ, alG, dProd, dQk, dGk,
    Fg2 ⋆ Fq2 ⋆ WithDom (FmpzMpolyAtCap stL accPtr
      (gbLinearComb nv (Qs.take k) (Gs.take k)) alAcc) dAcc ⋆
      WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆ R,
    hstL, harL, hqNvEq.trans hgNvEq.symm, ?_, ?_⟩
  · simp only [FmpzMpolyBinCapPre, hProdNeQ, hProdNeG, hQNeG, ↓reduceIte]
    framecalc using hmGDom
  · intro rcM stM arM alProdM dProdM mM hrcM hstM hExtStM harM hExtArM _
    have hExtSt0M := PoolState.Extends.trans hExtStL hExtStM
    have hExtAr0M := ArenaState.Extends.trans hExtArL hExtArM
    refine ⟨fun h1M hmM => ?_, fun h0M hmM => ?_⟩
    · subst h1M
      simp only [FmpzMpolyBinCapPost, FmpzMpolyBinCapRest, hProdNeQ, hProdNeG,
        hQNeG, ↓reduceIte] at hmM
      apply hPostM1
      have hmM1 := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmM :
        (WithDom (FmpzMpolyAtCap stM (gsPtr + BitVec.ofNat 64 (40 * k))
          (Gs[k]'hkG) alG) dGk ⋆ _) mM))
      have hmM2 := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmM1 :
        (WithDom (FmpzMpolyAtCap stM (qsPtr + BitVec.ofNat 64 (40 * k))
          (Qs[k]'hkQ) alQ) dQk ⋆ _) mM))
      have hmM3 := hFg2Back stM _ mM hExtStM (by framecalc using hmM2)
      have hmM4 := hFq2Back stM _ mM hExtStM (by framecalc using hmM3)
      have hmAccM := withDom_mono_pred (fun _ h => FmpzMpolyAtCap.mono hExtStM h)
        (by framecalc using hmM4 :
          (WithDom (FmpzMpolyAtCap stL accPtr
            (gbLinearComb nv (Qs.take k) (Gs.take k)) alAcc) dAcc ⋆ _) mM)
      have hAccNeProd : accPtr ≠ prodPtr := by
        have h1 := withDom_elim (by framecalc using hmAccM :
          (WithDom (FmpzMpolyAtCap stM accPtr
            (gbLinearComb nv (Qs.take k) (Gs.take k)) alAcc) dAcc ⋆ _) mM)
        have h2 := withDom_elim (by framecalc using h1 :
          (WithDom (FmpzMpolyAtCap stM prodPtr
            (mpolyMul (Qs[k]'hkQ) (Gs[k]'hkG)) alProdM) dProdM ⋆ _) mM)
        exact mpolyAtCap_disj_ne (m := mM) (by framecalc using h2)
      refine ⟨poolPtr, arenaPtr, stM, arM,
        gbLinearComb nv (Qs.take k) (Gs.take k),
        mpolyMul (Qs[k]'hkQ) (Gs[k]'hkG),
        alAcc, alAcc, alProdM, dAcc, dAcc, dProdM,
        WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
          FmpzMpolyArrayAt stM qsPtr Qs ⋆ FmpzMpolyArrayAt stM gsPtr Gs ⋆ R,
        hstM, harM, hAccNvM.trans hqNvEq.symm, ?_, ?_⟩
      · simp only [FmpzMpolyBinCapPre, hAccNeProd, ↓reduceIte]
        framecalc using hmAccM
      · intro rcA stA arA alAccA dAccA mA hrcA hstA hExtStA harA hExtArA _
        have hExtSt0A := PoolState.Extends.trans hExtSt0M hExtStA
        have hExtAr0A := ArenaState.Extends.trans hExtAr0M hExtArA
        refine ⟨fun h1A hmA => ?_, fun h0A hmA => ?_⟩
        · subst h1A
          simp only [FmpzMpolyBinCapPost, FmpzMpolyBinCapRest, hAccNeProd, ↓reduceIte] at hmA
          apply hPostA1
          have hmQsA := fmpzMpolyArrayAt_mono_sep hExtStA (by framecalc using hmA :
            (FmpzMpolyArrayAt stM qsPtr Qs ⋆ _) mA)
          have hmGsA := fmpzMpolyArrayAt_mono_sep hExtStA (by framecalc using hmQsA :
            (FmpzMpolyArrayAt stM gsPtr Gs ⋆ _) mA)
          have hmProdSl := withDom_mono_pred
            (fun _ h => fmpzMpolyAtCap_to_slotCap h)
            (by framecalc using hmGsA :
              (WithDom (FmpzMpolyAtCap stA prodPtr
                (mpolyMul (Qs[k]'hkQ) (Gs[k]'hkG)) alProdM) dProdM ⋆ _) mA)
          rw [← hstepEq] at hmProdSl
          exact hNext stA arA alAccA alProdM dAccA dProdM mA hstA hExtSt0A harA
            hExtAr0A (by framecalc using hmProdSl)
        · subst h0A
          simp only [FmpzMpolyBinCapFail, FmpzMpolyBinCapRest, hAccNeProd, ↓reduceIte] at hmA
          apply hPostA0
          have hmQsA := fmpzMpolyArrayAt_mono_sep hExtStA (by framecalc using hmA :
            (FmpzMpolyArrayAt stM qsPtr Qs ⋆ _) mA)
          have hmGsA := fmpzMpolyArrayAt_mono_sep hExtStA (by framecalc using hmQsA :
            (FmpzMpolyArrayAt stM gsPtr Gs ⋆ _) mA)
          have hmR1 := gb_retire_withDom (by framecalc using hmGsA :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stA arA ⋆
              WithDom (FmpzMpolySlotCap accPtr alAccA) dAccA ⋆ _) mA)
          have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stA (arA.retire dAccA) ⋆
              WithDom (FmpzMpolyAtCap stA prodPtr
                (mpolyMul (Qs[k]'hkQ) (Gs[k]'hkG)) alProdM) dProdM ⋆ _) mA)
          exact hRet0 stA ((arA.retire dAccA).retire dProdM) mA hstA hExtSt0A
            (ArenaState.Wf.retire (ArenaState.Wf.retire harA))
            (ArenaState.Extends.trans hExtAr0A
              (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                (ArenaState.Extends.retire _ _)))
            (by framecalc using hmR2)
    · subst h0M
      simp only [FmpzMpolyBinCapFail, FmpzMpolyBinCapRest, hProdNeQ, hProdNeG,
        hQNeG, ↓reduceIte] at hmM
      apply hPostM0
      have hmM1 := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmM :
        (WithDom (FmpzMpolyAtCap stM (gsPtr + BitVec.ofNat 64 (40 * k))
          (Gs[k]'hkG) alG) dGk ⋆ _) mM))
      have hmM2 := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmM1 :
        (WithDom (FmpzMpolyAtCap stM (qsPtr + BitVec.ofNat 64 (40 * k))
          (Qs[k]'hkQ) alQ) dQk ⋆ _) mM))
      have hmM3 := hFg2Back stM _ mM hExtStM (by framecalc using hmM2)
      have hmM4 := hFq2Back stM _ mM hExtStM (by framecalc using hmM3)
      have hmR1 := gb_retire_withDom (by framecalc using hmM4 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆
          WithDom (FmpzMpolyAtCap stL accPtr
            (gbLinearComb nv (Qs.take k) (Gs.take k)) alAcc) dAcc ⋆ _) mM)
      have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM (arM.retire dAcc) ⋆
          WithDom (FmpzMpolySlotCap prodPtr alProdM) dProdM ⋆ _) mM)
      exact hRet0 stM ((arM.retire dAcc).retire dProdM) mM hstM hExtSt0M
        (ArenaState.Wf.retire (ArenaState.Wf.retire harM))
        (ArenaState.Extends.trans hExtAr0M
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
            (ArenaState.Extends.retire _ _)))
        (by framecalc using hmR2)

private theorem gb_comb_finish_set
    {ctxPtr poolPtr arenaPtr resPtr accPtr prodPtr qsPtr gsPtr : BitVec 64}
    {st stL : PoolState} {ar arL : ArenaState} {nv alAcc alProd : Nat}
    {Qs Gs : List FmpzMpoly} {dAcc dProd dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    (hstL : stL.Wf) (hExtStL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hml : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
      WithDom (FmpzMpolyAtCap stL accPtr (gbLinearComb nv Qs Gs) alAcc) dAcc ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
      FmpzMpolyArrayAt stL qsPtr Qs ⋆ FmpzMpolyArrayAt stL gsPtr Gs ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
        WithDom (FmpzMpolyAt st' resPtr (gbLinearComb nv Qs Gs)) dRes' ⋆
        FmpzMpolyArrayAt st' qsPtr Qs ⋆ FmpzMpolyArrayAt st' gsPtr Gs ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
        WithDom (FmpzMpolySlot resPtr) dRes' ⋆
        FmpzMpolyArrayAt st' qsPtr Qs ⋆ FmpzMpolyArrayAt st' gsPtr Gs ⋆ R) m' →
        Q (0#64, ()) m')) :
    fmpzMpolySetSpec (arenaPtr, resPtr, accPtr, ()) ml (fun r m' => Q (r.1, ()) m') X := by
  obtain ⟨mR0, mRRest, huR, hdR, ⟨⟨alRes, hRslot⟩, hRdom⟩, hRRest⟩ :=
    sep_iff.mp (by framecalc using hml : (WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆ _) ml)
  have hmResCap : (WithDom (FmpzMpolySlotCapNv resPtr nv alRes) dRes ⋆ _) ml :=
    sep_iff.mpr ⟨mR0, mRRest, huR, hdR, ⟨hRslot, hRdom⟩, hRRest⟩
  have hResNeAcc : resPtr ≠ accPtr := by
    have h1 := withDom_elim (by framecalc using hmResCap :
      (WithDom (FmpzMpolySlotCapNv resPtr nv alRes) dRes ⋆ _) ml)
    have h2 := withDom_elim (by framecalc using h1 :
      (WithDom (FmpzMpolyAtCap stL accPtr (gbLinearComb nv Qs Gs) alAcc) dAcc ⋆ _) ml)
    obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp (by framecalc using h2 :
      (FmpzMpolySlotCapNv resPtr nv alRes ⋆ _) ml)
    have h3 := sep_iff.mpr ⟨mA, mB, huA, hdA, fmpzMpolySlotCapNv_to_slotCap hA, hB⟩
    exact mpolySlotCap_atCap_ne (m := ml) (by framecalc using h3)
  have hmUnpL := mpolyCtxPtrs_unpack (by framecalc using hmResCap :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ _) ml)
  refine ⟨stL, arL, gbLinearComb nv Qs Gs, nv, alRes, alAcc, dRes, dAcc,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
      WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
      FmpzMpolyArrayAt stL qsPtr Qs ⋆ FmpzMpolyArrayAt stL gsPtr Gs ⋆ R,
    hstL, harL, ?_, ?_⟩
  · simp only [FmpzMpolyUnaryCapPre, hResNeAcc, ↓reduceIte]
    framecalc using hmUnpL
  · intro rcS arS alRes' dRes' mS hrcS harS hExtArS _ _
    have hExtAr0S := ArenaState.Extends.trans hExtArL hExtArS
    refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S
      simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, hResNeAcc, ↓reduceIte] at hmS
      have hmSP := mpolyCtxPtrs_pack (by framecalc using hmS :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
          FlintArenaAt arenaPtr arS ⋆ _) mS)
      have hmR1 := gb_retire_withDom (by framecalc using hmSP :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arS ⋆
          WithDom (FmpzMpolyAtCap stL accPtr (gbLinearComb nv Qs Gs) alAcc) dAcc ⋆ _) mS)
      have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL (arS.retire dAcc) ⋆
          WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆ _) mS)
      have hmResAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
        (by framecalc using hmR2 :
          (WithDom (FmpzMpolyAtCap stL resPtr (gbLinearComb nv Qs Gs) alRes') dRes' ⋆ _) mS)
      exact (hQ 1#64 stL ((arS.retire dAcc).retire dProd) dRes' mS (Or.inr rfl) hstL
        hExtStL (ArenaState.Wf.retire (ArenaState.Wf.retire harS))
        (ArenaState.Extends.trans hExtAr0S
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
            (ArenaState.Extends.retire _ _)))).1 rfl (by framecalc using hmResAt)
    · subst h0S
      simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hResNeAcc, ↓reduceIte] at hmS
      have hmSP := mpolyCtxPtrs_pack (by framecalc using hmS :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stL ⋆
          FlintArenaAt arenaPtr arS ⋆ _) mS)
      have hmR1 := gb_retire_withDom (by framecalc using hmSP :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arS ⋆
          WithDom (FmpzMpolyAtCap stL accPtr (gbLinearComb nv Qs Gs) alAcc) dAcc ⋆ _) mS)
      have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL (arS.retire dAcc) ⋆
          WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆ _) mS)
      have hmResSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
        (fun _ h => ⟨alRes', h⟩)
        (by framecalc using hmR2 :
          (WithDom (FmpzMpolySlotCap resPtr alRes') dRes' ⋆ _) mS)
      exact (hQ 0#64 stL ((arS.retire dAcc).retire dProd) dRes' mS (Or.inl rfl) hstL
        hExtStL (ArenaState.Wf.retire (ArenaState.Wf.retire harS))
        (ArenaState.Extends.trans hExtAr0S
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
            (ArenaState.Extends.retire _ _)))).2 rfl (by framecalc using hmResSl)

/-- **WP Soundness of `gb_linear_comb` (`<= std3`):**
`gb_linear_comb(ctx, res, qs, gs, ngens)` computes `gbLinearComb nv Qs Gs = ∑ qs[k] * gs[k]`. -/
theorem gb_linear_comb_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMul : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hAdd : Γ.Has "fmpz_mpoly_add" fmpzMpolyAddCapSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, gbLinearCombSpec xs m Q X → Func.wp Γ gb_linear_comb.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, qsPtr, gsPtr, ngens, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, nv, Qs, Gs, dRes, R, hst, har, hnv, hQsLen, hGsLen, hQsNv, hGsNv,
      hm, hQ⟩
  have hQsCanon : ∀ q ∈ Qs, mpolyIsCanonical q :=
    fmpzMpolyArrayAt_all_canonical (by framecalc using hm : (FmpzMpolyArrayAt st qsPtr Qs ⋆ _) m)
  have hGsCanon : ∀ g ∈ Gs, mpolyIsCanonical g :=
    fmpzMpolyArrayAt_all_canonical (by framecalc using hm : (FmpzMpolyArrayAt st gsPtr Gs ⋆ _) m)
  have hldNv : loadVal m i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nv) :=
    gb_slot_nv_nvars (by framecalc using hm : (WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆ _) m)
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hmUnp)
  have hRet0 : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
       FmpzMpolyArrayAt st' qsPtr Qs ⋆ FmpzMpolyArrayAt st' gsPtr Gs ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' m' hst' hExtSt' har' hExtAr' hm' => by
    have hmSl : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m' :=
      withDom_mono_pred (fun _ ⟨al, h⟩ => ⟨al, fmpzMpolySlotCapNv_to_slotCap h⟩)
        (by framecalc using hm' : (WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes m' (Or.inl rfl) hst' hExtSt' har' hExtAr').2 rfl
      (by framecalc using hmSl)
  have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
      else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
  dsimp only [Func.wp, gb_linear_comb, gb_linear_comb_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 nv, hldNv, arenaPtr, hldArena, ?_⟩
  -- Alloc `acc` (40B)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
    WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
    FmpzMpolyArrayAt st qsPtr Qs ⋆ FmpzMpolyArrayAt st gsPtr Gs ⋆ R,
    har, by framecalc using hmUnp, ?_⟩
  dsimp only; intro accPtr m1 hAlloc1
  rcases hAlloc1 with ⟨rfl, hm1⟩ | ⟨_, hAccNe, h40A, hwfAr1, hExtAr1, hm1⟩
  · -- `acc == 0` → second alloc runs, then returns 0
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
      FmpzMpolyArrayAt st qsPtr Qs ⋆ FmpzMpolyArrayAt st gsPtr Gs ⋆ R,
      har, by framecalc using hm1, ?_⟩
    dsimp only; intro prodPtr m2 hAlloc2
    rcases hAlloc2 with ⟨rfl, hm2⟩ | ⟨_, _, _, hwfAr2, hExtAr2, hm2⟩
    · fbranch h1 h2
      · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr ar ⋆ _) m2)
        exact hRet0 st ar m2 hst (PoolState.Extends.refl st) har (ArenaState.Extends.refl ar)
          (by framecalc using hmP)
      · exact absurd rfl h2
    · rw [hal40] at hwfAr2 hExtAr2 hm2
      fbranch h1 h2
      · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr (ar.bump 40) ⋆ _) m2)
        obtain ⟨Dp, hmR⟩ := gb_retire_region40 (by framecalc using hmP :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.bump 40) ⋆ region prodPtr 40 ⋆ _) m2)
        exact hRet0 st ((ar.bump 40).retire Dp) m2 hst (PoolState.Extends.refl st)
          (ArenaState.Wf.retire hwfAr2)
          (ArenaState.Extends.trans hExtAr2 (ArenaState.Extends.retire _ _))
          (by framecalc using hmR)
      · exact absurd rfl h2
  · rw [hal40] at h40A hwfAr1 hExtAr1 hm1
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.bump 40,
      region accPtr 40 ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
      FmpzMpolyArrayAt st qsPtr Qs ⋆ FmpzMpolyArrayAt st gsPtr Gs ⋆ R,
      hwfAr1, by framecalc using hm1, ?_⟩
    dsimp only; intro prodPtr m2 hAlloc2
    rcases hAlloc2 with ⟨rfl, hm2⟩ | ⟨_, hProdNe, h40P, hwfAr2, hExtAr2, hm2⟩
    · fbranch h1 h2
      · exact absurd h1 hAccNe
      fbranch h3 h4
      · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr (ar.bump 40) ⋆ _) m2)
        obtain ⟨Da, hmR⟩ := gb_retire_region40 (by framecalc using hmP :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.bump 40) ⋆ region accPtr 40 ⋆ _) m2)
        exact hRet0 st ((ar.bump 40).retire Da) m2 hst (PoolState.Extends.refl st)
          (ArenaState.Wf.retire hwfAr1)
          (ArenaState.Extends.trans hExtAr1 (ArenaState.Extends.retire _ _))
          (by framecalc using hmR)
      · exact absurd rfl h4
    · rw [hal40] at h40P hwfAr2 hExtAr2 hm2
      have hExtAr02 : ar.Extends ((ar.bump 40).bump 40) := ArenaState.Extends.trans hExtAr1 hExtAr2
      fbranch h1 h2
      · exact absurd h1 hAccNe
      fbranch h3 h4
      · exact absurd h3 hProdNe
      obtain ⟨a0, a1, a2, a3, a4, hmA⟩ := region_to_fmpzMpolyHdr_sep
        (by framecalc using hm2 : (region accPtr 40 ⋆ _) m2)
      obtain ⟨p0, p1, p2, p3, p4, hmAP⟩ := region_to_fmpzMpolyHdr_sep
        (by framecalc using hmA : (region prodPtr 40 ⋆ _) m2)
      have hmAPP := mpolyCtxPtrs_pack (m := m2) (by framecalc using hmAP :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FlintArenaAt arenaPtr ((ar.bump 40).bump 40) ⋆ _) m2)
      wp_unfold
      obtain ⟨hsA0, hsA1, hsA2, hsA3, hsA4, hsP0, hsP1, hsP2, hsP3, hsP4,
        dAcc0, dProd0, hmInit⟩ :=
        gb_store_hdr5_pair (p1 := accPtr) (p2 := prodPtr) (m := m2) hnv
          (by framecalc using hmAPP)
      refine ⟨hsA0, hsA1, hsA2, hsA3, hsA4, hsP0, hsP1, hsP2, hsP3, hsP4, ?_⟩
      -- Convert `acc` to `FmpzMpolyAtCap st accPtr (mpolyZero nv) 0`, `prod` to `SlotCap`
      rw [sep_assoc] at hmInit
      have hmAcc0 := mpolyAt_zero_init (st := st) hnv hmInit
      rw [sep_comm_l (WithDom (FmpzMpolyAtCap st accPtr (mpolyZero nv) 0) dAcc0)] at hmAcc0
      have hmProd0 := withDom_mono_pred (fun _ h => fmpzMpolySlotCapNv_to_slotCap h) hmAcc0
      -- Main accumulation loop over `k < ngens`
      fwhile_vars (μ := fun k => ngens.toNat - k.toNat)
        (inv := fun k ml =>
          ∃ (stL : PoolState) (arL : ArenaState) (alAcc alProd : Nat)
            (dAcc dProd : BitVec 64 → Prop),
            k.toNat ≤ ngens.toNat ∧ stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
             WithDom (FmpzMpolyAtCap stL accPtr
               (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)) alAcc) dAcc ⋆
             WithDom (FmpzMpolySlotCap prodPtr alProd) dProd ⋆
             WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
             FmpzMpolyArrayAt stL qsPtr Qs ⋆
             FmpzMpolyArrayAt stL gsPtr Gs ⋆ R) ml)
      · rintro ⟨stL, arL, alAcc, alProd, dAcc, dProd, hkLe, hstL, hExtStL, harL, hExtArL, hml⟩
        fbranch hkLt hkGe
        · have hkQ : k.toNat < Qs.length := by omega
          have hkG : k.toNat < Gs.length := by omega
          have h40k : k * 40 = BitVec.ofNat 64 (40 * k.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_mul, Nat.mul_comm]
          have hqAddr : qsPtr + k * 40 = qsPtr + BitVec.ofNat 64 (40 * k.toNat) := by
            rw [h40k]
          have hgAddr : gsPtr + k * 40 = gsPtr + BitVec.ofNat 64 (40 * k.toNat) := by
            rw [h40k]
          obtain ⟨Fq, hFq, hFqBack⟩ := fmpzMpolyArrayAt_split_elem hkQ
            (by framecalc using hml : (FmpzMpolyArrayAt stL qsPtr Qs ⋆ _) ml)
          obtain ⟨hldQnv, hldQlen⟩ := mpolyAt_load_nvars_len (by rw [sep_assoc] at hFq; exact hFq)
          have hqNvEq : (Qs[k.toNat]'hkQ).nvars = nv := hQsNv _ (List.getElem_mem hkQ)
          rw [hqNvEq] at hldQnv
          obtain ⟨Fg, hFg, hFgBack⟩ := fmpzMpolyArrayAt_split_elem hkG
            (by framecalc using hml : (FmpzMpolyArrayAt stL gsPtr Gs ⋆ _) ml)
          obtain ⟨hldGnv, hldGlen⟩ := mpolyAt_load_nvars_len (by rw [sep_assoc] at hFg; exact hFg)
          have hgNvEq : (Gs[k.toNat]'hkG).nvars = nv := hGsNv _ (List.getElem_mem hkG)
          rw [hgNvEq] at hldGnv
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := BitVec.isLt ngens; omega)]
          have hstepEq := gbLinearComb_take_succ nv Qs Gs hkQ hkG
          have hAccCan : mpolyIsCanonical (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)) :=
            (gbLinearComb_isCanonical nv (Qs.take k.toNat) (Gs.take k.toNat)
              (fun q hq => ⟨hQsNv q (List.mem_of_mem_take hq),
                hQsCanon q (List.mem_of_mem_take hq)⟩)
              (fun g hg => ⟨hGsNv g (List.mem_of_mem_take hg),
                hGsCanon g (List.mem_of_mem_take hg)⟩)).2
          wp_unfold
          rw [hqAddr, hgAddr]
          refine ⟨BitVec.ofNat 64 nv, hldQnv, ?_⟩
          fbranch hqNe hqEq
          · exact absurd rfl hqNe
          refine ⟨BitVec.ofNat 64 nv, hldGnv, ?_⟩
          fbranch hgNe hgEq
          · exact absurd rfl hgNe
          intro Js hJs
          have hNext : ∀ (stN : PoolState) (arN : ArenaState) (alAccN alProdN : Nat)
              (dAccN dProdN : BitVec 64 → Prop) (mN : Mem 64),
              stN.Wf → st.Extends stN → arN.Wf → ar.Extends arN →
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stN arN ⋆
               WithDom (FmpzMpolyAtCap stN accPtr
                 (gbLinearComb nv (Qs.take (k.toNat + 1)) (Gs.take (k.toNat + 1))) alAccN) dAccN ⋆
               WithDom (FmpzMpolySlotCap prodPtr alProdN) dProdN ⋆
               WithDom (FmpzMpolySlotNv resPtr nv) dRes ⋆
               FmpzMpolyArrayAt stN qsPtr Qs ⋆
               FmpzMpolyArrayAt stN gsPtr Gs ⋆ R) mN →
              Js.1 () mN :=
            fun stN arN alAccN alProdN dAccN dProdN mN hstN hExtN harN hArN hmN => by
            apply hJs.1 () mN
            wp_unfold
            refine hBack (k + 1#64) mN (by omega)
              ⟨stN, arN, alAccN, alProdN, dAccN, dProdN, by omega, hstN, hExtN, harN, hArN, ?_⟩
            rw [hk1]; exact hmN
          wp_unfold
          rw [hqAddr, hgAddr]
          refine ⟨BitVec.ofNat 64 (Qs[k.toNat]'hkQ).terms.length, hldQlen, ?_⟩
          fbranch hqPos hqZero
          · refine ⟨BitVec.ofNat 64 (Gs[k.toNat]'hkG).terms.length, hldGlen, ?_⟩
            fbranch hgPos hgZero
            · -- Both `Qs[k]` and `Gs[k]` nonzero: call `fmpz_mpoly_mul` then `fmpz_mpoly_add`
              have hAccNvM : (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)).nvars = nv :=
                (gbLinearComb_isCanonical nv (Qs.take k.toNat) (Gs.take k.toNat)
                  (fun q hq => ⟨hQsNv q (List.mem_of_mem_take hq),
                    hQsCanon q (List.mem_of_mem_take hq)⟩)
                  (fun g hg => ⟨hGsNv g (List.mem_of_mem_take hg),
                    hGsCanon g (List.mem_of_mem_take hg)⟩)).1
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              exact gb_comb_mul_add_step hnv hstL hExtStL harL hExtArL hkQ hkG
                hqNvEq hgNvEq hAccNvM hstepEq hml hRet0 hNext
                (fun mM h0 => by
                  fbranch hMeq0 hMne0
                  · exact h0
                  · exact absurd rfl hMne0)
                (fun mM hAddPre => by
                  fbranch hMeq0 hMne0
                  · exact absurd hMeq0 (by decide)
                  · refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]; exact hAddPre)
                (fun mA h0 => by
                  fbranch hAeq0 hAne0
                  · exact h0
                  · exact absurd rfl hAne0)
                (fun mA h1 => by
                  fbranch hAeq0 hAne0
                  · exact absurd hAeq0 (by decide)
                  · exact h1)
            · -- `Gs[k].length == 0` → `mpolyMul Qs[k] Gs[k] = mpolyZero nv`
              have hgNil : (Gs[k.toNat]'hkG).terms = [] := by
                have h0 : (Gs[k.toNat]'hkG).terms.length = 0 := by
                  have hlt : (Gs[k.toNat]'hkG).terms.length < 2 ^ 56 := by
                    obtain ⟨_, _, _, _, hGA, _⟩ := sep_iff.mp (by framecalc using hFg :
                      (FmpzMpolyAt stL (gsPtr + BitVec.ofNat 64 (40 * k.toNat))
                        (Gs[k.toNat]'hkG) ⋆ _) ml)
                    obtain ⟨_, _, hs, ct, _, _, _, hhsLen, hal, _, _, _⟩ := hGA
                    omega
                  simp only [BitVec.toNat_ofNat] at hgZero
                  have h0z : (0 : BitVec 64).toNat = 0 := rfl
                  have hmod : (Gs[k.toNat]'hkG).terms.length % 2 ^ 64 =
                      (Gs[k.toNat]'hkG).terms.length := Nat.mod_eq_of_lt (by omega)
                  omega
                exact List.eq_nil_of_length_eq_zero h0
              have hmul0 : mpolyMul (Qs[k.toNat]'hkQ) (Gs[k.toNat]'hkG) = mpolyZero nv := by
                have hfm :
                    (Qs[k.toNat]'hkQ).terms.flatMap (fun _ => ([] : List MpolyTerm)) = [] := by
                  induction (Qs[k.toNat]'hkQ).terms <;> simp [*]
                simp [mpolyMul, hgNil, hfm, hqNvEq, mpolyCanon, mpolyZero]
              have hAccEq : gbLinearComb nv (Qs.take (k.toNat + 1)) (Gs.take (k.toNat + 1)) =
                  gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat) := by
                rw [hstepEq, hmul0]
                have hnvAcc : (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)).nvars = nv :=
                  (gbLinearComb_isCanonical nv (Qs.take k.toNat) (Gs.take k.toNat)
                    (fun q hq => ⟨hQsNv q (List.mem_of_mem_take hq),
                      hQsCanon q (List.mem_of_mem_take hq)⟩)
                    (fun g hg => ⟨hGsNv g (List.mem_of_mem_take hg),
                      hGsCanon g (List.mem_of_mem_take hg)⟩)).1
                rw [show mpolyZero nv =
                  mpolyZero (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)).nvars by
                  rw [hnvAcc]]
                exact mpolyAdd_zero hAccCan
              rw [← hAccEq] at hml
              exact hNext stL arL alAcc alProd dAcc dProd ml hstL hExtStL harL hExtArL hml
          · -- `Qs[k].length == 0` → `mpolyMul Qs[k] Gs[k] = mpolyZero nv`
            have hqNil : (Qs[k.toNat]'hkQ).terms = [] := by
              have h0 : (Qs[k.toNat]'hkQ).terms.length = 0 := by
                have hlt : (Qs[k.toNat]'hkQ).terms.length < 2 ^ 56 := by
                  obtain ⟨_, _, _, _, hQA, _⟩ := sep_iff.mp (by framecalc using hFq :
                    (FmpzMpolyAt stL (qsPtr + BitVec.ofNat 64 (40 * k.toNat))
                      (Qs[k.toNat]'hkQ) ⋆ _) ml)
                  obtain ⟨_, _, hs, ct, _, _, _, hhsLen, hal, _, _, _⟩ := hQA
                  omega
                simp only [BitVec.toNat_ofNat] at hqZero
                have h0z : (0 : BitVec 64).toNat = 0 := rfl
                have hmod : (Qs[k.toNat]'hkQ).terms.length % 2 ^ 64 =
                    (Qs[k.toNat]'hkQ).terms.length := Nat.mod_eq_of_lt (by omega)
                omega
              exact List.eq_nil_of_length_eq_zero h0
            have hmul0 : mpolyMul (Qs[k.toNat]'hkQ) (Gs[k.toNat]'hkG) = mpolyZero nv := by
              simp [mpolyMul, hqNil, hqNvEq, mpolyCanon, mpolyZero]
            have hAccEq : gbLinearComb nv (Qs.take (k.toNat + 1)) (Gs.take (k.toNat + 1)) =
                gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat) := by
              rw [hstepEq, hmul0]
              have hnvAcc : (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)).nvars = nv :=
                (gbLinearComb_isCanonical nv (Qs.take k.toNat) (Gs.take k.toNat)
                  (fun q hq => ⟨hQsNv q (List.mem_of_mem_take hq),
                    hQsCanon q (List.mem_of_mem_take hq)⟩)
                  (fun g hg => ⟨hGsNv g (List.mem_of_mem_take hg),
                    hGsCanon g (List.mem_of_mem_take hg)⟩)).1
              rw [show mpolyZero nv =
                mpolyZero (gbLinearComb nv (Qs.take k.toNat) (Gs.take k.toNat)).nvars by
                rw [hnvAcc]]
              exact mpolyAdd_zero hAccCan
            rw [← hAccEq] at hml
            exact hNext stL arL alAcc alProd dAcc dProd ml hstL hExtStL harL hExtArL hml
        · -- Loop done (`k = ngens`): call `fmpz_mpoly_set(arena, res, acc)`
          have hkEq : k.toNat = ngens.toNat := by omega
          have hTakeQ : Qs.take k.toNat = Qs := List.take_of_length_le (by omega)
          have hTakeG : Gs.take k.toNat = Gs := List.take_of_length_le (by omega)
          rw [hTakeQ, hTakeG] at hml
          refine wp_call_spec hSet ?_; dsimp only [wp, vals, Arg.val]
          exact gb_comb_finish_set hstL hExtStL harL hExtArL hml hQ
      · wp_unfold
        refine hJ 0#64 _ ⟨st, (ar.bump 40).bump 40, 0, 0, dAcc0, dProd0,
          Nat.zero_le _, hst, PoolState.Extends.refl st, hwfAr2, hExtAr02, ?_⟩
        have h0comb : gbLinearComb nv (Qs.take (0#64).toNat) (Gs.take (0#64).toNat) =
            mpolyZero nv := rfl
        rw [h0comb]
        simp only [sep_assoc] at hmProd0 ⊢
        rw [sep_comm_l (WithDom (FmpzMpolySlotCap prodPtr 0) dProd0)
            (WithDom (FmpzMpolyAtCap st accPtr (mpolyZero nv) 0) dAcc0),
          sep_comm_l (WithDom (FmpzMpolySlotCap prodPtr 0) dProd0)
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ((ar.bump 40).bump 40)),
          sep_comm_l (WithDom (FmpzMpolyAtCap st accPtr (mpolyZero nv) 0) dAcc0)
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ((ar.bump 40).bump 40))] at hmProd0
        exact hmProd0

#assert_std3 fmpzMpolyArrayAt_split_elem
#assert_std3 gbLinearComb_take_succ
#assert_std3 gb_linear_comb_wp

end

end LeanQbe.T.Examples.Flint.Proofs
