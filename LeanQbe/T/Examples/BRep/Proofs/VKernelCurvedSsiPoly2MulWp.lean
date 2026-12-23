/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Exact Bivariate Polynomial Multiplication WP Proof (`VKernelCurvedSsiPoly2MulWp`, fn 8)

Proves `brep_vkssi_poly2_mul_wp`: exact trimmed bivariate polynomial product
`eval(out, u, v) = eval(a, u, v) * eval(b, u, v)` over `CReal` (split from
`VKernelCurvedSsiPoly2Wp.lean` for modularity and `< 2,500` LOC / `<= 450` L-per-decl hygiene).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

private def vkSsiMulSumIb (a b : VkAlgPoly2) (ja ia jb ibMax j i : Nat) : Int :=
  (List.range ibMax).foldl (fun accIb ib =>
    if ja + jb = j ∧ ia + ib = i then
      accIb + vkSsiPoly2Coeff a ja ia * vkSsiPoly2Coeff b jb ib
    else accIb) 0

private def vkSsiMulSumJb (a b : VkAlgPoly2) (bLu ja ia jbMax j i : Nat) : Int :=
  (List.range jbMax).foldl (fun accJb jb =>
    accJb + vkSsiMulSumIb a b ja ia jb bLu j i) 0

private def vkSsiMulSumIa (a b : VkAlgPoly2) (bLu bLv ja iaMax j i : Nat) : Int :=
  (List.range iaMax).foldl (fun accI ia =>
    accI + vkSsiMulSumJb a b bLu ja ia bLv j i) 0

private def vkSsiMulSumJa (a b : VkAlgPoly2) (aLu bLu bLv jaMax j i : Nat) : Int :=
  (List.range jaMax).foldl (fun accJ ja =>
    accJ + vkSsiMulSumIa a b bLu bLv ja aLu j i) 0

private theorem vkSsiMulSumIb_succ (a b : VkAlgPoly2) (ja ia jb ib j i : Nat) :
    vkSsiMulSumIb a b ja ia jb (ib + 1) j i =
      if ja + jb = j ∧ ia + ib = i then
        vkSsiMulSumIb a b ja ia jb ib j i + vkSsiPoly2Coeff a ja ia * vkSsiPoly2Coeff b jb ib
      else vkSsiMulSumIb a b ja ia jb ib j i := by
  unfold vkSsiMulSumIb
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkSsiMulSumJb_succ (a b : VkAlgPoly2) (bLu ja ia jb j i : Nat) :
    vkSsiMulSumJb a b bLu ja ia (jb + 1) j i =
      vkSsiMulSumJb a b bLu ja ia jb j i + vkSsiMulSumIb a b ja ia jb bLu j i := by
  unfold vkSsiMulSumJb
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkSsiMulSumIa_succ (a b : VkAlgPoly2) (bLu bLv ja ia j i : Nat) :
    vkSsiMulSumIa a b bLu bLv ja (ia + 1) j i =
      vkSsiMulSumIa a b bLu bLv ja ia j i + vkSsiMulSumJb a b bLu ja ia bLv j i := by
  unfold vkSsiMulSumIa
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkSsiMulSumJa_succ (a b : VkAlgPoly2) (aLu bLu bLv ja j i : Nat) :
    vkSsiMulSumJa a b aLu bLu bLv (ja + 1) j i =
      vkSsiMulSumJa a b aLu bLu bLv ja j i + vkSsiMulSumIa a b bLu bLv ja aLu j i := by
  unfold vkSsiMulSumJa
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkSsiMulSumJb_zero_a {a b : VkAlgPoly2} {bLu ja ia bLv j i : Nat}
    (ha0 : vkSsiPoly2Coeff a ja ia = 0) :
    vkSsiMulSumJb a b bLu ja ia bLv j i = 0 := by
  have hIb : ∀ jb n, vkSsiMulSumIb a b ja ia jb n j i = 0 := by
    intro jb n; induction n with
    | zero => rfl
    | succ k ih => rw [vkSsiMulSumIb_succ, ih, ha0, Int.zero_mul, Int.add_zero]; split <;> rfl
  induction bLv with
  | zero => rfl
  | succ k ih => rw [vkSsiMulSumJb_succ, ih, hIb k bLu]; rfl

private def vkSsiMulGridOk (limbs : List Nat) (outSu nu nv : Nat)
    (oGrid : List VkAlgNumModel) (target : Nat → Nat → Int) : Prop :=
  (∀ j, j < vkAlgMaxBivLen → ∀ i, i < outSu →
    vkAlgNumVal limbs (oGrid.getD (j * outSu + i) default) = target j i) ∧
  (∀ j, j < vkAlgMaxBivLen → ∀ i, i < outSu →
    (nv ≤ j ∨ nu ≤ i) → (oGrid.getD (j * outSu + i) default).len = 0)

private theorem vkSsiMulGridOk_congr {limbs : List Nat} {outSu nu nv : Nat}
    {oGrid : List VkAlgNumModel} {t1 t2 : Nat → Nat → Int}
    (h : vkSsiMulGridOk limbs outSu nu nv oGrid t1)
    (heq : ∀ j i, t1 j i = t2 j i) :
    vkSsiMulGridOk limbs outSu nu nv oGrid t2 :=
  ⟨fun j hj i hi => (h.1 j hj i hi).trans (heq j i), h.2⟩

private theorem vkSsiMulGridOk_step_set {stI stA : VkAlgArenaState} {outSu nu nv : Nat}
    {oGrid : List VkAlgNumModel} {resA : VkAlgNumModel} {target : Nat → Nat → Int}
    {oj oi : Nat} {delta : Int}
    (hwfI : stI.Wf) (hwfA : stA.Wf) (hext : stI.Extends stA)
    (hgl : oGrid.length = vkAlgMaxBivLen * outSu) (hin : ∀ n ∈ oGrid, VkSsiNumInArena stI n)
    (hoj : oj < nv) (hoi : oi < nu) (hnu : nu ≤ outSu) (hnv : nv ≤ vkAlgMaxBivLen)
    (hok : vkSsiMulGridOk stI.limbs outSu nu nv oGrid target)
    (hval : vkAlgNumVal stA.limbs resA = target oj oi + delta) :
    vkSsiMulGridOk stA.limbs outSu nu nv (oGrid.set (oj * outSu + oi) resA)
      (fun j i => if oj = j ∧ oi = i then target j i + delta else target j i) := by
  have hidxLt : oj * outSu + oi < oGrid.length := by
    have h' : (oj + 1) * outSu ≤ vkAlgMaxBivLen * outSu := Nat.mul_le_mul_right outSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'; omega
  have hidxInj : ∀ j i, i < outSu → j * outSu + i = oj * outSu + oi → j = oj ∧ i = oi := by
    intro j i hi heq
    have hpos : 0 < outSu := by omega
    have hd : (j * outSu + i) / outSu = (oj * outSu + oi) / outSu := congrArg (· / outSu) heq
    have hm : (j * outSu + i) % outSu = (oj * outSu + oi) % outSu := congrArg (· % outSu) heq
    rw [Nat.mul_comm j outSu, Nat.mul_comm oj outSu, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hi, Nat.div_eq_of_lt (by omega : oi < outSu)] at hd
    rw [Nat.mul_comm j outSu, Nat.mul_comm oj outSu, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : oi < outSu)] at hm
    omega
  refine ⟨fun j hj i hi => ?_, fun j hj i hi hor => ?_⟩
  · have hlt : j * outSu + i < oGrid.length := by
      have h' : (j + 1) * outSu ≤ vkAlgMaxBivLen * outSu := Nat.mul_le_mul_right outSu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    by_cases heq : oj = j ∧ oi = i
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hgd : (oGrid.set (oj * outSu + oi) resA).getD (oj * outSu + oi) default = resA := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidxLt]),
          Option.getD_some, List.getElem_set_self]
      rw [hgd]; exact hval
    · simp only [heq, ↓reduceIte]
      have hne : j * outSu + i ≠ oj * outSu + oi := fun h =>
        heq (let ⟨h1, h2⟩ := hidxInj j i hi h; ⟨h1.symm, h2.symm⟩)
      have hgd : (oGrid.set (oj * outSu + oi) resA).getD (j * outSu + i) default =
          oGrid[j * outSu + i]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
          List.getElem_set_ne (Ne.symm hne)]
      have hgd0 : oGrid.getD (j * outSu + i) default = oGrid[j * outSu + i]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hgd, vkSsiNumVal_extends hwfI hwfA hext (hin _ (List.getElem_mem hlt)), ← hgd0]
      exact hok.1 j hj i hi
  · have hlt : j * outSu + i < oGrid.length := by
      have h' : (j + 1) * outSu ≤ vkAlgMaxBivLen * outSu := Nat.mul_le_mul_right outSu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    have hne : j * outSu + i ≠ oj * outSu + oi := fun h => by
      have ⟨h1, h2⟩ := hidxInj j i hi h; omega
    have hgd : (oGrid.set (oj * outSu + oi) resA).getD (j * outSu + i) default =
        oGrid.getD (j * outSu + i) default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        List.getElem_set_ne (Ne.symm hne), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hgd]; exact hok.2 j hj i hi hor

private theorem vkSsi_poly2_mul_zero_eval {polyA polyB : VkAlgPoly2} {aLu aLv bLu bLv : Nat}
    (haV : polyA.length ≤ aLv) (haU : ∀ r ∈ polyA, r.length ≤ aLu)
    (hbV : polyB.length ≤ bLv) (hbU : ∀ r ∈ polyB, r.length ≤ bLu)
    (hor : aLu = 0 ∨ aLv = 0 ∨ bLu = 0 ∨ bLv = 0) (u v : CReal) :
    vkAlgEvalPoly2Real [] u v = vkAlgEvalPoly2Real polyA u v * vkAlgEvalPoly2Real polyB u v := by
  rcases hor with h | h | h | h
  · exact vkSsi_evalPoly2Real_mul (h := []) (hLu := 0) (hLv := aLv + bLv) haV haU hbV hbU
      (Nat.zero_le _) (fun _ hr => by cases hr)
      (fun _ _ ha _ => by omega) (fun _ _ _ _ => by omega) (fun _ _ _ hi => by cases hi) u v
  · exact vkSsi_evalPoly2Real_mul (h := []) (hLu := aLu + bLu) (hLv := 0) haV haU hbV hbU
      (Nat.zero_le _) (fun _ hr => by cases hr)
      (fun _ _ _ _ => by omega) (fun _ _ ha _ => by omega) (fun _ _ hj _ => by cases hj) u v
  · exact vkSsi_evalPoly2Real_mul (h := []) (hLu := 0) (hLv := aLv + bLv) haV haU hbV hbU
      (Nat.zero_le _) (fun _ hr => by cases hr)
      (fun _ _ _ hb => by omega) (fun _ _ _ _ => by omega) (fun _ _ _ hi => by cases hi) u v
  · exact vkSsi_evalPoly2Real_mul (h := []) (hLu := aLu + bLu) (hLv := 0) haV haU hbV hbU
      (Nat.zero_le _) (fun _ hr => by cases hr)
      (fun _ _ _ _ => by omega) (fun _ _ _ hb => by omega) (fun _ _ hj _ => by cases hj) u v

private theorem vkSsi_poly2_mul_dim_pos {n : Nat}
    (h : CmpOp.evalBits CmpOp.eq (BitVec.ofNat 64 n) (0 : BitVec 64) = false) : 0 < n := by
  simp only [CmpOp.evalBits] at h
  have hne : BitVec.ofNat 64 n ≠ 0#64 := of_decide_eq_false h
  cases n with | zero => exact absurd rfl hne | succ _ => omega

private theorem vkSsi_poly2_mul_dim_sub1 {x y : Nat}
    (hx : x ≤ vkAlgMaxBivLen) (hy : y ≤ vkAlgMaxBivLen) (hxp : 0 < x) (hyp : 0 < y) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 y - 1#64).toNat = x + y - 1 ∧
    BitVec.ofNat 64 x + BitVec.ofNat 64 y - (1 : BitVec 64) = BitVec.ofNat 64 (x + y - 1) := by
  have hxEq := vkSsi_bv64_ofNat_toNat (n := x) (by unfold vkAlgMaxBivLen at *; omega)
  have hyEq := vkSsi_bv64_ofNat_toNat (n := y) (by unfold vkAlgMaxBivLen at *; omega)
  have h1 : (BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat = x + y := by
    rw [vkSsi_bv64_add_toNat (by rw [hxEq, hyEq]; unfold vkAlgMaxBivLen at *; omega), hxEq, hyEq]
  have hTo : (BitVec.ofNat 64 x + BitVec.ofNat 64 y - 1#64).toNat = x + y - 1 := by
    rw [vkSsi_bv64_sub1_toNat (by omega), h1]
  refine ⟨hTo, BitVec.eq_of_toNat_eq ?_⟩
  rw [show (1 : BitVec 64) = 1#64 from rfl, hTo,
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)]

private theorem vkSsi_poly2_mul_ib_step_ok
    {st stIb stM stA : VkAlgArenaState} {polyA polyB : VkAlgPoly2}
    {aGrid bGrid oGridIb : List VkAlgNumModel} {t3 resA : VkAlgNumModel}
    {aSu bSu outSu aLu aLv bLu bLv ja ia jb ib : Nat} {tgtJb : Nat → Nat → Int}
    (hwf0 : st.Wf) (hwfIb : stIb.Wf) (hwfM : stM.Wf) (hwfA : stA.Wf)
    (hextIb : st.Extends stIb) (hextM : stIb.Extends stM) (hextA : stM.Extends stA)
    (hoGlIb : oGridIb.length = vkAlgMaxBivLen * outSu)
    (hoInIb : ∀ n ∈ oGridIb, VkSsiNumInArena stIb n)
    (hoInM : ∀ n ∈ oGridIb, VkSsiNumInArena stM n)
    (hjaLt : ja < aLv) (hiaLt : ia < aLu) (hjbLt : jb < bLv) (hibLt : ib < bLu)
    (hNuLeSu : aLu + bLu - 1 ≤ outSu) (hNvLe13 : aLv + bLv - 1 ≤ vkAlgMaxBivLen)
    (haIdxLt : ja * aSu + ia < aGrid.length) (hbIdxLt : jb * bSu + ib < bGrid.length)
    (hoIdxLt : (ja + jb) * outSu + (ia + ib) < oGridIb.length)
    (haIn : VkSsiNumInArena st (aGrid[ja * aSu + ia]'haIdxLt))
    (hbIn : VkSsiNumInArena st (bGrid[jb * bSu + ib]'hbIdxLt))
    (haCoeffEq : vkSsiPoly2Coeff polyA ja ia = vkAlgNumVal st.limbs (aGrid[ja * aSu + ia]'haIdxLt))
    (hbCoeffEq : vkSsiPoly2Coeff polyB jb ib = vkAlgNumVal st.limbs (bGrid[jb * bSu + ib]'hbIdxLt))
    (ht3Val : vkAlgNumVal stM.limbs t3 =
      vkAlgNumVal stIb.limbs (aGrid[ja * aSu + ia]'haIdxLt) *
      vkAlgNumVal stIb.limbs (bGrid[jb * bSu + ib]'hbIdxLt))
    (hResIn : VkSsiNumInArena stA resA)
    (hResVal : vkAlgNumVal stA.limbs resA =
      vkAlgNumVal stM.limbs (vkSsiNumNormPad (oGridIb[(ja + jb) * outSu + (ia + ib)]'hoIdxLt)) +
      vkAlgNumVal stM.limbs t3)
    (hoOkIb : vkSsiMulGridOk stIb.limbs outSu (aLu + bLu - 1) (aLv + bLv - 1) oGridIb
      (fun j i => tgtJb j i + vkSsiMulSumIb polyA polyB ja ia jb ib j i)) :
    let oidx := (ja + jb) * outSu + (ia + ib)
    (∀ n ∈ oGridIb.set oidx resA, VkSsiNumInArena stA n) ∧
    vkSsiMulGridOk stA.limbs outSu (aLu + bLu - 1) (aLv + bLv - 1) (oGridIb.set oidx resA)
      (fun j i => tgtJb j i + vkSsiMulSumIb polyA polyB ja ia jb (ib + 1) j i) := by
  let oidx := (ja + jb) * outSu + (ia + ib)
  have hGdO : oGridIb.getD oidx default = oGridIb[oidx]'hoIdxLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoIdxLt, Option.getD_some]
  have hOldM : vkAlgNumVal stM.limbs (vkSsiNumNormPad (oGridIb[oidx]'hoIdxLt)) =
      tgtJb (ja + jb) (ia + ib) + vkSsiMulSumIb polyA polyB ja ia jb ib (ja + jb) (ia + ib) := by
    rw [vkSsiNumNormPad_val,
      vkSsiNumVal_extends hwfIb hwfM hextM (hoInIb _ (List.getElem_mem hoIdxLt)), ← hGdO]
    exact hoOkIb.1 _ (by omega) _ (by omega)
  have ht3Exact : vkAlgNumVal stM.limbs t3 =
      vkSsiPoly2Coeff polyA ja ia * vkSsiPoly2Coeff polyB jb ib := by
    rw [ht3Val, vkSsiNumVal_extends hwf0 hwfIb hextIb haIn,
      vkSsiNumVal_extends hwf0 hwfIb hextIb hbIn, haCoeffEq, hbCoeffEq]
  have hResExact : vkAlgNumVal stA.limbs resA =
      (tgtJb (ja + jb) (ia + ib) + vkSsiMulSumIb polyA polyB ja ia jb ib (ja + jb) (ia + ib)) +
      vkSsiPoly2Coeff polyA ja ia * vkSsiPoly2Coeff polyB jb ib := by
    dsimp only [oidx] at hOldM; rw [hResVal, hOldM, ht3Exact]
  refine ⟨fun n hn => ?_, vkSsiMulGridOk_congr
    (vkSsiMulGridOk_step_set hwfIb hwfA (vkSsiArenaExtends_trans hextM hextA)
      hoGlIb hoInIb (by omega) (by omega) hNuLeSu hNvLe13 hoOkIb hResExact)
    (fun j i => by rw [vkSsiMulSumIb_succ]; split <;> omega)⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  by_cases hki : k = oidx
  · subst hki; rw [List.getElem_set_self]; exact hResIn
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact vkSsiNumInArena_extends hwfM hwfA hextA
      (hoInM _ (List.getElem_mem (by simp at hk; omega)))

private theorem vkSsi_poly2_mul_finish_eval {stJa : VkAlgArenaState}
    {polyA polyB : VkAlgPoly2} {oGridJa : List VkAlgNumModel} {aLu aLv bLu bLv outSu : Nat}
    (haV : polyA.length ≤ aLv) (haU : ∀ r ∈ polyA, r.length ≤ aLu)
    (hbV : polyB.length ≤ bLv) (hbU : ∀ r ∈ polyB, r.length ≤ bLu)
    (hNuLeSu : aLu + bLu - 1 ≤ outSu) (hNvLe13 : aLv + bLv - 1 ≤ vkAlgMaxBivLen)
    (hoOkJa : vkSsiMulGridOk stJa.limbs outSu (aLu + bLu - 1) (aLv + bLv - 1) oGridJa
      (vkSsiMulSumJa polyA polyB aLu bLu bLv aLv)) (u v : CReal) :
    vkAlgEvalPoly2Real
        (vkSsiGridToPoly2 stJa.limbs (aLu + bLu - 1) (aLv + bLv - 1) outSu oGridJa) u v =
      vkAlgEvalPoly2Real polyA u v * vkAlgEvalPoly2Real polyB u v :=
  vkSsi_evalPoly2Real_mul haV haU hbV hbU
    (by rw [vkSsiGridToPoly2_length]; exact Nat.le_refl _)
    (fun r hr => Nat.le_of_eq (vkSsiGridToPoly2_row_length _ _ _ _ _ r hr))
    (fun ia ib h1 h2 => by omega) (fun ja jb h1 h2 => by omega)
    (fun j i hj hi => by
      rw [vkSsiGridToPoly2_coeff]; simp only [hj, hi, and_self, ↓reduceIte]
      exact hoOkJa.1 j (by omega) i (by omega)) u v

/-- 8. [Tier 1] `brep_vkssi_poly2_mul` exact trimmed bivariate polynomial product WP. -/
public theorem brep_vkssi_poly2_mul_wp (Γ : Env)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec) :
    ∀ xs m Q X, brepVkSsiPoly2MulSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_mul.body xs m Q X := by
  dsimp [brep_vkssi_poly2_mul]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, outSu, aLu, aLv, bLu, bLv, polyA, polyB, st, R, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨hRoA, hRoB⟩ := hRoR mR hRm
  obtain ⟨aCPtr, aSu, aGrid, haLuLe, haSuLe, haLvLe, haGl, _, haPoly,
    haLdC, haLdLu, haLdLv, haLdSu, haCells⟩ := hRoA
  obtain ⟨bCPtr, bSu, bGrid, hbLuLe, hbSuLe, hbLvLe, hbGl, _, hbPoly,
    hbLdC, hbLdLu, hbLdLv, hbLdSu, hbCells⟩ := hRoB
  obtain ⟨_, _, _, _, ⟨oldLu, oldLv, houtSuLe, hSlotA⟩, _⟩ :=
    sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
  have hOutSuEq : (BitVec.ofNat 64 outSu).toNat = outSu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hLdOutSu0 : loadVal m i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 outSu) := by
    obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
    exact loadVal_array64 (i := 3) (by simp)
      (fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m) :
        (array64 outPtr _ ⋆ _) m)
  unfold Func.wp brep_vkssi_poly2_mul_body
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu0
  apply wp_call_of_spec; apply hZero
  dsimp only [vals, Arg.val, brepVkSsiPoly2ZeroSpec]
  refine ⟨outCPtr, st, _, by rw [hOutSuEq]; exact houtSuLe, hwf0,
    by rw [hOutSuEq]; exact fperm% hmEq, fun m0 hmZ hEvalZ => ?_⟩
  rw [hOutSuEq] at hmZ
  have hmZ' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufAt outPtr outCPtr outSu st 0 0 [] ⋆ Eq mR) m0 := fperm% hmZ
  have hEq0 : (Eq mR ⋆ _) m0 := fperm% hmZ'
  have hALuEq : (BitVec.ofNat 64 aLu).toNat = aLu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hALvEq : (BitVec.ofNat 64 aLv).toNat = aLv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hBLuEq : (BitVec.ofNat 64 bLu).toNat = bLu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hBLvEq : (BitVec.ofNat 64 bLv).toNat = bLv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have haV : polyA.length ≤ aLv := by rw [haPoly, vkSsiGridToPoly2_length]; exact Nat.le_refl _
  have haU : ∀ r ∈ polyA, r.length ≤ aLu := fun r hr => by
    rw [haPoly] at hr; exact Nat.le_of_eq (vkSsiGridToPoly2_row_length _ _ _ _ _ r hr)
  have hbV : polyB.length ≤ bLv := by rw [hbPoly, vkSsiGridToPoly2_length]; exact Nat.le_refl _
  have hbU : ∀ r ∈ polyB, r.length ≤ bLu := fun r hr => by
    rw [hbPoly] at hr; exact Nat.le_of_eq (vkSsiGridToPoly2_row_length _ _ _ _ _ r hr)
  have hRet1_0 : (aLu = 0 ∨ aLv = 0 ∨ bLu = 0 ∨ bLv = 0) → Q (1#64, ()) m0 := fun hor =>
    hQ 1#64 st m0 (Or.inl rfl) hwf0 (vkSsiArenaExtends_refl st)
      (fun _ => ⟨0, 0, [], ⟨rfl, (fun _ h => by cases h), Iff.rfl, (fun h => by cases h),
        (fun h => by cases h)⟩, vkSsi_poly2_mul_zero_eval haV haU hbV hbU hor,
        vkSsi_sep_eq_to_pred hRm hmZ'⟩) (fun hc => by cases hc)
  have hRet5_0 : Q (5#64, ()) m0 :=
    hQ 5#64 st m0 (Or.inr rfl) hwf0 (vkSsiArenaExtends_refl st) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm
        (fperm% (vkSsiPoly2BufAt_to_slot (fperm% hmZ' : (VkSsiPoly2BufAt _ _ _ _ _ _ _ ⋆ _) m0))))
  have hDim0 : ∀ {n : Nat}, (BitVec.ofNat 64 n).toNat = n →
      CmpOp.evalBits CmpOp.eq (BitVec.ofNat 64 n) (0 : BitVec 64) = true → n = 0 := by
    intro n hn h; simp only [CmpOp.evalBits] at h
    have h' := congrArg BitVec.toNat (of_decide_eq_true h); rwa [hn] at h'
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro h; simp [CmpOp.evalBits] at h
  intro _
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLu)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro h; exact hRet1_0 (Or.inl (hDim0 hALuEq h))
  intro hALuNe
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro h; exact hRet1_0 (Or.inr (Or.inl (hDim0 hALvEq h)))
  intro hALvNe
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLu)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro h; exact hRet1_0 (Or.inr (Or.inr (Or.inl (hDim0 hBLuEq h))))
  intro hBLuNe
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro h; exact hRet1_0 (Or.inr (Or.inr (Or.inr (hDim0 hBLvEq h))))
  intro hBLvNe
  have haLuPos := vkSsi_poly2_mul_dim_pos hALuNe; have haLvPos := vkSsi_poly2_mul_dim_pos hALvNe
  have hbLuPos := vkSsi_poly2_mul_dim_pos hBLuNe; have hbLvPos := vkSsi_poly2_mul_dim_pos hBLvNe
  obtain ⟨hNuEq, hNuBv⟩ := vkSsi_poly2_mul_dim_sub1 (by omega) (by omega) haLuPos hbLuPos
  obtain ⟨hNvEq, hNvBv⟩ := vkSsi_poly2_mul_dim_sub1 haLvLe hbLvLe haLvPos hbLvPos
  have hLdOutSu : loadVal m0 i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 outSu) := by
    obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, _, _, _, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hmZ' : (VkSsiPoly2BufAt outPtr outCPtr outSu st 0 0 [] ⋆ _) m0)
    exact (vkSsi_poly2_hdr_loads
      (fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m0) :
        (array64 outPtr _ ⋆ _) m0)).2.2.2
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLu)
  apply vkSsi_wp_add64; apply vkSsi_wp_sub64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLv)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLv)
  apply vkSsi_wp_add64; apply vkSsi_wp_sub64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet5_0
  intro hNuSu; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet5_0
  intro hNu13; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet5_0
  intro hNv13
  have hNuLeSu : aLu + bLu - 1 ≤ outSu := by
    have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hNuSu); rwa [hNuEq, hOutSuEq] at h
  have hNvLe13 : aLv + bLv - 1 ≤ vkAlgMaxBivLen := by
    have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hNv13); rw [hNvEq] at h; exact h
  have hLdTmp := vkSsiArenaAt_load_tmp (fperm% hmZ' : (VkSsiArenaAt _ _ _ _ ⋆ _) m0)
  obtain ⟨mO, mF, huO, hdjO, ⟨oGrid0, _, _, _, hoGl0, hoIn0, hoZero0, _, hoArr0⟩, hFO⟩ :=
    sep_iff.mp (fperm% hmZ' : (VkSsiPoly2BufAt outPtr outCPtr outSu st 0 0 [] ⋆ _) m0)
  have hmOOpen : (array64 outPtr
      [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 outSu] ⋆
      array64 outCPtr (oGrid0.flatMap vkSsiNumWords) ⋆
      VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ Eq mR) m0 :=
    fperm% (sep_iff.mpr ⟨mO, mF, huO, hdjO, hoArr0, hFO⟩ : ((_ ⋆ _) ⋆ _) m0)
  have hGridOk0 : vkSsiMulGridOk st.limbs outSu (aLu + bLu - 1) (aLv + bLv - 1) oGrid0
      (vkSsiMulSumJa polyA polyB aLu bLu bLv 0) :=
    ⟨fun j hj i hi => vkSsiNumVal_zero_of_len_zero _ _ (hoZero0 j hj i hi (Or.inl (Nat.zero_le j))),
     fun j hj i hi _ => hoZero0 j hj i hi (Or.inl (Nat.zero_le j))⟩
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdSu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdSu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
  let t3Carve := fun (target : Nat → Nat → Int) (stX : VkAlgArenaState)
      (oGridX : List VkAlgNumModel) (mlX : Mem 64) =>
    stX.Wf ∧ st.Extends stX ∧ oGridX.length = vkAlgMaxBivLen * outSu ∧
    (∀ n ∈ oGridX, VkSsiNumInArena stX n) ∧
    vkSsiMulGridOk stX.limbs outSu (aLu + bLu - 1) (aLv + bLv - 1) oGridX target ∧
    (array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 outSu] ⋆
     array64 outCPtr (oGridX.flatMap vkSsiNumWords) ⋆
     VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ Eq mR) mlX
  have hClose5 : ∀ (stX : VkAlgArenaState) (oGridX : List VkAlgNumModel) (mlX : Mem 64),
      stX.Wf → st.Extends stX → oGridX.length = vkAlgMaxBivLen * outSu →
      (array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 outSu] ⋆
       array64 outCPtr (oGridX.flatMap vkSsiNumWords) ⋆
       VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ Eq mR) mlX → Q (5#64, ()) mlX :=
    fun stX oGridX mlX hwfX hextX hglX hmX =>
      hQ 5#64 stX mlX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsi_poly2_grid_to_slot houtSuLe hglX
          (fperm% hmX : ((array64 outPtr _ ⋆ array64 outCPtr _) ⋆
            (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ Eq mR)) mlX))))
  floop_inv
    (inv := fun (_rcJa, jaBv, ()) mlJa =>
      ∃ stJa oGridJa, jaBv.toNat ≤ aLv ∧
        t3Carve (vkSsiMulSumJa polyA polyB aLu bLu bLv jaBv.toNat) stJa oGridJa mlJa)
    (μ := fun (_, jaBv, ()) => aLv - jaBv.toNat)
  · fjump
    exact ⟨st, oGrid0, Nat.zero_le _, hwf0, vkSsiArenaExtends_refl st, hoGl0, hoIn0,
      hGridOk0, hmOOpen⟩
  rename_i mlJa ihJa stJa oGridJa hjaLe hwfJa hextJa hoGlJa hoInJa hoOkJa hmJa
  have hEqJa : (Eq mR ⋆ _) mlJa := fperm% hmJa
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqJa haLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hJaLt
    have hjaLt : jaBv.toNat < aLv := by
      have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hJaLt); rwa [hALvEq] at h
    have hja1 := vkSsi_bv64_add1_toNat (x := jaBv) (by unfold vkAlgMaxBivLen at *; omega)
    let tgtJa := vkSsiMulSumJa polyA polyB aLu bLu bLv jaBv.toNat
    floop_inv
      (inv := fun (_rcIa, iaBv, ()) mlIa => ∃ stIa oGridIa, iaBv.toNat ≤ aLu ∧ t3Carve
        (fun j i => tgtJa j i + vkSsiMulSumIa polyA polyB bLu bLv jaBv.toNat iaBv.toNat j i)
        stIa oGridIa mlIa) (μ := fun (_, iaBv, ()) => aLu - iaBv.toNat)
    · fjump; exact ⟨stJa, oGridJa, Nat.zero_le _, hwfJa, hextJa, hoGlJa, hoInJa,
        vkSsiMulGridOk_congr hoOkJa (fun j i => by simp [tgtJa, vkSsiMulSumIa]), hmJa⟩
    rename_i mlIa ihIa stIa oGridIa hiaLe hwfIa hextIa hoGlIa hoInIa hoOkIa hmIa
    have hEqIa : (Eq mR ⋆ _) mlIa := fperm% hmIa
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqIa haLdLu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hIaLt
      have hiaLt : iaBv.toNat < aLu := by
        have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hIaLt); rwa [hALuEq] at h
      have hia1 := vkSsi_bv64_add1_toNat (x := iaBv) (by unfold vkAlgMaxBivLen at *; omega)
      obtain ⟨haIdxEq, haIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jaBv) (iBv := iaBv) haSuLe
        (by omega) (by omega)
      have haCell := haCells (jaBv.toNat * aSu + iaBv.toNat) (by omega)
      have haAddr : aCPtr + (jaBv * BitVec.ofNat 64 aSu + iaBv) * (32 : BitVec 64) =
          aCPtr + BitVec.ofNat 64 (32 * (jaBv.toNat * aSu + iaBv.toNat)) := by
        rw [vkSsi_addr_cell32, haIdxEq]
      have haRoIa := vkSsiNumRoAt_lift (fperm% hEqIa) haCell.2
      have hldALen : loadVal mlIa i64
          (aCPtr + (jaBv * BitVec.ofNat 64 aSu + iaBv) * (32 : BitVec 64) + (8 : BitVec 64)) =
          some (BitVec.ofNat 64 (aGrid[jaBv.toNat * aSu + iaBv.toNat]'(by omega)).len) := by
        rw [haAddr]; exact haRoIa.2.2.2.2.2.1
      have haCoeffEq : vkSsiPoly2Coeff polyA jaBv.toNat iaBv.toNat =
          vkAlgNumVal st.limbs (aGrid[jaBv.toNat * aSu + iaBv.toNat]'(by omega)) := by
        rw [haPoly, vkSsiGridToPoly2_coeff]; simp only [hjaLt, hiaLt, and_self, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      let tgtIa := fun j i =>
        tgtJa j i + vkSsiMulSumIa polyA polyB bLu bLv jaBv.toNat iaBv.toNat j i
      let tgtIaNext := fun j i =>
        tgtJa j i + vkSsiMulSumIa polyA polyB bLu bLv jaBv.toNat (iaBv.toNat + 1) j i
      apply wp_join_group (ts := [i64]) (P := fun (_rcN, ()) mlN =>
        ∃ stN oGridN, t3Carve tgtIaNext stN oGridN mlN)
      · rintro _Jn ⟨rcN, ⟨⟩⟩ mlN ⟨stN, oGridN, hInvN⟩
        apply vkSsi_wp_blk; apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ihIa (rcN, iaBv + 1#64, ()) mlN (by dsimp only; omega)
          ⟨stN, oGridN, by dsimp only; omega, by dsimp only; rw [hia1]; exact hInvN⟩
      · intro Jn hJn
        apply vkSsi_wp_load64 (loadVal_frame hEqIa haLdC)
        apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
        apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldALen
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _
          floop_inv
            (inv := fun (_rcJb, jbBv, ()) mlJb =>
              ∃ stJb oGridJb, jbBv.toNat ≤ bLv ∧
                t3Carve (fun j i =>
                  tgtIa j i + vkSsiMulSumJb polyA polyB bLu jaBv.toNat iaBv.toNat jbBv.toNat j i)
                  stJb oGridJb mlJb)
            (μ := fun (_, jbBv, ()) => bLv - jbBv.toNat)
          · fjump
            exact ⟨stIa, oGridIa, Nat.zero_le _, hwfIa, hextIa, hoGlIa, hoInIa,
              vkSsiMulGridOk_congr hoOkIa (fun j i => by simp [tgtIa, vkSsiMulSumJb]), hmIa⟩
          rename_i mlJb ihJb stJb oGridJb hjbLe hwfJb hextJb hoGlJb hoInJb hoOkJb hmJb
          have hEqJb : (Eq mR ⋆ _) mlJb := fperm% hmJb
          apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqJb hbLdLv)
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hJbLt
            have hjbLt : jbBv.toNat < bLv := by
              have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hJbLt); rwa [hBLvEq] at h
            have hjb1 := vkSsi_bv64_add1_toNat (x := jbBv) (by unfold vkAlgMaxBivLen at *; omega)
            let tgtJb := fun j i =>
              tgtIa j i + vkSsiMulSumJb polyA polyB bLu jaBv.toNat iaBv.toNat jbBv.toNat j i
            floop_inv
              (inv := fun (_rcIb, ibBv, ()) mlIb =>
                ∃ stIb oGridIb, ibBv.toNat ≤ bLu ∧
                  t3Carve (fun j i =>
                    tgtJb j i + vkSsiMulSumIb polyA polyB jaBv.toNat iaBv.toNat jbBv.toNat
                      ibBv.toNat j i)
                    stIb oGridIb mlIb)
              (μ := fun (_, ibBv, ()) => bLu - ibBv.toNat)
            · fjump
              exact ⟨stJb, oGridJb, Nat.zero_le _, hwfJb, hextJb, hoGlJb, hoInJb,
                vkSsiMulGridOk_congr hoOkJb (fun j i => by simp [tgtJb, vkSsiMulSumIb]), hmJb⟩
            rename_i mlIb ihIb stIb oGridIb hibLe hwfIb hextIb hoGlIb hoInIb hoOkIb hmIb
            have hEqIb : (Eq mR ⋆ _) mlIb := fperm% hmIb
            apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqIb hbLdLu)
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hIbLt
              have hibLt : ibBv.toNat < bLu := by
                have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hIbLt); rwa [hBLuEq] at h
              have hib1 := vkSsi_bv64_add1_toNat (x := ibBv) (by unfold vkAlgMaxBivLen at *; omega)
              obtain ⟨hbIdxEq, hbIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jbBv) (iBv := ibBv) hbSuLe
                (by omega) (by omega)
              have hbCell := hbCells (jbBv.toNat * bSu + ibBv.toNat) (by omega)
              have hbAddr : bCPtr + (jbBv * BitVec.ofNat 64 bSu + ibBv) * (32 : BitVec 64) =
                  bCPtr + BitVec.ofNat 64 (32 * (jbBv.toNat * bSu + ibBv.toNat)) := by
                rw [vkSsi_addr_cell32, hbIdxEq]
              have hbRoIb := vkSsiNumRoAt_lift (fperm% hEqIb) hbCell.2
              have hldBLen : loadVal mlIb i64
                  (bCPtr + (jbBv * BitVec.ofNat 64 bSu + ibBv) * (32 : BitVec 64) +
                    (8 : BitVec 64)) =
                  some (BitVec.ofNat 64 (bGrid[jbBv.toNat * bSu + ibBv.toNat]'(by omega)).len) := by
                rw [hbAddr]; exact hbRoIb.2.2.2.2.2.1
              have hbCoeffEq : vkSsiPoly2Coeff polyB jbBv.toNat ibBv.toNat =
                  vkAlgNumVal st.limbs (bGrid[jbBv.toNat * bSu + ibBv.toNat]'(by omega)) := by
                rw [hbPoly, vkSsiGridToPoly2_coeff]; simp only [hjbLt, hibLt, and_self, ↓reduceIte]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                  Option.getD_some]
              let tgtIbNext := fun j i =>
                tgtJb j i + vkSsiMulSumIb polyA polyB jaBv.toNat iaBv.toNat jbBv.toNat
                  (ibBv.toNat + 1) j i
              apply wp_join_group (ts := [i64]) (P := fun (_rcN2, ()) mlN2 =>
                ∃ stN2 oGridN2, t3Carve tgtIbNext stN2 oGridN2 mlN2)
              · rintro _Jn2 ⟨rcN2, ⟨⟩⟩ mlN2 ⟨stN2, oGridN2, hInvN2⟩
                apply vkSsi_wp_blk; apply vkSsi_wp_add64; apply vkSsi_wp_jump
                exact ihIb (rcN2, ibBv + 1#64, ()) mlN2 (by dsimp only; omega)
                  ⟨stN2, oGridN2, by dsimp only; omega, by dsimp only; rw [hib1]; exact hInvN2⟩
              · intro Jn2 hJn2
                apply vkSsi_wp_load64 (loadVal_frame hEqIb hbLdC)
                apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
                apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldBLen
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _
                  apply vkSsi_wp_load64 (loadVal_frame hEqIb haLdC)
                  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
                  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqIb hbLdC)
                  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
                  apply vkSsi_wp_add64; apply vkSsi_wp_sext32; apply vkSsi_wp_mul64
                  apply vkSsi_wp_add64
                  have hCarveT3 := vkSsiWordSlots_carve (off := 12) (k := 4) (by decide)
                    (fperm% [VkSsiArenaAt] hmIb : (VkSsiWordSlots tmpPtr 64 ⋆ _) mlIb)
                  apply wp_call_of_spec; apply hMul
                  dsimp only [vals, Arg.val, brepVkSsiBiMulSpec]
                  rw [haAddr, hbAddr, vkSsi_sext3_mul32]
                  refine ⟨limbsPtr, tmpPtr, stIb,
                    aGrid[jaBv.toNat * aSu + iaBv.toNat]'(by omega),
                    bGrid[jbBv.toNat * bSu + ibBv.toNat]'(by omega), _,
                    vkSsiNumInArena_extends hwf0 hwfIb hextIb haCell.1,
                    vkSsiNumInArena_extends hwf0 hwfIb hextIb hbCell.1,
                    vkSsiNumRoAt_lift (fperm% hmIb) haCell.2,
                    vkSsiNumRoAt_lift (fperm% hmIb) hbCell.2,
                    fperm% [VkSsiNumSlot] hCarveT3, fun rcM stM mM hrcM hwfM hextM hOkM hCapM => ?_⟩
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro hrcMNe
                    rcases hrcM with rfl | rfl
                    · simp [CmpOp.evalBits] at hrcMNe
                    · obtain ⟨rfl, rfl⟩ := hCapM rfl
                      exact hClose5 stM oGridIb mM hwfM hextIb hoGlIb hmIb
                  · intro hrcMEq
                    simp only [CmpOp.evalBits, Arg.val] at hrcMEq
                    have hrc1M : rcM = 1#64 := Classical.byContradiction (of_decide_eq_false hrcMEq)
                    obtain ⟨t3, ht3In, ht3Val, hmM⟩ := hOkM hrc1M
                    have hoInM : ∀ n ∈ oGridIb, VkSsiNumInArena stM n :=
                      fun n hn => vkSsiNumInArena_extends hwfIb hwfM hextM (hoInIb n hn)
                    have hldOC :=
                      (vkSsi_poly2_hdr_loads (fperm% hmM : (array64 outPtr _ ⋆ _) mM)).1
                    have hJaJb : (jaBv + jbBv).toNat = jaBv.toNat + jbBv.toNat :=
                      vkSsi_bv64_add_toNat (by unfold vkAlgMaxBivLen at *; omega)
                    have hIaIb : (iaBv + ibBv).toNat = iaBv.toNat + ibBv.toNat :=
                      vkSsi_bv64_add_toNat (by unfold vkAlgMaxBivLen at *; omega)
                    obtain ⟨hoIdxEq, hoIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jaBv + jbBv)
                      (iBv := iaBv + ibBv) houtSuLe (by omega) (by omega)
                    rw [hJaJb, hIaIb] at hoIdxEq hoIdxLt
                    let oidx := (jaBv.toNat + jbBv.toNat) * outSu + (iaBv.toNat + ibBv.toNat)
                    have hCarveO := vkSsiNumGrid_carve (idx := oidx) hwfM (by omega) hoInM
                      (fperm% hmM : (array64 outCPtr _ ⋆ _) mM)
                    have hoAddr : outCPtr + ((jaBv + jbBv) * BitVec.ofNat 64 outSu +
                        (iaBv + ibBv)) * (32 : BitVec 64) =
                        outCPtr + BitVec.ofNat 64 (32 * oidx) := by
                      rw [vkSsi_addr_cell32, hoIdxEq]
                    apply vkSsi_wp_add64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hldOC
                    apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply vkSsi_wp_load64 hldOC; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply wp_call_of_spec; apply hAddSub
                    dsimp only [vals, Arg.val, brepVkSsiBiAddSubSpec]
                    rw [hoAddr, vkSsi_sext3_mul32]
                    refine ⟨limbsPtr, tmpPtr, stM,
                      vkSsiNumNormPad (oGridIb[oidx]'(by omega)), t3, _,
                      vkSsiNumNormPad_inArena (hoInM _ (List.getElem_mem (by omega))), ht3In,
                      vkSsiNumAt_to_ro hCarveO,
                      vkSsiNumAt_to_ro
                        (fperm% hCarveO : (VkSsiNumAt (tmpPtr + (96 : BitVec 64)) t3 ⋆ _) mM),
                      fperm% (vkSsiNumAt_to_slot_sep hCarveO),
                      fun rcA stA mA' hrcA hwfA hextA hOkA hCapA => ?_⟩
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro hrcANe
                      rcases hrcA with rfl | rfl
                      · simp [CmpOp.evalBits] at hrcANe
                      · obtain ⟨rfl, rfl⟩ := hCapA rfl
                        have hT3Sl := vkSsiNumAt_to_slot_sep
                          (fperm% hmM : (VkSsiNumAt (tmpPtr + (96 : BitVec 64)) t3 ⋆ _) mA')
                        have hUncT3 := vkSsiWordSlots_uncarve (off := 12) (k := 4) (by decide)
                          (fperm% [VkSsiNumSlot] hT3Sl)
                        exact hClose5 stA oGridIb mA' hwfA
                          (vkSsiArenaExtends_trans hextIb hextM) hoGlIb
                          (fperm% [VkSsiArenaAt] hUncT3)
                    · intro hrcAEq
                      simp only [CmpOp.evalBits, Arg.val] at hrcAEq
                      have hrc1A : rcA = 1#64 :=
                        Classical.byContradiction (of_decide_eq_false hrcAEq)
                      obtain ⟨resA, hResIn, hResVal, hmA⟩ := hOkA hrc1A
                      have hUncO := vkSsiNumGrid_uncarve (idx := oidx) (by omega) (fperm% hmA)
                      have hT3Sl := vkSsiNumAt_to_slot_sep
                        (fperm% hUncO : (VkSsiNumAt (tmpPtr + (96 : BitVec 64)) t3 ⋆ _) mA')
                      have hUncT3 := vkSsiWordSlots_uncarve (off := 12) (k := 4) (by decide)
                        (fperm% [VkSsiNumSlot] hT3Sl)
                      obtain ⟨hInNext, hoOkNext⟩ := vkSsi_poly2_mul_ib_step_ok
                        hwf0 hwfIb hwfM hwfA hextIb hextM hextA hoGlIb hoInIb hoInM
                        hjaLt hiaLt hjbLt hibLt hNuLeSu hNvLe13 (by omega) (by omega) (by omega)
                        haCell.1 hbCell.1 haCoeffEq hbCoeffEq ht3Val hResIn
                        (by simpa using hResVal) hoOkIb
                      apply vkSsi_wp_jump
                      exact hJn2 (rcA, ()) mA' ⟨stA, oGridIb.set oidx resA, hwfA,
                        vkSsiArenaExtends_trans hextIb (vkSsiArenaExtends_trans hextM hextA),
                        by simp [hoGlIb], hInNext, hoOkNext, fperm% [VkSsiArenaAt] hUncT3⟩
                · intro hBLenZ
                  have hb0 : vkSsiPoly2Coeff polyB jbBv.toNat ibBv.toNat = 0 := by
                    have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hBLenZ)
                    rw [vkSsi_bv64_ofNat_toNat hbRoIb.2.1,
                      show (0#64 : BitVec 64).toNat = 0 from rfl] at h
                    rw [hbCoeffEq]; exact vkSsiNumVal_zero_of_len_zero _ _ (by omega)
                  apply vkSsi_wp_jump
                  exact hJn2 (_, ()) mlIb ⟨stIb, oGridIb, hwfIb, hextIb, hoGlIb, hoInIb,
                    vkSsiMulGridOk_congr hoOkIb (fun j i => by
                      dsimp only [tgtIbNext]; rw [vkSsiMulSumIb_succ, hb0, Int.mul_zero,
                        Int.add_zero]; split <;> rfl), hmIb⟩
            · intro hIbGe
              have hibEq : ibBv.toNat = bLu := by
                have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hIbGe)
                rw [hBLuEq] at h; omega
              rw [hibEq] at hoOkIb; apply vkSsi_wp_add64; apply vkSsi_wp_jump
              exact ihJb (_, jbBv + 1#64, ()) mlIb (by dsimp only; omega)
                ⟨stIb, oGridIb, by dsimp only; omega, hwfIb, hextIb, hoGlIb, hoInIb,
                 by dsimp only; rw [hjb1]; exact vkSsiMulGridOk_congr hoOkIb (fun j i => by
                   dsimp only [tgtJb]; rw [vkSsiMulSumJb_succ]; omega), hmIb⟩
          · intro hJbGe
            have hjbEq : jbBv.toNat = bLv := by
              have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hJbGe)
              rw [hBLvEq] at h; omega
            rw [hjbEq] at hoOkJb; apply vkSsi_wp_jump
            exact hJn (_, ()) mlJb ⟨stJb, oGridJb, hwfJb, hextJb, hoGlJb, hoInJb,
              vkSsiMulGridOk_congr hoOkJb (fun j i => by
                dsimp only [tgtIa, tgtIaNext]; rw [vkSsiMulSumIa_succ]; omega), hmJb⟩
        · intro hALenZ
          have ha0 : vkSsiPoly2Coeff polyA jaBv.toNat iaBv.toNat = 0 := by
            have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hALenZ)
            rw [vkSsi_bv64_ofNat_toNat haRoIa.2.1, show (0#64 : BitVec 64).toNat = 0 from rfl] at h
            rw [haCoeffEq]; exact vkSsiNumVal_zero_of_len_zero _ _ (by omega)
          apply vkSsi_wp_jump
          exact hJn (_, ()) mlIa ⟨stIa, oGridIa, hwfIa, hextIa, hoGlIa, hoInIa,
            vkSsiMulGridOk_congr hoOkIa (fun j i => by
              dsimp only [tgtIaNext]; rw [vkSsiMulSumIa_succ, vkSsiMulSumJb_zero_a ha0,
                Int.add_zero]), hmIa⟩
    · intro hIaGe
      have hiaEq : iaBv.toNat = aLu := by
        have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hIaGe); rw [hALuEq] at h; omega
      rw [hiaEq] at hoOkIa; apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihJa (_, jaBv + 1#64, ()) mlIa (by dsimp only; omega)
        ⟨stIa, oGridIa, by dsimp only; omega, hwfIa, hextIa, hoGlIa, hoInIa,
         by dsimp only; rw [hja1]; exact vkSsiMulGridOk_congr hoOkIa (fun j i => by
           dsimp only [tgtJa]; rw [vkSsiMulSumJa_succ]), hmIa⟩
  · intro hJaGe
    have hjaEq : jaBv.toNat = aLv := by
      have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hJaGe); rw [hALvEq] at h; omega
    rw [hjaEq] at hoOkJa; apply vkSsi_wp_add64
    apply vkSsi_wp_store_poly2_hdr (i := 1) (off := 8#64) (by simp) (by decide)
      (fperm% hmJa : (array64 outPtr _ ⋆ _) mlJa); intro m1 hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at hm1; apply vkSsi_wp_add64
    apply vkSsi_wp_store_poly2_hdr (i := 2) (off := 16#64) (by simp) (by decide) hm1
    intro m2 hm2; simp only [List.set_cons_succ, List.set_cons_zero] at hm2
    dsimp only [Arg.val] at hm2; rw [hNuBv, hNvBv] at hm2
    let polyRaw := vkSsiGridToPoly2 stJa.limbs (aLu + bLu - 1) (aLv + bLv - 1) outSu oGridJa
    have hmBuf : (VkSsiPoly2BufAt outPtr outCPtr outSu stJa (aLu + bLu - 1) (aLv + bLv - 1)
        polyRaw ⋆ (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJa ⋆ Eq mR)) m2 := by
      obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ :=
        sep_iff.mp (fperm% hm2 : ((array64 outPtr _ ⋆ array64 outCPtr _) ⋆
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJa ⋆ Eq mR)) m2)
      exact sep_iff.mpr ⟨m1', m2', hu1', hdj1',
        ⟨oGridJa, hNuLeSu, houtSuLe, hNvLe13, hoGlJa, hoInJa, hoOkJa.2, rfl, h1'⟩, h2'⟩
    apply wp_call_of_spec; apply hTrim; dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
    refine ⟨outCPtr, outSu, aLu + bLu - 1, aLv + bLv - 1, polyRaw, stJa, _, hwfJa, hmBuf,
      fun oLu oLv polyOut m3 hTrimOut _ hEvalOut hm3 => ?_⟩
    apply vkSsi_wp_ret1
    exact hQ 1#64 stJa m3 (Or.inl rfl) hwfJa hextJa
      (fun _ => ⟨oLu, oLv, polyOut, hTrimOut, fun u v => (hEvalOut u v).trans
        (vkSsi_poly2_mul_finish_eval haV haU hbV hbU hNuLeSu hNvLe13 hoOkJa u v),
        vkSsi_sep_eq_to_pred hRm (fperm% hm3)⟩) (fun hc => by cases hc)

#assert_std3 brep_vkssi_poly2_mul_wp

end LeanQbe.T.Examples.BRep.Proofs
