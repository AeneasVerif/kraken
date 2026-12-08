/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Proofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.CommRing.Bv64MulProofs`: Profile A Multiplication & Exponentiation WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_bv64_mul_row_wp`
* `crp_bv64_mul_slices_wp`
* `crp_bv64_pow_step_wp`
* `crp_bv64_op_pow_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private abbrev MulPtrsEq (work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64) : Prop :=
  pP = bv64PtrPool work ∧
  pTM = bv64PtrTmon work unit ∧
  pTC = bv64PtrTcoef work unit ∧
  pTmpM = bv64PtrTmpMon work unit ∧
  pTmpC = bv64PtrTmpCoef work unit ∧
  pIx = bv64PtrIx work unit ∧
  pIx2 = bv64PtrIx2 work unit

private theorem mulWorkMem_to_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp : MulPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (h : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
     array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_to_sep h

private theorem mulWorkMem_of_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp : MulPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hh : hdr.length = 2048) (hpl : pool.length = 2 * unit.toNat)
    (htm : tmon.length = unit.toNat) (htc : tcoef.length = unit.toNat)
    (htmpM : tmpMon.length = unit.toNat) (htmpC : tmpCoef.length = unit.toNat)
    (hix : ix.length = unit.toNat) (hix2 : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_of_sep hh hpl htm htc htmpM htmpC hix hix2 hu64 hu58 hsep

/-! ## 1. `crp_bv64_mul_row_wp` -/

private theorem bv64_mul_row_zero_den (ctx : Context (BitVec 64))
    (pool tmon tcoef : List (BitVec 64)) (ma ca : BitVec 64)
    (bbase j : Nat) (hbm : bbase + j + 1 ≤ tmon.length) (hbc : bbase + j + 1 ≤ tcoef.length)
    (hz : ca * tcoef.getD (bbase + j) 0#64 = 0#64) :
    (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool (polySlice tmon tcoef bbase (j + 1)) =
    (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool (polySlice tmon tcoef bbase j) := by
  rw [polySlice_succ _ _ _ _ hbm hbc, polyDenA_append, Semiring.left_distrib]
  have hterm : (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool [(tmon[bbase + j]'(by omega), tcoef[bbase + j]'(by omega))] = 0#64 := by
    simp only [polyDenA, BitVec.add_zero]
    rw [bv64_getElem_getD0 tcoef (by omega) rfl]
    have hrearr : (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
        (tcoef.getD (bbase + j) 0#64 *
          monWordsDen ctx (monSlice pool (tmon[bbase + j]'(by omega)).toNat)) =
        (ca * tcoef.getD (bbase + j) 0#64) *
          (monWordsDen ctx (monSlice pool ma.toNat) *
            monWordsDen ctx (monSlice pool (tmon[bbase + j]'(by omega)).toNat)) := by
      rw [Semiring.mul_assoc, Semiring.mul_assoc]
      congr 1
      rw [← Semiring.mul_assoc (monWordsDen ctx (monSlice pool ma.toNat)),
        CommSemiring.mul_comm (monWordsDen ctx (monSlice pool ma.toNat)),
        Semiring.mul_assoc]
    rw [hrearr, hz, BitVec.zero_mul]
  rw [hterm, BitVec.add_zero]

private theorem bv64_mul_row_nz_den (ctx : Context (BitVec 64))
    {pool pool1 pool2 tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {mtop0 mtop mtop2 ttop cnt0 cnt bbase j unit : Nat} {ma ca c : BitVec 64}
    (_hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (hp2L : pool2.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hmLe1 : mtop0 ≤ mtop) (hmLe2 : mtop ≤ mtop2) (hm2U : mtop2 ≤ 2 * unit)
    (hp1Pref : pool1.take mtop0 = pool.take mtop0)
    (hp2Pref : pool2.take mtop = pool1.take mtop)
    (hfit : ttop + cnt + 1 ≤ unit) (hbb : bbase + j + 1 ≤ ttop)
    (hmaV : MonValid pool mtop0 ma.toNat)
    (hmbV : MonValid pool mtop0 (tmon.getD (bbase + j) 0#64).toNat)
    (hmV1 : ∀ k < ttop + cnt, MonValid pool1 mtop (tm1.getD k 0#64).toNat)
    (htm2 : tm2 = tm1.set (ttop + cnt) (BitVec.ofNat 64 mtop))
    (htc2 : tc2 = tc1.set (ttop + cnt) c)
    (hcEq : c = ca * tcoef.getD (bbase + j) 0#64)
    (hmonEq : monWordsDen ctx (monSlice pool2 mtop) =
      monWordsDen ctx (monSlice pool1 ma.toNat) *
        monWordsDen ctx (monSlice pool1 (tmon.getD (bbase + j) 0#64).toNat))
    (hden1 : polyDenA ctx pool1 (polySlice tm1 tc1 ttop cnt) =
      polyDenA ctx pool (polySlice tmon tcoef ttop cnt0) +
        (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenA ctx pool (polySlice tmon tcoef bbase j)) :
    polyDenA ctx pool2 (polySlice tm2 tc2 ttop (cnt + 1)) =
      polyDenA ctx pool (polySlice tmon tcoef ttop cnt0) +
        (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenA ctx pool (polySlice tmon tcoef bbase (j + 1)) := by
  have htm2L : tm2.length = unit := by rw [htm2]; simp [htm1L]
  have htc2L : tc2.length = unit := by rw [htc2]; simp [htc1L]
  rw [polySlice_succ _ _ _ _ (by omega) (by omega), polyDenA_append]
  have hpref : polySlice tm2 tc2 ttop cnt = polySlice tm1 tc1 ttop cnt :=
    polySlice_prefix (by rw [htm2, bv64_take_set_ge _ _ _ _ (by omega)])
      (by rw [htc2, bv64_take_set_ge _ _ _ _ (by omega)]) (Nat.le_refl _)
      (by omega) (by omega) (by omega) (by omega)
  rw [hpref]
  have htv : TermsMonValid pool1 mtop (polySlice tm1 tc1 ttop cnt) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tm1 tc1 ttop cnt).length = cnt :=
      polySlice_length _ _ _ _ (by omega) (by omega)
    rw [polySlice_getElem _ _ _ _ i (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm1 (by omega) rfl]
    exact hmV1 (ttop + i) (by omega)
  rw [(polyDenA_prefix ctx hp2Pref hmLe2 (by omega) htv).2, hden1]
  have htmAt : tm2[ttop + cnt]'(by omega) = BitVec.ofNat 64 mtop := by
    rw [bv64_getElem_getD0 tm2 (by omega) rfl, htm2, bv64_getD_set_self _ _ _ (by omega)]
  have htcAt : tc2[ttop + cnt]'(by omega) = c := by
    rw [bv64_getElem_getD0 tc2 (by omega) rfl, htc2, bv64_getD_set_self _ _ _ (by omega)]
  have hmtopSmall : mtop < 2 ^ 64 := by
    have : 2 * unit < 2 ^ 64 := by omega
    omega
  have hmaS := (monValid_prefix hp1Pref hmLe1 (by omega) hmaV).2
  have hmbS := (monValid_prefix hp1Pref hmLe1 (by omega) hmbV).2
  rw [polySlice_succ _ _ _ _ (by omega) (by omega), polyDenA_append, Semiring.left_distrib,
    ← BitVec.add_assoc]
  congr 1
  simp only [polyDenA, htmAt, htcAt, BitVec.add_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hmtopSmall, hmonEq, hmaS, hmbS, hcEq]
  rw [bv64_getElem_getD0 tmon (by omega) rfl, bv64_getElem_getD0 tcoef (by omega) rfl]
  rw [Semiring.mul_assoc, Semiring.mul_assoc]
  congr 1
  rw [← Semiring.mul_assoc (tcoef.getD (bbase + j) 0#64),
    CommSemiring.mul_comm (tcoef.getD (bbase + j) 0#64), Semiring.mul_assoc]

/-- `crp_bv64_mul_row` satisfies `bv64MulRowSpec`. -/
public theorem crp_bv64_mul_row_wp (Γ : Env) (hMonMul : Γ.Has "crp_mon_mul" monMulSpec) :
    ∀ xs m Q X, bv64MulRowSpec xs m Q X → Func.wp Γ crp_bv64_mul_row_body xs m Q X := by
  rintro ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm,
     hmtop1, hmtopLe, hp0, hfit0, hbbnd, hmaV, hmV0, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  unfold Func.wp crp_bv64_mul_row_body
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize hmtopV : hdr[0 / 8]'(by omega) = mtop0 at *
      generalize httopV : hdr[8 / 8]'(by omega) = ttop at *
      generalize hcntV : hdr[112 / 8]'(by omega) = cnt0 at *
      have hmtopEq : mtop0 = hdr.getD 0 0#64 :=
        hmtopV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
      have httopEq : ttop = hdr.getD 1 0#64 :=
        httopV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
      have hcntEq : cnt0 = hdr.getD 14 0#64 :=
        hcntV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
      have hremEq : (unit - ttop).toNat = unit.toNat - ttop.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [httopEq]; exact BitVec.le_def.mpr (by omega))]
      have hmcapEq : (2 * unit).toNat = 2 * unit.toNat := by
        rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
          unit * 8 + unit * 8 = pIx2 at hsep ⊢
      generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
          unit * 8 = pIx at hsep ⊢
      generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
          unit * 8 = pTmpC at hsep ⊢
      generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
          unit * 8 = pTmpM at hsep ⊢
      generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
      generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
      generalize hpP : work + 2048 * 8 = pP at hsep ⊢
      have hptrs : MulPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
        ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
      clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm hmtopV httopV hcntV
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (mtop, cnt, j, ()) ml =>
          ∃ (pool1 tm1 tc1 : List (BitVec 64)),
            pool1.length = 2 * unit.toNat ∧ tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
            (array64 work hdr ⋆ array64 pP pool1 ⋆ array64 pTM tm1 ⋆ array64 pTC tc1 ⋆
             array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
             array64 pIx2 ix2 ⋆ R) ml ∧
            j.toNat ≤ blen.toNat ∧
            mtop0.toNat ≤ mtop.toNat ∧ mtop.toNat ≤ 2 * unit.toNat ∧
            pool1.take mtop0.toNat = pool.take mtop0.toNat ∧
            cnt0.toNat ≤ cnt.toNat ∧ ttop.toNat + cnt.toNat ≤ unit.toNat ∧
            tm1.take (ttop.toNat + cnt0.toNat) = tmon.take (ttop.toNat + cnt0.toNat) ∧
            tc1.take (ttop.toNat + cnt0.toNat) = tcoef.take (ttop.toNat + cnt0.toNat) ∧
            (∀ k < ttop.toNat + cnt.toNat, MonValid pool1 mtop.toNat (tm1.getD k 0#64).toNat) ∧
            (∀ ctx : Context (BitVec 64),
              polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
                polyDenA ctx pool (polySlice tmon tcoef ttop.toNat cnt0.toNat) +
                  (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
                    polyDenA ctx pool (polySlice tmon tcoef bbase.toNat j.toNat)))
        (fun (_, _, j, ()) _ => blen.toNat - j.toNat)
        (fun J hJ => ?_) (fun J (mtop, cnt, j, ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            refine ⟨pool, tmon, tcoef, hpL, htmL, htcL, hsep, Nat.zero_le _,
              Nat.le_refl _, by rw [hmtopEq]; exact hmtopLe, rfl,
              Nat.le_refl _, by rw [httopEq, hcntEq]; exact hfit0, rfl, rfl,
              by rw [hmtopEq, httopEq, hcntEq]; exact hmV0, fun ctx => ?_⟩
            simp [polySlice_zero, polyDenA]
      · rcases hinv with ⟨pool1, tm1, tc1, hp1L, htm1L, htc1L, hml, hjle, hmLe, hmU,
          hp1Pref, hcntLe, hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
        clear hsep
        sym =>
          fstep
          fstep
          · -- loop body: j < blen
            ftactic =>
              have hjlt : j.toNat < blen.toNat := hc
              have hsrc : ((bbase + j) * 8#64).toNat / 8 = bbase.toNat + j.toNat :=
                bv64_add_mul8_div8 bbase j (by rw [← httopEq] at hbbnd; omega)
              have hbjLt : bbase.toNat + j.toNat < ttop.toNat + cnt0.toNat := by
                rw [← httopEq] at hbbnd; omega
              have hsrcC : tc1[((bbase + j) * 8#64).toNat / 8]'(by omega) =
                  tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
                have h1 : (tc1.take (ttop.toNat + cnt0.toNat))[bbase.toNat + j.toNat]'(by
                    simp [List.length_take]; omega) =
                    (tcoef.take (ttop.toNat + cnt0.toNat))[bbase.toNat + j.toNat]'(by
                      simp [List.length_take]; omega) := by congr 1
                simp only [List.getElem_take] at h1
                rw [← bv64_getElem_getD0 tcoef (by omega) rfl, ← h1]; congr 1
              have hsrcM : tm1[((bbase + j) * 8#64).toNat / 8]'(by omega) =
                  tmon.getD (bbase.toNat + j.toNat) 0#64 := by
                have h1 : (tm1.take (ttop.toNat + cnt0.toNat))[bbase.toNat + j.toNat]'(by
                    simp [List.length_take]; omega) =
                    (tmon.take (ttop.toNat + cnt0.toNat))[bbase.toNat + j.toNat]'(by
                      simp [List.length_take]; omega) := by congr 1
                simp only [List.getElem_take] at h1
                rw [← bv64_getElem_getD0 tmon (by omega) rfl, ← h1]; congr 1
            fsteps_nogrp
            · tactic =>
                have : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                omega
            · tactic =>
                have hz : ca * tcoef.getD (bbase.toNat + j.toNat) 0#64 = 0#64 := by
                  rw [← hsrcC]; exact hc
                have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                refine ⟨pool1, tm1, tc1, hp1L, htm1L, htc1L, hml, by omega, hmLe, hmU,
                  hp1Pref, hcntLe, hfit, htm1Pref, htc1Pref, hmV1, fun ctx => ?_⟩
                rw [hj1, bv64_mul_row_zero_den ctx pool tmon tcoef ma ca bbase.toNat j.toNat
                  (by rw [← httopEq] at hbbnd; omega) (by rw [← httopEq] at hbbnd; omega) hz]
                exact hden1 ctx
            · tactic =>
                exact hQ 0#64 hdr pool1 tm1 tc1 ml
                  (mulWorkMem_of_ptrs hptrs hhL hp1L htm1L htc1L htmpML htmpCL hixL hix2L
                    hu64 hu58 hml) (fun h => absurd rfl h)
            · ftactic =>
                have hcntLt : cnt.toNat < unit.toNat - ttop.toNat := by
                  change ¬(unit - ttop).toNat ≤ cnt.toNat at hc
                  rw [hremEq] at hc; omega
                have hmaV1 : MonValid pool1 mtop.toNat ma.toNat :=
                  (monValid_prefix hp1Pref hmLe (by omega) (by rw [hmtopEq]; exact hmaV)).1
                have hmbV0 : MonValid pool mtop0.toNat (tmon.getD (bbase.toNat +
                    j.toNat) 0#64).toNat := by
                  rw [hmtopEq]
                  exact hmV0 (bbase.toNat + j.toNat) (by omega)
                have hmbV1 : MonValid pool1 mtop.toNat
                    (tm1[((bbase + j) * 8#64).toNat / 8]'(by
                      rw [hsrc]; rw [← httopEq] at hbbnd; omega)).toNat := by
                  rw [hsrcM]
                  exact (monValid_prefix hp1Pref hmLe (by omega) hmbV0).1
                have hmcapLe : (2 * unit).toNat ≤ pool1.length := by
                  rw [hmcapEq, hp1L]; exact Nat.le_refl _
                have hmtopLeC : mtop.toNat ≤ (2 * unit).toNat := by rw [hmcapEq]; omega
                have hsepM : (array64 pP pool1 ⋆ (array64 work hdr ⋆ array64 pTM tm1 ⋆
                    array64 pTC tc1 ⋆ array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆
                    array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R)) ml := by framecalc
              fcall hMonMul using hsepM
              rename_i nm pool2 mem2 hp2L hp2Pref hnmPost
              fsteps_nogrp
              · tactic =>
                  exact hQ 0#64 hdr pool2 tm1 tc1 mem2
                    (mulWorkMem_of_ptrs hptrs hhL (hp2L.trans hp1L) htm1L htc1L htmpML htmpCL
                      hixL hix2L hu64 hu58 (by framecalc)) (fun h => absurd rfl h)
              · tactic =>
                  have : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                  omega
              · tactic =>
                  rename_i _ pk1 hpk1 _ _ m3 pk2 hpk2 _ _
                  obtain ⟨hnmGt, hnmLe, hnmV, hmonMulDen⟩ := hnmPost hc
                  have hp2L' : pool2.length = 2 * unit.toNat := hp2L.trans hp1L
                  have hdst : ((ttop + cnt) * 8#64).toNat / 8 = ttop.toNat + cnt.toNat :=
                    bv64_add_mul8_div8 ttop cnt (by omega)
                  have hpk1' : pk1 = tm1.set (ttop.toNat + cnt.toNat) mtop :=
                    hpk1.trans (by rw [hdst])
                  have hpk2' : pk2 = tc1.set (ttop.toNat + cnt.toNat)
                      (ca * tc1[((bbase + j) * 8#64).toNat / 8]'(by
                        rw [hsrc]; rw [← httopEq] at hbbnd; omega)) :=
                    hpk2.trans (by rw [hdst])
                  have hcnt1 : (cnt + 1).toNat = cnt.toNat + 1 := bv64_add1_toNat cnt (by omega)
                  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                  have hp2p0 : pool2.take mtop0.toNat = pool.take mtop0.toNat := by
                    have h := congrArg (List.take mtop0.toNat) hp2Pref
                    simp only [List.take_take, Nat.min_eq_left hmLe] at h
                    exact h.trans hp1Pref
                  have hnmU : nm.toNat ≤ 2 * unit.toNat := by rw [hmcapEq] at hnmLe; exact hnmLe
                  refine ⟨pool2, pk1, pk2, hp2L', by rw [hpk1']; simp [htm1L],
                    by rw [hpk2']; simp [htc1L], by framecalc, by omega, by omega,
                    hnmU, hp2p0, by omega, by omega,
                    by rw [hpk1', bv64_take_set_ge _ _ _ _ (by omega)]; exact htm1Pref,
                    by rw [hpk2', bv64_take_set_ge _ _ _ _ (by omega)]; exact htc1Pref,
                    ?_, fun ctx => ?_⟩
                  · intro k hk
                    rw [hpk1']
                    by_cases hlt : k < ttop.toNat + cnt.toNat
                    · rw [bv64_getD_set_ne _ _ _ _ (by omega)]
                      exact (monValid_prefix hp2Pref (by omega) (by omega) (hmV1 k hlt)).1
                    · have hke : k = ttop.toNat + cnt.toNat := by omega
                      subst hke
                      rw [bv64_getD_set_self _ _ _ (by omega)]
                      exact hnmV
                  · rw [hcnt1, hj1]
                    have hpk1'' : pk1 = tm1.set (ttop.toNat + cnt.toNat)
                        (BitVec.ofNat 64 mtop.toNat) := by
                      simpa [BitVec.ofNat_toNat] using hpk1'
                    have hmonEq : monWordsDen ctx (monSlice pool2 mtop.toNat) =
                        monWordsDen ctx (monSlice pool1 ma.toNat) *
                          monWordsDen ctx (monSlice pool1
                            (tmon.getD (bbase.toNat + j.toNat) 0#64).toNat) := by
                      have hm := hmonMulDen ctx
                      rw [hsrcM] at hm; exact hm
                    exact bv64_mul_row_nz_den ctx hpL hp1L hp2L' htmL htcL htm1L htc1L hu58
                      hmLe (by omega) hnmU hp1Pref hp2Pref
                      (by omega) (by rw [← httopEq] at hbbnd; omega)
                      (by rw [hmtopEq]; exact hmaV) hmbV0 hmV1 hpk1'' hpk2'
                      (by rw [hsrcC]) hmonEq (hden1 ctx)
          · -- loop exit: j == blen
            fsteps_nogrp
            tactic =>
              rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
              have hjeq : j.toNat = blen.toNat := by omega
              rw [hjeq] at hden1
              have hpk2' : pk2 = (hdr.set 0 mtop).set 14 cnt := by rw [hpk2, hpk1]
              have hwm2 : (Bv64WorkMem work unit.toNat pk2 pool1 tm1 tc1 tmpMon tmpCoef ix ix2 ⋆
                  R) m2 :=
                mulWorkMem_of_ptrs hptrs (by rw [hpk2']; simp [hhL]) hp1L htm1L htc1L
                  htmpML htmpCL hixL hix2L hu64 hu58 (by framecalc)
              refine hQ 1#64 pk2 pool1 tm1 tc1 m2 hwm2 fun _ => ?_
              have hg0 : pk2.getD 0 0#64 = mtop := by
                rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_self _ _ _ (by omega)]
              have hg14 : pk2.getD 14 0#64 = cnt := by
                rw [hpk2', bv64_getD_set_self _ _ _ (by simp [hhL])]
              refine ⟨fun u hu0 hu14 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
              · rw [hg0, ← hmtopEq]; exact hmLe
              · rw [hg0]; exact hmU
              · rw [← hmtopEq]; exact hp1Pref
              · rw [hg14, ← hcntEq]; exact hcntLe
              · rw [hg14, ← httopEq]; exact hfit
              · rw [← httopEq, ← hcntEq]; exact htm1Pref
              · rw [← httopEq, ← hcntEq]; exact htc1Pref
              · rw [hg0, hg14, ← httopEq]; exact hmV1
              · intro ctx; rw [hg14, ← httopEq, ← hcntEq]; exact hden1 ctx

/-! ## 2. `crp_bv64_mul_slices_wp` -/

private theorem bv64_mul_slices_post {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr2 tm2 tc2 hdr' : List (BitVec 64)}
    {abase alen bbase blen ttop cnt k : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (htm2L : tm2.length = unit) (htc2L : tc2.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 2 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (hfit : ttop.toNat + cnt.toNat ≤ unit) (hkLe : k.toNat ≤ cnt.toNat)
    (hh1Oth : ∀ u, u ≠ 0 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64)
    (hh2Oth : ∀ u, u ≠ 14 → u ≠ 15 → hdr2.getD u 0#64 = hdr1.getD u 0#64)
    (hh2L : hdr2.length = 2048)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htm2Pref : tm2.take ttop.toNat = tm1.take ttop.toNat)
    (htc2Pref : tc2.take ttop.toNat = tc1.take ttop.toNat)
    (hmV1 : ∀ u < ttop.toNat + cnt.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
      (tm1.getD u 0#64).toNat)
    (hmV2 : ∀ u < k.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
      (tm2.getD (ttop.toNat + u) 0#64).toNat)
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm2 tc2 ttop.toNat k.toNat) =
        polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat))
    (hhdr' : hdr' = ((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k)
    (hu58 : 2048 + 8 * unit < 2 ^ 58) :
    Bv64StateWf unit hdr' pool1 tm2 tc2 ∧
    Bv64IdealSound hdr' pool1 tm2 tc2 ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool1 tm2 tc2 ∧
    hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
    (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm2 tc2 (hdr'.getD 5 0#64).toNat
        (hdr'.getD 6 0#64).toNat) =
      polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
        polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat)) := by
  have _ := hhL
  have hg1 : hdr'.getD 1 0#64 = ttop + k := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega)]
  have hg5 : hdr'.getD 5 0#64 = ttop := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp [hh2L])]
  have hg6 : hdr'.getD 6 0#64 = k := by
    rw [hhdr', bv64_getD_set_self _ _ _ (by simp [hh2L])]
  have hgOth : ∀ u, u ≠ 0 → u ≠ 1 → u ≠ 5 → u ≠ 6 → u ≠ 14 → u ≠ 15 →
      hdr'.getD u 0#64 = hdr.getD u 0#64 := by
    intro u h0 h1 h5 h6 h14 h15
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), hh2Oth u h14 h15, hh1Oth u h0 h14]
  have hg0 : hdr'.getD 0 0#64 = hdr1.getD 0 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), hh2Oth 0 (by omega) (by omega)]
  have httk : (ttop + k).toNat = ttop.toNat + k.toNat := bv64_add_toNat ttop k (by omega)
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat := htm2Pref.trans htm1Pref
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat := htc2Pref.trans htc1Pref
  have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hp1Pref (by exact hwf.1) (by omega) (by omega)]; exact hwf.2.2.1
  have hwf' : Bv64StateWf unit hdr' pool1 tm2 tc2 := by
    refine ⟨?_, ?_, hp1_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg0]; have := hwf.1; omega
    · rw [hg0]; exact hmU
    · rw [hg1, httk]; omega
    · rw [hgOth 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hwf.2.2.2.2.1
    · rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hwf.2.2.2.2.2.1
    · rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hwf.2.2.2.2.2.2.1
    · intro u hu
      rw [hg0]; rw [hg1, httk] at hu
      by_cases hlt : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htm2Pref hlt (by omega) (by omega)]
        exact hmV1 u (by omega)
      · have hsub : u - ttop.toNat < k.toNat := by omega
        have heq : ttop.toNat + (u - ttop.toNat) = u := by omega
        rw [← heq]; exact hmV2 (u - ttop.toNat) hsub
    · intro s hs
      rw [hgOth 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hs
      rw [hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hg1, httk]
      have hss := hwf.2.2.2.2.2.2.2.2.1 s hs
      exact ⟨by rw [← httEq] at hss; omega, hss.2⟩
    · intro h hh
      rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hh
      rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hg1, httk]
      have hhh := hwf.2.2.2.2.2.2.2.2.2.1 h hh
      rw [← httEq] at hhh; omega
    · intro t ht
      rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at ht
      rw [hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hg1, httk]
      have htt := hwf.2.2.2.2.2.2.2.2.2.2 t ht
      rw [← httEq] at htt; omega
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool1 tm2 tc2 := by
    refine ⟨by rw [hg0]; exact hmLe, by rw [hg1, httk, ← httEq]; omega, hp1Pref,
      by rw [← httEq]; exact htm2p, by rw [← httEq]; exact htc2p,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)],
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩
  have hideal' : Bv64IdealSound hdr' pool1 tm2 tc2 := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' hh ctx]
      exact hhyps h (by
          rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hh)
    have hbase := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hs
      rw [hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hid
      rw [bv64Extends_stkDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' hs
        (hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ctx]
      exact hbase.1 s hs hid
    · rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' ht ctx]
      exact hbase.2 t ht
  refine ⟨hwf', hideal', hext,
    hgOth 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun s _ => ⟨hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
    fun u hu1 hu2 => hgOth u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    by rw [hg5, hg6, hg1, httk]; exact Nat.le_refl _, fun ctx => ?_⟩
  rw [hg5, hg6, hcombDen ctx, hden1 ctx]

private theorem bv64_mul_slices_zero_post {unit : Nat}
    {hdr pool tmon tcoef pk2 : List (BitVec 64)} {abase alen bbase blen : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (h0 : alen = 0#64 ∨ blen = 0#64)
    (hpk2' : pk2 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64) :
    Bv64StateWf unit pk2 pool tmon tcoef ∧
    Bv64IdealSound pk2 pool tmon tcoef ∧
    Bv64Extends hdr pool tmon tcoef pk2 pool tmon tcoef ∧
    pk2.getD 2 0#64 = hdr.getD 2 0#64 ∧
    pk2.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat,
      pk2.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk2.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk2.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ u, 10 ≤ u → u ≤ 13 → pk2.getD u 0#64 = hdr.getD u 0#64) ∧
    (pk2.getD 5 0#64).toNat + (pk2.getD 6 0#64).toNat ≤ (pk2.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64),
      polyDenA ctx pool (polySlice tmon tcoef (pk2.getD 5 0#64).toNat (pk2.getD 6 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat)) := by
  have hgOth : ∀ u, u ≠ 5 → u ≠ 6 → pk2.getD u 0#64 = hdr.getD u 0#64 := fun u h5 h6 => by
    rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf' : Bv64StateWf unit pk2 pool tmon tcoef := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega)]; exact hwf.1,
      by rw [hgOth 0 (by omega) (by omega)]; exact hwf.2.1, hwf.2.2.1,
      by rw [hgOth 1 (by omega) (by omega)]; exact hwf.2.2.2.1,
      by rw [hgOth 2 (by omega) (by omega)]; exact hwf.2.2.2.2.1,
      by rw [hgOth 3 (by omega) (by omega)]; exact hwf.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega) (by omega)]; exact hwf.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega)]; rw [hgOth 1 (by omega) (by omega)] at hk
        exact hwf.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by
        rw [hgOth 2 (by omega) (by omega)] at hs
        rw [hgOth (64 + s) (by omega) (by omega), hgOth (128 + s) (by omega) (by omega),
          hgOth (192 + s) (by omega) (by omega), hgOth 1 (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.1 s hs,
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega), hgOth (512 + h) (by omega) (by omega),
          hgOth 1 (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.1 h hh,
      fun t ht => by
        rw [hgOth 4 (by omega) (by omega)] at ht
        rw [hgOth (768 + t) (by omega) (by omega), hgOth (1280 + t) (by omega) (by omega),
          hgOth 1 (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hext : Bv64Extends hdr pool tmon tcoef pk2 pool tmon tcoef :=
    ⟨by rw [hgOth 0 (by omega) (by omega)]; exact Nat.le_refl _,
      by rw [hgOth 1 (by omega) (by omega)]; exact Nat.le_refl _, rfl, rfl, rfl,
      by rw [hgOth 3 (by omega) (by omega)],
      by rw [hgOth 4 (by omega) (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega), hgOth (512 + h) (by omega) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega) (by omega), hgOth (1280 + t) (by omega) (by omega)⟩⟩
  have hideal' : Bv64IdealSound pk2 pool tmon tcoef := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega) (by omega)]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega) (by omega)] at hs; rw [hgOth (192 + s) (by omega) (by omega)] at hid
      rw [bv64Extends_stkDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hs
        (hgOth (64 + s) (by omega) (by omega)) (hgOth (128 + s) (by omega) (by omega)) ctx]
      exact hb.1 s hs hid
    · rw [hgOth 4 (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htmL htcL htcL hext hwf' ht ctx]
      exact hb.2 t ht
  have hg5 : pk2.getD 5 0#64 = hdr.getD 1 0#64 := by
    rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg6 : pk2.getD 6 0#64 = 0#64 := by rw [hpk2', bv64_getD_set_self _ _ _ (by simp [hhL])]
  refine ⟨hwf', hideal', hext, hgOth 2 (by omega) (by omega), hgOth 4 (by omega) (by omega),
    fun s _ => ⟨hgOth (64 + s) (by omega) (by omega), hgOth (128 + s) (by omega) (by omega),
      hgOth (192 + s) (by omega) (by omega)⟩,
    fun u hu1 hu2 => hgOth u (by omega) (by omega),
    by rw [hg5, hg6, hgOth 1 (by omega) (by omega)]; simp, fun ctx => ?_⟩
  rw [hg5, hg6]
  rcases h0 with rfl | rfl <;> simp [polySlice_zero, polyDenA, BitVec.zero_mul, BitVec.mul_zero]

private theorem bv64_mul_slices_step_den {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr2 pool2 tm2 tc2 : List (BitVec 64)}
    {abase alen bbase blen ttop i : BitVec 64}
    (hp1L : pool1.length = 2 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (habnd : abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hilt : i.toNat < alen.toNat)
    (hh1_1 : hdr1.getD 1 0#64 = ttop)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 2 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat (hdr1.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat i.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hrowDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool2 (polySlice tm2 tc2 (hdr1.getD 1 0#64).toNat (hdr2.getD 14 0#64).toNat) =
        polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 1 0#64).toNat (hdr1.getD 14 0#64).toNat) +
          (tcoef.getD (abase.toNat + i.toNat) 0#64 *
            monWordsDen ctx (monSlice pool1 (tmon.getD (abase.toNat + i.toNat) 0#64).toNat)) *
            polyDenA ctx pool1 (polySlice tm1 tc1 bbase.toNat blen.toNat)) :
    ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool2 (polySlice tm2 tc2 ttop.toNat (hdr2.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat (i + 1).toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
  intro ctx
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by have := hwf.2.2.2.1; omega)
  have hrd := hrowDen ctx
  rw [hh1_1, hden1 ctx] at hrd
  have hmaS := (monValid_prefix hp1Pref hmLe (by omega)
    (hwf.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) (by omega))).2
  have hbbDen : polyDenA ctx pool1 (polySlice tm1 tc1 bbase.toNat blen.toNat) =
      polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
    rw [polySlice_prefix htm1Pref htc1Pref (by rw [httEq]; exact hbbnd)
      (by have := hwf.2.2.2.1; rw [httEq]; omega) (by have := hwf.2.2.2.1; rw [httEq]; omega)
      (by have := hwf.2.2.2.1; rw [httEq]; omega) (by have := hwf.2.2.2.1; rw [httEq]; omega)]
    have htv : TermsMonValid pool (hdr.getD 0 0#64).toNat
        (polySlice tmon tcoef bbase.toNat blen.toNat) := by
      intro t ht
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hlen := polySlice_length tmon tcoef bbase.toNat blen.toNat
        (by have := hwf.2.2.2.1; omega) (by have := hwf.2.2.2.1; omega)
      rw [polySlice_getElem _ _ _ _ u (by omega)
        (by have := hwf.2.2.2.1; omega) (by have := hwf.2.2.2.1; omega),
        bv64_getElem_getD0 tmon (by have := hwf.2.2.2.1; omega) rfl]
      exact hwf.2.2.2.2.2.2.2.1 (bbase.toNat + u) (by omega)
    exact (polyDenA_prefix ctx hp1Pref hmLe (by omega) htv).2
  rw [hrd, hmaS, hbbDen, hi1,
    polySlice_succ _ _ _ _ (by have := hwf.2.2.2.1; omega) (by have := hwf.2.2.2.1; omega),
    polyDenA_append, Semiring.right_distrib]
  congr 1
  simp only [polyDenA, BitVec.add_zero]
  rw [bv64_getElem_getD0 tmon (by have := hwf.2.2.2.1; omega) rfl,
    bv64_getElem_getD0 tcoef (by have := hwf.2.2.2.1; omega) rfl]

/-- `crp_bv64_mul_slices` satisfies `bv64MulSlicesSpec`. -/
public theorem crp_bv64_mul_slices_wp (Γ : Env)
    (hRow : Γ.Has "crp_bv64_mul_row" bv64MulRowSpec)
    (hComb : Γ.Has "crp_bv64_combine" bv64CombineSpec) :
    ∀ xs m Q X, bv64MulSlicesSpec xs m Q X → Func.wp Γ crp_bv64_mul_slices_body xs m Q X := by
  rintro ⟨work, unit, abase, alen, bbase, blen, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, habnd, hbbnd, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  unfold Func.wp crp_bv64_mul_slices_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [])
        (fun () ml => ml = mem ∧ (alen = 0#64 ∨ blen = 0#64))
        (fun _ () ml ⟨rfl, h0⟩ => ?_) (fun J0 hJ0 => ?_)
      · sym =>
          fsteps
          tactic =>
            rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
            have httEq : hdr[8 / 8]'(by omega) = hdr.getD 1 0#64 :=
              bv64_getElem_getD0 hdr (by omega) rfl
            have hpk2' : pk2 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64 := by
              rw [hpk2, hpk1, httEq]
            have hwm2 : (Bv64WorkMem work unit.toNat pk2 pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
                R) m2 :=
              bv64WorkMem_of_sep (by rw [hpk2']; simp [hhL]) hpL htmL htcL htmpML htmpCL hixL hix2L
                hu64 hu58 (by framecalc)
            exact hQ 1#64 pk2 pool tmon tcoef tmpMon tmpCoef ix ix2 m2 hwm2 fun _ =>
              bv64_mul_slices_zero_post hhL hpL htmL htcL hwf hideal h0 hpk2'
      · sym =>
          fsteps_nogrp
          · tactic => exact ⟨rfl, Or.inl hc⟩
          · tactic => exact ⟨rfl, Or.inr hc⟩
          · -- both nonzero: work[14] = 0, loop i < alen calling mul_row, then combine
            tactic =>
              rename_i m0 pk0 hpk0 _ hm0
              generalize httV : hdr[8 / 8]'(by omega) = ttop at *
              have httEq : ttop = hdr.getD 1 0#64 :=
                httV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hpk0' : pk0 = hdr.set 14 0#64 := by rw [hpk0]
              have hpk0L : pk0.length = 2048 := by rw [hpk0']; simp [hhL]
              generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
                  unit * 8 + unit * 8 = pIx2 at hm0 ⊢
              generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
                  unit * 8 = pIx at hm0 ⊢
              generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
                  unit * 8 = pTmpC at hm0 ⊢
              generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
                  unit * 8 = pTmpM at hm0 ⊢
              generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hm0 ⊢
              generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hm0 ⊢
              generalize hpP : work + 2048 * 8 = pP at hm0 ⊢
              have hptrs : MulPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
                ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
              clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm hsep httV hpk0
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) ml =>
                  ∃ (hdr1 pool1 tm1 tc1 : List (BitVec 64)),
                    (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2 ⋆ R) ml ∧
                    i.toNat ≤ alen.toNat ∧
                    (∀ u, u ≠ 0 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64) ∧
                    (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat ∧
                    (hdr1.getD 0 0#64).toNat ≤ 2 * unit.toNat ∧
                    pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
                    ttop.toNat + (hdr1.getD 14 0#64).toNat ≤ unit.toNat ∧
                    tm1.take ttop.toNat = tmon.take ttop.toNat ∧
                    tc1.take ttop.toNat = tcoef.take ttop.toNat ∧
                    (∀ k < ttop.toNat + (hdr1.getD 14 0#64).toNat,
                      MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat) ∧
                    (∀ ctx : Context (BitVec 64),
                      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat (hdr1.getD 14 0#64).toNat) =
                        polyDenA ctx pool (polySlice tmon tcoef abase.toNat i.toNat) *
                          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat)))
                (fun (i, ()) _ => alen.toNat - i.toNat)
                (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    have hwm0 : (Bv64WorkMem work unit.toNat pk0 pool tmon tcoef tmpMon tmpCoef ix
                        ix2 ⋆ R) m0 := mulWorkMem_of_ptrs hptrs hpk0L hpL htmL htcL htmpML htmpCL
                      hixL hix2L hu64 hu58 (by framecalc)
                    have hg0 : pk0.getD 0 0#64 = hdr.getD 0 0#64 := by
                      rw [hpk0', bv64_getD_set_ne _ _ _ _ (by omega)]
                    have hg14 : pk0.getD 14 0#64 = 0#64 := by
                      rw [hpk0', bv64_getD_set_self _ _ _ (by omega)]
                    refine ⟨pk0, pool, tmon, tcoef, hwm0, Nat.zero_le _,
                      fun u _ h14 => by rw [hpk0', bv64_getD_set_ne _ _ _ _ (by omega)],
                      by rw [hg0]; exact Nat.le_refl _, by rw [hg0]; exact hwf.2.1, rfl,
                      by rw [hg14, httEq]; simpa using hwf.2.2.2.1, rfl, rfl,
                      fun k hk => by
                        rw [hg0]; rw [hg14, httEq] at hk
                        exact hwf.2.2.2.2.2.2.2.1 k (by simpa using hk),
                      fun ctx => by rw [hg14]; simp [polySlice_zero, polyDenA]⟩
              · rcases hinv with ⟨hdr1, pool1, tm1, tc1, hwm1, hile, hh1Oth, hmLe, hmU, hp1Pref,
                  hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
                obtain ⟨hh1L, hp1L, htm1L, htc1L, _, _, _, _, _, _, hsep1⟩ :=
                  mulWorkMem_to_ptrs hptrs hwm1
                clear hwm1 hJ0 hpk0' hpk0L hm0
                sym =>
                  fstep
                  fstep
                  · -- loop body: i < alen
                    ftactic =>
                      clear hComb hideal
                      have hwm1 : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef
                          ix ix2 ⋆ R) ml :=
                        mulWorkMem_of_ptrs hptrs hh1L hp1L htm1L htc1L htmpML htmpCL hixL hix2L
                          hu64 hu58 hsep1
                      have hilt : i.toNat < alen.toNat := hc
                      have hsrc : ((abase + i) * 8#64).toNat / 8 = abase.toNat + i.toNat :=
                        bv64_add_mul8_div8 abase i (by rw [← httEq] at habnd; omega)
                      have haiLt : abase.toNat + i.toNat < ttop.toNat := by
                        rw [← httEq] at habnd; omega
                      have hsrcM : tm1[((abase + i) * 8#64).toNat / 8]'(by omega) =
                          tmon.getD (abase.toNat + i.toNat) 0#64 := by
                        have h1 : (tm1.take ttop.toNat)[abase.toNat + i.toNat]'(by
                            simp [List.length_take]; omega) =
                            (tmon.take ttop.toNat)[abase.toNat + i.toNat]'(by
                              simp [List.length_take]; omega) := by congr 1
                        simp only [List.getElem_take] at h1
                        rw [← bv64_getElem_getD0 tmon (by omega) rfl, ← h1]; congr 1
                      have hsrcC : tc1[((abase + i) * 8#64).toNat / 8]'(by omega) =
                          tcoef.getD (abase.toNat + i.toNat) 0#64 := by
                        have h1 : (tc1.take ttop.toNat)[abase.toNat + i.toNat]'(by
                            simp [List.length_take]; omega) =
                            (tcoef.take ttop.toNat)[abase.toNat + i.toNat]'(by
                              simp [List.length_take]; omega) := by congr 1
                        simp only [List.getElem_take] at h1
                        rw [← bv64_getElem_getD0 tcoef (by omega) rfl, ← h1]; congr 1
                      have hm1Ge1 : 1 ≤ (hdr1.getD 0 0#64).toNat := by have := hwf.1; omega
                      have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
                        rw [list_getD_prefix 0#64 hp1Pref (by exact hwf.1) (by omega) (by omega)]
                        exact hwf.2.2.1
                      have hh1_1 : hdr1.getD 1 0#64 = ttop := by
                        rw [hh1Oth 1 (by omega) (by omega), httEq]
                      have hmaV1 : MonValid pool1 (hdr1.getD 0 0#64).toNat
                          (tm1[((abase + i) * 8#64).toNat / 8]'(by rw [hsrc]; omega)).toNat := by
                        rw [hsrcM]
                        exact (monValid_prefix hp1Pref hmLe (by omega)
                          (hwf.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) (by rw [← httEq]; omega))).1
                      have hfit1 : (hdr1.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat ≤
                          unit.toNat := by rw [hh1_1]; exact hfit
                      have hbbnd1 : bbase.toNat + blen.toNat ≤ (hdr1.getD 1 0#64).toNat := by
                        rw [hh1_1, httEq]; exact hbbnd
                      have hmV1' : ∀ k < (hdr1.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat,
                          MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat := by
                        rw [hh1_1]; exact hmV1
                    fsteps_nogrp
                    fcall hRow using hwm1
                    rename_i r hdr2 pool2 tm2 tc2 mem2 hrowPost
                    fsteps_nogrp
                    · tactic =>
                        exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpMon tmpCoef ix ix2 mem2 hm
                          (fun h => absurd rfl h)
                    · tactic =>
                        have : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                        omega
                    · tactic =>
                        obtain ⟨hh2Oth, hm2Le, hm2U, hp2Pref, _, hfit2, htm2Pref, htc2Pref,
                          hmV2, hrowDen⟩ := hrowPost hc
                        have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                        have hp2p0 : pool2.take (hdr.getD 0 0#64).toNat =
                            pool.take (hdr.getD 0 0#64).toNat := by
                          have h := congrArg (List.take (hdr.getD 0 0#64).toNat) hp2Pref
                          simp only [List.take_take, Nat.min_eq_left hmLe] at h
                          exact h.trans hp1Pref
                        have htm2p0 : tm2.take ttop.toNat = tmon.take ttop.toNat := by
                          have h := congrArg (List.take ttop.toNat) htm2Pref
                          rw [hh1_1] at h
                          simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
                          exact h.trans htm1Pref
                        have htc2p0 : tc2.take ttop.toNat = tcoef.take ttop.toNat := by
                          have h := congrArg (List.take ttop.toNat) htc2Pref
                          rw [hh1_1] at h
                          simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
                          exact h.trans htc1Pref
                        refine ⟨hdr2, pool2, tm2, tc2, hm, by omega,
                          fun u hu0 hu14 => (hh2Oth u hu0 hu14).trans (hh1Oth u hu0 hu14),
                          by omega, hm2U, hp2p0, by rw [← hh1_1]; exact hfit2, htm2p0, htc2p0,
                          by rw [← hh1_1]; exact hmV2, ?_⟩
                        exact bv64_mul_slices_step_den hp1L htmL htcL htm1L htc1L hwf httEq habnd
                          hbbnd hilt hh1_1 hmLe hmU hp1Pref htm1Pref htc1Pref hu58 hden1
                          (fun ctx => by have h := hrowDen ctx; rw [hsrcM, hsrcC] at h; exact h)
                  · -- loop exit: i == alen, call combine, update work[1,5,6]
                    fsteps_nogrp
                    ftactic =>
                      have hieq : i.toNat = alen.toNat := by omega
                      rw [hieq] at hden1
                      have hwm1 : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef
                          ix ix2 ⋆ R) ml :=
                        mulWorkMem_of_ptrs hptrs hh1L hp1L htm1L htc1L htmpML htmpCL hixL hix2L
                          hu64 hu58 hsep1
                      generalize hcntV : hdr1[112 / 8]'(by omega) = cnt at *
                      have hcntEq : cnt = hdr1.getD 14 0#64 :=
                        hcntV.symm.trans (bv64_getElem_getD0 hdr1 (by omega) rfl)
                      have hmtopLe1 : (hdr1.getD 0 0#64).toNat ≤ pool1.length := by
                        rw [hp1L]; exact hmU
                      have hfitC : ttop.toNat + cnt.toNat ≤ unit.toNat := by rw [hcntEq]; exact hfit
                      have hmVC : ∀ j < cnt.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
                          (tm1.getD (ttop.toNat + j) 0#64).toNat := fun j hj => by
                        rw [hcntEq] at hj; exact hmV1 (ttop.toNat + j) (by omega)
                    fcall hComb using hwm1
                    rename_i k hdr2 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 mem3 hh2Oth hkLe
                      htm2Pref htc2Pref hmV2 hcombDen
                    ftactic =>
                      obtain ⟨hh2L, _, htm2L, htc2L, htmpM2L, htmpC2L, hix21L, hix22L, _, _,
                          hsep3⟩ := mulWorkMem_to_ptrs hptrs hm
                      clear hwm1 hsep1 hm
                    fsteps_nogrp
                    tactic =>
                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m4 pk3 hpk3 _ _
                      have hpk3' : pk3 = ((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k := by
                        rw [hpk3, hpk2, hpk1]
                      have hwm4 : (Bv64WorkMem work unit.toNat pk3 pool1 tm2 tc2 tmpMon2 tmpCoef2
                          ix2_1 ix2_2 ⋆ R) m4 :=
                        mulWorkMem_of_ptrs hptrs (by rw [hpk3']; simp [hh2L]) hp1L htm2L htc2L
                          htmpM2L htmpC2L hix21L hix22L hu64 hu58 (by framecalc)
                      have hpost := bv64_mul_slices_post hhL hpL hp1L htmL htcL htm1L htc1L htm2L
                        htc2L hwf hideal httEq hmLe hmU hp1Pref hfitC hkLe hh1Oth hh2Oth hh2L
                        htm1Pref htc1Pref htm2Pref htc2Pref (by rw [hcntEq]; exact hmV1) hmV2
                        (by rw [hcntEq]; exact hden1) hcombDen hpk3' hu58
                      exact hQ 1#64 pk3 pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 m4 hwm4
                        fun _ => hpost

/-! ## 3. `crp_bv64_pow_step_wp` & `crp_bv64_op_pow_wp` -/

private theorem bv64_pow_update_pair {unit : Nat}
    {hdr pool tmon tcoef hdr' : List (BitVec 64)} {i1 i2 : Nat}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hi1 : i1 = 10 ∨ i1 = 12) (hi2 : i2 = i1 + 1)
    (h56 : (hdr.getD 5 0#64).toNat + (hdr.getD 6 0#64).toNat ≤ (hdr.getD 1 0#64).toNat)
    (hhdr' : hdr' = (hdr.set i1 (hdr.getD 5 0#64)).set i2 (hdr.getD 6 0#64)) :
    Bv64StateWf unit hdr' pool tmon tcoef ∧
    Bv64IdealSound hdr' pool tmon tcoef ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool tmon tcoef ∧
    hdr'.getD i1 0#64 = hdr.getD 5 0#64 ∧
    hdr'.getD i2 0#64 = hdr.getD 6 0#64 ∧
    (∀ u, u ≠ i1 → u ≠ i2 → hdr'.getD u 0#64 = hdr.getD u 0#64) := by
  have hg1 : hdr'.getD i1 0#64 = hdr.getD 5 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hg2 : hdr'.getD i2 0#64 = hdr.getD 6 0#64 := by
    rw [hhdr', bv64_getD_set_self _ _ _ (by simp [hhL]; omega)]
  have hgOth : ∀ u, u ≠ i1 → u ≠ i2 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h1 h2 => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf' : Bv64StateWf unit hdr' pool tmon tcoef := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega)]; exact hwf.1,
      by rw [hgOth 0 (by omega) (by omega)]; exact hwf.2.1, hwf.2.2.1,
      by rw [hgOth 1 (by omega) (by omega)]; exact hwf.2.2.2.1,
      by rw [hgOth 2 (by omega) (by omega)]; exact hwf.2.2.2.2.1,
      by rw [hgOth 3 (by omega) (by omega)]; exact hwf.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega) (by omega)]; exact hwf.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega)]; rw [hgOth 1 (by omega) (by omega)] at hk
        exact hwf.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by
        rw [hgOth 2 (by omega) (by omega)] at hs
        rw [hgOth (64 + s) (by omega) (by omega), hgOth (128 + s) (by omega) (by omega),
          hgOth (192 + s) (by omega) (by omega), hgOth 1 (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.1 s hs,
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega), hgOth (512 + h) (by omega) (by omega),
          hgOth 1 (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.1 h hh,
      fun t ht => by
        rw [hgOth 4 (by omega) (by omega)] at ht
        rw [hgOth (768 + t) (by omega) (by omega), hgOth (1280 + t) (by omega) (by omega),
          hgOth 1 (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool tmon tcoef :=
    ⟨by rw [hgOth 0 (by omega) (by omega)]; exact Nat.le_refl _,
      by rw [hgOth 1 (by omega) (by omega)]; exact Nat.le_refl _, rfl, rfl, rfl,
      by rw [hgOth 3 (by omega) (by omega)],
      by rw [hgOth 4 (by omega) (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega), hgOth (512 + h) (by omega) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega) (by omega), hgOth (1280 + t) (by omega) (by omega)⟩⟩
  have hideal' : Bv64IdealSound hdr' pool tmon tcoef := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega) (by omega)]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega) (by omega)] at hs
      rw [hgOth (192 + s) (by omega) (by omega)] at hid
      rw [bv64Extends_stkDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hs
        (hgOth (64 + s) (by omega) (by omega)) (hgOth (128 + s) (by omega) (by omega)) ctx]
      exact hb.1 s hs hid
    · rw [hgOth 4 (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htmL htcL htcL hext hwf' ht ctx]
      exact hb.2 t ht
  have _ := h56
  exact ⟨hwf', hideal', hext, hg1, hg2, hgOth⟩

/-- `crp_bv64_pow_step` satisfies `bv64PowStepSpec`. -/
public theorem crp_bv64_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec) :
    ∀ xs m Q X, bv64PowStepSpec xs m Q X → Func.wp Γ crp_bv64_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
    rw [BitVec.toNat_and]
    change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
    exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
  unfold Func.wp crp_bv64_pow_step_body
  sym =>
    ftactic =>
      refine wp_join_group (ts := [])
        (fun () mJ =>
          ∃ (hdrJ poolJ tmJ tcJ tmpMJ tmpCJ ixJ ix2J : List (BitVec 64)),
            (Bv64WorkMem work unit.toNat hdrJ poolJ tmJ tcJ tmpMJ tmpCJ ixJ ix2J ⋆ R) mJ ∧
            Bv64StateWf unit.toNat hdrJ poolJ tmJ tcJ ∧
            Bv64IdealSound hdrJ poolJ tmJ tcJ ∧
            Bv64Extends hdr pool tmon tcoef hdrJ poolJ tmJ tcJ ∧
            hdrJ.getD 2 0#64 = hdr.getD 2 0#64 ∧
            hdrJ.getD 4 0#64 = hdr.getD 4 0#64 ∧
            (∀ s < (hdr.getD 2 0#64).toNat,
              hdrJ.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
              hdrJ.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
              hdrJ.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
            (hdrJ.getD 10 0#64).toNat + (hdrJ.getD 11 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat ∧
            (hdrJ.getD 12 0#64).toNat + (hdrJ.getD 13 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat ∧
            (∀ ctx : Context (BitVec 64),
              polyDenA ctx poolJ (polySlice tmJ tcJ (hdrJ.getD 10 0#64).toNat
                (hdrJ.getD 11 0#64).toNat) =
                (if e.toNat % 2 = 1 then
                  polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
                    (hdr.getD 11 0#64).toNat) *
                  polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
                    (hdr.getD 13 0#64).toNat)
                 else
                  polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
                    (hdr.getD 11 0#64).toNat)) ∧
              polyDenA ctx poolJ (polySlice tmJ tcJ (hdrJ.getD 12 0#64).toNat
                (hdrJ.getD 13 0#64).toNat) =
                polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
                  (hdr.getD 13 0#64).toNat)))
        (fun _ () mJ hJ => ?_) (fun J1 hJ1 => ?_)
      · -- Join block: if (e > 1) { cur = cur * cur } return 1
        rcases hJ with ⟨hdrJ, poolJ, tmJ, tcJ, tmpMJ, tmpCJ, ixJ, ix2J, hwmJ, hwfJ, hidealJ,
          hextJ, hspJ, hnsJ, hstkJ, hrBndJ, hcBndJ, hdenJ⟩
        obtain ⟨hhJL, hpJL, htmJL, htcJL, htmpMJL, htmpCJL, hixJL, hix2JL, _, _, hsepJ⟩ :=
          bv64WorkMem_to_sep hwmJ
        sym =>
          ftactic =>
            refine wp_join_group (ts := [])
              (fun () mF =>
                ∃ (hdrF poolF tmF tcF tmpMF tmpCF ixF ix2F : List (BitVec 64)),
                  (Bv64WorkMem work unit.toNat hdrF poolF tmF tcF tmpMF tmpCF ixF ix2F ⋆ R) mF ∧
                  Bv64StateWf unit.toNat hdrF poolF tmF tcF ∧
                  Bv64IdealSound hdrF poolF tmF tcF ∧
                  Bv64Extends hdr pool tmon tcoef hdrF poolF tmF tcF ∧
                  hdrF.getD 2 0#64 = hdr.getD 2 0#64 ∧
                  hdrF.getD 4 0#64 = hdr.getD 4 0#64 ∧
                  (∀ s < (hdr.getD 2 0#64).toNat,
                    hdrF.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
                    hdrF.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
                    hdrF.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
                  (hdrF.getD 10 0#64).toNat + (hdrF.getD 11 0#64).toNat ≤
                    (hdrF.getD 1 0#64).toNat ∧
                  (hdrF.getD 12 0#64).toNat + (hdrF.getD 13 0#64).toNat ≤
                    (hdrF.getD 1 0#64).toNat ∧
                  (∀ ctx : Context (BitVec 64),
                    polyDenA ctx poolF (polySlice tmF tcF (hdrF.getD 10 0#64).toNat
                      (hdrF.getD 11 0#64).toNat) *
                    (polyDenA ctx poolF (polySlice tmF tcF (hdrF.getD 12 0#64).toNat
                      (hdrF.getD 13 0#64).toNat)) ^ (e.toNat / 2) =
                    polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
                      (hdr.getD 11 0#64).toNat) *
                    (polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
                      (hdr.getD 13 0#64).toNat)) ^ e.toNat))
              (fun _ () mF hF => ?_) (fun J2 hJ2 => ?_)
            · rcases hF with ⟨hdrF, poolF, tmF, tcF, tmpMF, tmpCF, ixF, ix2F, hwmF, hpost⟩
              sym =>
                fsteps
                tactic =>
                  exact hQ 1#64 hdrF poolF tmF tcF tmpMF tmpCF ixF ix2F mF hwmF fun _ => hpost
            · sym =>
                fsteps_nogrp
                · -- e > 1: square cur
                  ftactic =>
                    have hcBndJ' : (hdrJ[96 / 8]'(by omega)).toNat +
                        (hdrJ[104 / 8]'(by omega)).toNat ≤ (hdrJ.getD 1 0#64).toNat := by
                      rw [bv64_getElem_getD0 hdrJ (by omega) rfl,
                        bv64_getElem_getD0 hdrJ (by omega) rfl]; exact hcBndJ
                  fcall hMul using hwmJ
                  rename_i r2 hdr3 pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3 mem3 hmul2
                  fsteps_nogrp
                  · tactic =>
                      exact hQ 0#64 hdr3 pool3 tm3 tc3 tmpM3 tmpC3 ix3 ix2_3 mem3 hm
                        (fun h => absurd rfl h)
                  · ftactic =>
                      obtain ⟨hwf3, hideal3, hext3, hsp3, hns3, hstk3, h10_13_3, h56_3, hden3⟩ :=
                        hmul2 hc
                      obtain ⟨hh3L, hp3L, htm3L, htc3L, htmpM3L, htmpC3L, hix3L, hix23L, _, _,
                          hsep3⟩ := bv64WorkMem_to_sep hm
                      clear hm
                    fsteps_nogrp
                    tactic =>
                      rename_i _ pk3 hpk3 _ _ m4 pk4 hpk4 _ _
                      have hpk3' : pk3 = hdr3.set 12 (hdr3.getD 5 0#64) := by
                        rw [hpk3, bv64_getElem_getD0 hdr3 (by omega) rfl]
                      have hg6_pk3 : pk3[6]'(by rw [hpk3']; simp [hh3L]) = hdr3.getD 6 0#64 := by
                        rw [bv64_getElem_getD0 pk3 (by rw [hpk3']; simp [hh3L]) rfl, hpk3',
                          bv64_getD_set_ne _ _ _ _ (by omega)]
                      have hpk4' : pk4 = (hdr3.set 12 (hdr3.getD 5 0#64)).set 13
                          (hdr3.getD 6 0#64) := by
                        rw [hpk4, hg6_pk3, hpk3']
                      have hwm4 : (Bv64WorkMem work unit.toNat pk4 pool3 tm3 tc3 tmpM3 tmpC3 ix3
                          ix2_3 ⋆ R) m4 :=
                        bv64WorkMem_of_sep (by rw [hpk4']; simp [hh3L]) hp3L htm3L htc3L htmpM3L
                          htmpC3L hix3L hix23L hu64 hu58 (by framecalc)
                      obtain ⟨hwf4, hideal4, hext4, hg12, hg13, hgOth4⟩ :=
                        bv64_pow_update_pair hh3L hp3L htm3L htc3L hwf3 hideal3 (Or.inr rfl) rfl
                          h56_3 hpk4'
                      refine ⟨pk4, pool3, tm3, tc3, tmpM3, tmpC3, ix3, ix2_3, hwm4,
                        hwf4, hideal4, bv64Extends_trans (bv64Extends_trans hextJ hext3) hext4,
                        by rw [hgOth4 2 (by omega) (by omega), hsp3, hspJ],
                        by rw [hgOth4 4 (by omega) (by omega), hns3, hnsJ],
                        fun s hs => by
                          have hsJ : s < (hdrJ.getD 2 0#64).toNat := by rw [hspJ]; exact hs
                          exact ⟨by
                              rw [hgOth4 (64 + s) (by omega) (by omega), (hstk3 s hsJ).1,
                              (hstkJ s hs).1],
                            by
                              rw [hgOth4 (128 + s) (by omega) (by omega), (hstk3 s hsJ).2.1,
                              (hstkJ s hs).2.1],
                            by
                              rw [hgOth4 (192 + s) (by omega) (by omega), (hstk3 s hsJ).2.2,
                              (hstkJ s hs).2.2]⟩,
                        by rw [hgOth4 10 (by omega) (by omega), hgOth4 11 (by omega) (by omega),
                            hgOth4 1 (by omega) (by omega), h10_13_3 10 (by omega) (by omega),
                            h10_13_3 11 (by omega) (by omega)]
                           have := hext3.2.1; omega,
                        by rw [hg12, hg13, hgOth4 1 (by omega) (by omega)]; exact h56_3,
                        fun ctx => ?_⟩
                      rw [hgOth4 10 (by omega) (by omega), hgOth4 11 (by omega) (by omega),
                        h10_13_3 10 (by omega) (by omega), h10_13_3 11 (by omega) (by omega),
                        bv64Extends_polyDenA hwfJ hpJL hp3L htmJL htm3L htcJL htc3L hext3 hwf3
                          hrBndJ ctx,
                        (hdenJ ctx).1, hg12, hg13, hden3 ctx,
                        bv64_getElem_getD0 hdrJ (by omega) rfl,
                        bv64_getElem_getD0 hdrJ (by omega) rfl, (hdenJ ctx).2]
                      exact pow_sq_mul_step
                        (polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
                          (hdr.getD 11 0#64).toNat))
                        (polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
                          (hdr.getD 13 0#64).toNat)) e.toNat
                · -- e <= 1 (so e == 1 since e > 0!)
                  tactic =>
                    have he1 : e.toNat = 1 := by
                      change ¬(1#64 : BitVec 64).toNat < e.toNat at hc; simp at hc; omega
                    refine ⟨hdrJ, poolJ, tmJ, tcJ, tmpMJ, tmpCJ, ixJ, ix2J, hwmJ,
                      hwfJ, hidealJ, hextJ, hspJ, hnsJ, hstkJ, hrBndJ, hcBndJ, fun ctx => ?_⟩
                    have h1 := (hdenJ ctx).1
                    rw [he1] at h1 ⊢
                    simp only [Nat.reduceMod, ↓reduceIte] at h1
                    simp only [Nat.reduceDiv, Semiring.pow_zero, Semiring.mul_one,
                      Semiring.pow_one]
                    exact h1
      · -- Entry: if ((e & 1) != 0) { res = res * cur } -> J1
        sym =>
          fsteps_nogrp
          · -- (e & 1) != 0
            ftactic =>
              have hodd : e.toNat % 2 = 1 := by
                have : (e &&& 1#64).toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
                omega
              have hrBnd' : (hdr[80 / 8]'(by omega)).toNat + (hdr[88 / 8]'(by omega)).toNat ≤
                  (hdr.getD 1 0#64).toNat := by
                rw [bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                exact hrBnd
              have hcBnd' : (hdr[96 / 8]'(by omega)).toNat + (hdr[104 / 8]'(by omega)).toNat ≤
                  (hdr.getD 1 0#64).toNat := by
                rw [bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                exact hcBnd
            fcall hMul using hm
            rename_i r1 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 mem1 hmul1
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 mem1 hm
                  (fun h => absurd rfl h)
            · ftactic =>
                obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, h10_13_1, h56_1, hden1⟩ := hmul1 hc
                obtain ⟨hh1L, hp1L, htm1L, htc1L, htmpM1L, htmpC1L, hix1L, hix21L, _, _, hsep1⟩ :=
                  bv64WorkMem_to_sep hm
                clear hm
              fsteps_nogrp
              tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                have hpk1' : pk1 = hdr1.set 10 (hdr1.getD 5 0#64) := by
                  rw [hpk1, bv64_getElem_getD0 hdr1 (by omega) rfl]
                have hg6_pk1 : pk1[6]'(by rw [hpk1']; simp [hh1L]) = hdr1.getD 6 0#64 := by
                  rw [bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hh1L]) rfl, hpk1',
                    bv64_getD_set_ne _ _ _ _ (by omega)]
                have hpk2' : pk2 = (hdr1.set 10 (hdr1.getD 5 0#64)).set 11 (hdr1.getD 6 0#64) := by
                  rw [hpk2, hg6_pk1, hpk1']
                have hwm2 : (Bv64WorkMem work unit.toNat pk2 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
                    R) m2 :=
                  bv64WorkMem_of_sep (by rw [hpk2']; simp [hh1L]) hp1L htm1L htc1L htmpM1L htmpC1L
                    hix1L hix21L hu64 hu58 (by framecalc)
                obtain ⟨hwf2, hideal2, hext2, hg10, hg11, hgOth2⟩ :=
                  bv64_pow_update_pair hh1L hp1L htm1L htc1L hwf1 hideal1 (Or.inl rfl) rfl h56_1
                    hpk2'
                refine ⟨pk2, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, hwm2,
                  hwf2, hideal2, bv64Extends_trans hext1 hext2,
                  by rw [hgOth2 2 (by omega) (by omega), hsp1],
                  by rw [hgOth2 4 (by omega) (by omega), hns1],
                  fun s hs => ⟨by rw [hgOth2 (64 + s) (by omega) (by omega), (hstk1 s hs).1],
                    by rw [hgOth2 (128 + s) (by omega) (by omega), (hstk1 s hs).2.1],
                    by rw [hgOth2 (192 + s) (by omega) (by omega), (hstk1 s hs).2.2]⟩,
                  by rw [hg10, hg11, hgOth2 1 (by omega) (by omega)]; exact h56_1,
                  by rw [hgOth2 12 (by omega) (by omega), hgOth2 13 (by omega) (by omega),
                      hgOth2 1 (by omega) (by omega), h10_13_1 12 (by omega) (by omega),
                      h10_13_1 13 (by omega) (by omega)]
                     have := hext1.2.1; omega,
                  fun ctx => ⟨?_, ?_⟩⟩
                · simp only [hodd, ↓reduceIte]
                  rw [hg10, hg11, hden1 ctx,
                    bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl,
                    bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                · rw [hgOth2 12 (by omega) (by omega), hgOth2 13 (by omega) (by omega),
                    h10_13_1 12 (by omega) (by omega), h10_13_1 13 (by omega) (by omega),
                    bv64Extends_polyDenA hwf hpL hp1L htmL htm1L htcL htc1L hext1 hwf1 hcBnd ctx]
          · -- (e & 1) == 0
            tactic =>
              have heven : e.toNat % 2 = 0 := by
                have : (e &&& 1#64).toNat = 0 := by
                  rw [show (e &&& 1#64) = (e &&& 1) from rfl, hc]; rfl
                omega
              refine ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, hm,
                hwf, hideal, bv64Extends_refl hdr pool tmon tcoef, rfl, rfl,
                fun _ _ => ⟨rfl, rfl, rfl⟩, hrBnd, hcBnd, fun ctx => ?_⟩
              simp [heven]

private theorem bv64_op_pow_init_one {unit : Nat}
    {hdr pool tmon tcoef tm1 tc1 hdr1 : List (BitVec 64)} {ttop : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64) (httLt : ttop.toNat < unit)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (htm1 : tm1 = tmon.set ttop.toNat 0#64) (htc1 : tc1 = tcoef.set ttop.toNat 1#64)
    (hhdr1 : hdr1 = hdr.set 1 (ttop + 1#64)) :
    Bv64StateWf unit hdr1 pool tm1 tc1 ∧
    Bv64IdealSound hdr1 pool tm1 tc1 ∧
    Bv64Extends hdr pool tmon tcoef hdr1 pool tm1 tc1 ∧
    ttop.toNat + 1 ≤ (hdr1.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64), polyDenA ctx pool (polySlice tm1 tc1 ttop.toNat 1) = 1#64) := by
  have htm1L : tm1.length = unit := by rw [htm1]; simp [htmL]
  have htc1L : tc1.length = unit := by rw [htc1]; simp [htcL]
  have htt1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by omega)
  have hg1 : hdr1.getD 1 0#64 = ttop + 1#64 := by rw [hhdr1, bv64_getD_set_self _ _ _ (by omega)]
  have hgOth : ∀ u, u ≠ 1 → hdr1.getD u 0#64 = hdr.getD u 0#64 := fun u h1 => by
    rw [hhdr1, bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf1 : Bv64StateWf unit hdr1 pool tm1 tc1 := by
    refine ⟨by rw [hgOth 0 (by omega)]; exact hwf.1,
      by rw [hgOth 0 (by omega)]; exact hwf.2.1, hwf.2.2.1,
      by rw [hg1, htt1]; omega,
      by rw [hgOth 2 (by omega)]; exact hwf.2.2.2.2.1,
      by rw [hgOth 3 (by omega)]; exact hwf.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega)]; exact hwf.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega)]; rw [hg1, htt1] at hk; rw [htm1]
        by_cases hlt : k < ttop.toNat
        · rw [bv64_getD_set_ne _ _ _ _ (by omega)]
          exact hwf.2.2.2.2.2.2.2.1 k (by rw [← httEq]; exact hlt)
        · have hke : k = ttop.toNat := by omega
          subst hke; rw [bv64_getD_set_self _ _ _ (by omega)]
          have hm1 : 1 ≤ (hdr.getD 0 0#64).toNat := hwf.1
          have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
          refine ⟨by change 0 < _; omega, by rw [hpL]; exact hwf.2.1, ?_⟩
          change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; omega,
      fun s hs => by
        rw [hgOth 2 (by omega)] at hs
        rw [hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega),
          hg1, htt1]
        have hss := hwf.2.2.2.2.2.2.2.2.1 s hs
        exact ⟨by rw [← httEq] at hss; omega, hss.2⟩,
      fun h hh => by
        rw [hgOth 3 (by omega)] at hh
        rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega), hg1, htt1]
        have hhh := hwf.2.2.2.2.2.2.2.2.2.1 h hh; rw [← httEq] at hhh; omega,
      fun t ht => by
        rw [hgOth 4 (by omega)] at ht
        rw [hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega), hg1, htt1]
        have htt := hwf.2.2.2.2.2.2.2.2.2.2 t ht; rw [← httEq] at htt; omega⟩
  have hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool tm1 tc1 :=
    ⟨by rw [hgOth 0 (by omega)]; exact Nat.le_refl _, by rw [hg1, htt1, ← httEq]; omega, rfl,
      by rw [← httEq, htm1, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)],
      by rw [← httEq, htc1, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)],
      by rw [hgOth 3 (by omega)],
      by rw [hgOth 4 (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)⟩⟩
  have hideal1 : Bv64IdealSound hdr1 pool tm1 tc1 := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hpL htmL htm1L htcL htc1L hext1 hwf1 hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega)]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega)] at hs; rw [hgOth (192 + s) (by omega)] at hid
      rw [bv64Extends_stkDen hwf hpL hpL htmL htm1L htcL htc1L hext1 hwf1 hs
        (hgOth (64 + s) (by omega)) (hgOth (128 + s) (by omega)) ctx]
      exact hb.1 s hs hid
    · rw [hgOth 4 (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm1L htcL htc1L hext1 hwf1 ht ctx]
      exact hb.2 t ht
  refine ⟨hwf1, hideal1, hext1, by rw [hg1, htt1]; exact Nat.le_refl _, fun ctx => ?_⟩
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (by omega) (by omega),
    polySlice_zero, List.nil_append]
  have h1 : tm1[ttop.toNat + 0]'(by omega) = 0#64 := by
    rw [bv64_getElem_getD0 tm1 (by omega) (Nat.add_zero _), htm1,
      bv64_getD_set_self _ _ _ (by omega)]
  have h2 : tc1[ttop.toNat + 0]'(by omega) = 1#64 := by
    rw [bv64_getElem_getD0 tc1 (by omega) (Nat.add_zero _), htc1,
      bv64_getD_set_self _ _ _ (by omega)]
  rw [h1, h2]
  exact polyDenA_const ctx pool 1#64 hwf.2.2.1

private theorem bv64_op_pow_finish {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr' : List (BitVec 64)}
    {rb rl newId : BitVec 64} {exp : Nat}
    (hh1L : hdr1.length = 2048) (hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hwf1 : Bv64StateWf unit hdr1 pool1 tm1 tc1) (hideal1 : Bv64IdealSound hdr1 pool1 tm1 tc1)
    (hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool1 tm1 tc1)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat)
    (hspEq1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hnsEq1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : ∀ s < (hdr.getD 2 0#64).toNat,
      hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr1.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (hrBnd : rb.toNat + rl.toNat ≤ (hdr1.getD 1 0#64).toNat)
    (hnewId : newId = 0#64 ∨ (newId = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 ∧
        0 < exp))
    (hden : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 rb.toNat rl.toNat) =
        (bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ^ exp)
    (hhdr' : hdr' = ((hdr1.set (64 + ((hdr.getD 2 0#64).toNat - 1)) rb).set
        (128 + ((hdr.getD 2 0#64).toNat - 1)) rl).set
        (192 + ((hdr.getD 2 0#64).toNat - 1)) newId) :
    1 ≤ (hdr.getD 2 0#64).toNat ∧
    Bv64StateWf unit hdr' pool1 tm1 tc1 ∧
    Bv64IdealSound hdr' pool1 tm1 tc1 ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool1 tm1 tc1 ∧
    hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 1,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx hdr' pool1 tm1 tc1 ((hdr.getD 2 0#64).toNat - 1) =
        (bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ^ exp) := by
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  let top := (hdr.getD 2 0#64).toNat - 1
  have hgB : hdr'.getD (64 + top) 0#64 = rb := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega)]
  have hgL : hdr'.getD (128 + top) 0#64 = rl := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, hh1L]; omega)]
  have hgI : hdr'.getD (192 + top) 0#64 = newId := by
    rw [hhdr', bv64_getD_set_self _ _ _ (by rw [List.length_set, List.length_set, hh1L]; omega)]
  have hgOth : ∀ u, u ≠ 64 + top → u ≠ 128 + top → u ≠ 192 + top →
      hdr'.getD u 0#64 = hdr1.getD u 0#64 := fun u h1 h2 h3 => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]
  have hnid01 : newId = 0#64 ∨ newId = 1#64 := by
    rcases hnewId with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact (hwf.2.2.2.2.2.2.2.2.1 top (by omega)).2
  have hwf' : Bv64StateWf unit hdr' pool1 tm1 tc1 := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega) (by omega)]; exact hwf1.1,
      by rw [hgOth 0 (by omega) (by omega) (by omega)]; exact hwf1.2.1, hwf1.2.2.1,
      by rw [hgOth 1 (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.1,
      by rw [hgOth 2 (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.2.1,
      by rw [hgOth 3 (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega) (by omega)]
        rw [hgOth 1 (by omega) (by omega) (by omega)] at hk
        exact hwf1.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by
        rw [hgOth 2 (by omega) (by omega) (by omega), hspEq1] at hs
        rw [hgOth 1 (by omega) (by omega) (by omega)]
        by_cases hlt : s < top
        · rw [hgOth (64 + s) (by omega) (by omega) (by omega),
            hgOth (128 + s) (by omega) (by omega) (by omega),
            hgOth (192 + s) (by omega) (by omega) (by omega)]
          exact hwf1.2.2.2.2.2.2.2.2.1 s (by rw [hspEq1]; exact hs)
        · have hse : s = top := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨hrBnd, hnid01⟩,
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega) (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega) (by omega),
          hgOth (512 + h) (by omega) (by omega) (by omega),
          hgOth 1 (by omega) (by omega) (by omega)]
        exact hwf1.2.2.2.2.2.2.2.2.2.1 h hh,
      fun t ht => by
        rw [hgOth 4 (by omega) (by omega) (by omega)] at ht
        rw [hgOth (768 + t) (by omega) (by omega) (by omega),
          hgOth (1280 + t) (by omega) (by omega) (by omega),
          hgOth 1 (by omega) (by omega) (by omega)]
        exact hwf1.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hext1' : Bv64Extends hdr1 pool1 tm1 tc1 hdr' pool1 tm1 tc1 :=
    ⟨by rw [hgOth 0 (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      by rw [hgOth 1 (by omega) (by omega) (by omega)]; exact Nat.le_refl _, rfl, rfl, rfl,
      by rw [hgOth 3 (by omega) (by omega) (by omega)],
      by rw [hgOth 4 (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega)⟩⟩
  have hext := bv64Extends_trans hext1 hext1'
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx hdr' pool1 tm1 tc1 top =
        (bv64StkDen ctx hdr pool tmon tcoef top) ^ exp := fun ctx => by
    unfold bv64StkDen; rw [hgB, hgL]; exact hden ctx
  have hideal' : Bv64IdealSound hdr' pool1 tm1 tc1 := by
    intro ctx hhyps
    have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf' hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega) (by omega) (by omega)]; exact hh)
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hext1 hwf1 hh ctx]
      exact hhyps1 h (by rw [hext1.2.2.2.2.2.1]; exact hh)
    have hb1 := hideal1 ctx hhyps1
    have hb0 := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega) (by omega) (by omega), hspEq1] at hs
      by_cases hlt : s < top
      · rw [hgOth (192 + s) (by omega) (by omega) (by omega)] at hid
        rw [bv64Extends_stkDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf'
          (by rw [hspEq1]; exact hs) (hgOth (64 + s) (by omega) (by omega) (by omega))
          (hgOth (128 + s) (by omega) (by omega) (by omega)) ctx]
        exact hb1.1 s (by rw [hspEq1]; exact hs) hid
      · have hse : s = top := by omega
        subst hse; rw [hgI] at hid
        rcases hnewId with rfl | ⟨rfl, hexpPos⟩
        · exact absurd hid (by decide)
        · rw [htopDen ctx, hb0.1 top (by omega) hid]
          cases exp with
          | zero => omega
          | succ k => rw [Semiring.pow_succ, BitVec.mul_zero]
    · rw [hgOth 4 (by omega) (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf' ht ctx]
      exact hb1.2 t ht
  refine ⟨hsp1, hwf', hideal', hext,
    by rw [hgOth 2 (by omega) (by omega) (by omega), hspEq1],
    by rw [hgOth 4 (by omega) (by omega) (by omega), hnsEq1],
    fun s hs => ⟨by rw [hgOth (64 + s) (by omega) (by omega) (by omega), (hstk1 s (by omega)).1],
      by rw [hgOth (128 + s) (by omega) (by omega) (by omega), (hstk1 s (by omega)).2.1],
      by rw [hgOth (192 + s) (by omega) (by omega) (by omega), (hstk1 s (by omega)).2.2]⟩,
    htopDen⟩

/-- `crp_bv64_op_pow` satisfies `bv64OpPowSpec`. -/
public theorem crp_bv64_op_pow_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_pow_step" bv64PowStepSpec) :
    ∀ xs m Q X, bv64OpPowSpec xs m Q X → Func.wp Γ crp_bv64_op_pow_body xs m Q X := by
  rintro ⟨work, unit, exp, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe0 : (hdr[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact hwf.2.2.2.2.1
  unfold Func.wp crp_bv64_op_pow_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic =>
        exact hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp
        have hcFit := hc
        have hspEq0 : hdr[2]'(by omega) = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr (by omega) rfl
        have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
          have h1 : hdr[16 / 8]'(by omega) = hdr.getD 2 0#64 :=
              bv64_getElem_getD0 hdr (by omega) rfl
          rw [h1] at hcSp; change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp; omega
        have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
        have hidxB0 : ((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
        have hidxL0 : ((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
        have hidxI0 : ((192#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            192 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 192 1 _ (by omega) hsp1 hspLe
        have httEq0 : hdr[8 / 8]'(by omega) = hdr.getD 1 0#64 :=
          bv64_getElem_getD0 hdr (by omega) rfl
        have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
          rw [httEq0] at hcFit; change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcFit; omega
        have htmIdx0 : (hdr[8 / 8]'(by omega) * 8#64).toNat / 8 = (hdr.getD 1 0#64).toNat := by
          rw [httEq0]; exact bv64_mul8_div8 _ (by have := hwf.2.2.2.1; omega)
        generalize httV : hdr[8 / 8]'(by omega) = ttop at httEq0 htmIdx0 ⊢
        have htmIdxT : (ttop * 8#64).toNat / 8 < tmon.length := by rw [htmIdx0]; omega
        have htcIdxT : (ttop * 8#64).toNat / 8 < tcoef.length := by rw [htmIdx0]; omega
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : MulPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm
        sym =>
          fsteps_nogrp
          · -- exp == 0
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ m4 pkH4 hpkH4 _ _
              have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 :=
                hpkM.trans (by rw [htmIdx0])
              have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat 1#64 :=
                hpkC.trans (by rw [htmIdx0])
              have hpkH1' : pkH1 = hdr.set 1 (hdr.getD 1 0#64 + 1#64) := by rw [hpkH1, httEq0]
              have hpkH4' : pkH4 = ((pkH1.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                  (hdr.getD 1 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
                  (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
                rw [hpkH4, hpkH3, hpkH2, hidxB0, hidxL0, hidxI0, httEq0]
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                bv64_op_pow_init_one hhL hpL htmL htcL hwf hideal rfl httLt hu58 hpkM' hpkC' hpkH1'
              have hwm4 : (Bv64WorkMem work unit.toNat pkH4 pool pkM pkC tmpMon tmpCoef ix ix2 ⋆
                  R) m4 :=
                mulWorkMem_of_ptrs hptrs (by rw [hpkH4', hpkH1']; simp [hhL]) hpL
                  (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL])
                  htmpML htmpCL hixL hix2L hu64 hu58 (by framecalc)
              have hexp0 : exp.toNat = 0 := by rw [hc]; rfl
              have hpost := bv64_op_pow_finish (exp := exp.toNat) (by rw [hpkH1']; simp [hhL])
                hpL hpL htmL htcL
                (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL])
                hwf hideal hwf1 hideal1 hext1 hsp1
                (by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)])
                (by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)])
                (fun s _ => ⟨by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                  by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                  by rw [hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)]⟩)
                (by simpa using h1Bnd) (Or.inl rfl)
                (fun ctx => by rw [hexp0, Semiring.pow_zero]; exact honeDen ctx) hpkH4'
              exact hQ 1#64 pkH4 pool pkM pkC tmpMon tmpCoef ix ix2 m4 hwm4 fun _ => hpost
          · -- exp > 0: loop while (e > 0) calling pow_step
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ m5 pkH5 hpkH5 _ _
              have hcExp := hc
              have hexpPos : 0 < exp.toNat := by
                have : exp.toNat ≠ 0 := fun hz => hcExp (BitVec.eq_of_toNat_eq hz)
                omega
              generalize hcbV : hdr[((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
                  rw [hidxB0]; omega) = curB at ⊢
              generalize hclV : hdr[((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
                  rw [hidxL0]; omega) = curL at ⊢
              generalize haidV : hdr[((192#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
                  rw [hidxI0]; omega) = aid at ⊢
              generalize hspV : hdr[16 / 8]'(by omega) = sp at ⊢
              have hspEq : sp = hdr.getD 2 0#64 :=
                hspV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have httEq : ttop = hdr.getD 1 0#64 := httEq0
              have hcbEq : curB = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hcbV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxB0]; omega) hidxB0)
              have hclEq : curL = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hclV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxL0]; omega) hidxL0)
              have haidEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                haidV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxI0]; omega) hidxI0)
              have hidxB : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
                  64 + ((hdr.getD 2 0#64).toNat - 1) := by
                rw [hspEq]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
              have hidxL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
                  128 + ((hdr.getD 2 0#64).toNat - 1) := by
                rw [hspEq]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
              have hidxI : ((192#64 + sp - 1#64) * 8#64).toNat / 8 =
                  192 + ((hdr.getD 2 0#64).toNat - 1) := by
                rw [hspEq]; exact bv64_slot_idx 192 1 _ (by omega) hsp1 hspLe
              have htmIdx : (ttop * 8#64).toNat / 8 = ttop.toNat := by
                rw [htmIdx0, ← httEq]
              have hpkM' : pkM = tmon.set ttop.toNat 0#64 := hpkM.trans (by rw [htmIdx])
              have hpkC' : pkC = tcoef.set ttop.toNat 1#64 := hpkC.trans (by rw [htmIdx])
              have hpkH1' : pkH1 = hdr.set 1 (ttop + 1#64) := by rw [hpkH1]
              have hpkH5' : pkH5 = (((pkH1.set 10 ttop).set 11 1#64).set 12 curB).set 13 curL := by
                rw [hpkH5, hpkH4, hpkH3, hpkH2, hcbV, hclV]
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                bv64_op_pow_init_one hhL hpL htmL htcL hwf hideal httEq
                  (by rw [httEq]; exact httLt) hu58 hpkM' hpkC' hpkH1'
              have hpkH5L : pkH5.length = 2048 := by rw [hpkH5', hpkH1']; simp [hhL]
              have hpkML : pkM.length = unit.toNat := by rw [hpkM']; simp [htmL]
              have hpkCL : pkC.length = unit.toNat := by rw [hpkC']; simp [htcL]
              have hwm5 : (Bv64WorkMem work unit.toNat pkH5 pool pkM pkC tmpMon tmpCoef ix ix2 ⋆ R)
                  m5 := mulWorkMem_of_ptrs hptrs hpkH5L hpL hpkML hpkCL htmpML htmpCL hixL hix2L
                hu64 hu58 (by framecalc)
              have h5Oth : ∀ u, u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 →
                  pkH5.getD u 0#64 = pkH1.getD u 0#64 := fun u h10 h11 h12 h13 => by
                rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
              have hwf5 : Bv64StateWf unit.toNat pkH5 pool pkM pkC := by
                refine ⟨by rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.1,
                  by rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.1,
                  hwf1.2.2.1,
                  by rw [h5Oth 1 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.1,
                  by rw [h5Oth 2 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.2.1,
                  by rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega)]
                     exact hwf1.2.2.2.2.2.1,
                  by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega)]
                     exact hwf1.2.2.2.2.2.2.1,
                  fun k hk => by
                    rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega)]
                    rw [h5Oth 1 (by omega) (by omega) (by omega) (by omega)] at hk
                    exact hwf1.2.2.2.2.2.2.2.1 k hk,
                  fun s hs => by
                    rw [h5Oth 2 (by omega) (by omega) (by omega) (by omega)] at hs
                    rw [h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega),
                      h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega),
                      h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega),
                      h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                    exact hwf1.2.2.2.2.2.2.2.2.1 s hs,
                  fun h hh => by
                    rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega)] at hh
                    rw [h5Oth (256 + h) (by omega) (by omega) (by omega) (by omega),
                      h5Oth (512 + h) (by omega) (by omega) (by omega) (by omega),
                      h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                    exact hwf1.2.2.2.2.2.2.2.2.2.1 h hh,
                  fun t ht => by
                    rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega)] at ht
                    rw [h5Oth (768 + t) (by omega) (by omega) (by omega) (by omega),
                      h5Oth (1280 + t) (by omega) (by omega) (by omega) (by omega),
                      h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                    exact hwf1.2.2.2.2.2.2.2.2.2.2 t ht⟩
              have hext15 : Bv64Extends pkH1 pool pkM pkC pkH5 pool pkM pkC :=
                ⟨by rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
                  by rw [h5Oth 1 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
                  rfl, rfl, rfl,
                  by rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega)],
                  by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
                  fun h _ => ⟨h5Oth (256 + h) (by omega) (by omega) (by omega) (by omega),
                    h5Oth (512 + h) (by omega) (by omega) (by omega) (by omega)⟩,
                  fun t _ => ⟨h5Oth (768 + t) (by omega) (by omega) (by omega) (by omega),
                    h5Oth (1280 + t) (by omega) (by omega) (by omega) (by omega)⟩⟩
              have hext05 := bv64Extends_trans hext1 hext15
              have hideal5 : Bv64IdealSound pkH5 pool pkM pkC := by
                intro ctx hhyps
                have hhyps1 : ∀ h < (pkH1.getD 3 0#64).toNat,
                    bv64HypDen ctx pkH1 pool pkM pkC h = 0#64 := by
                  intro h hh
                  rw [← bv64Extends_hypDen hwf1 hpL hpL hpkML hpkML hpkCL hpkCL hext15 hwf5 hh ctx]
                  exact hhyps h (by
                      rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega)];
                      exact hh)
                have hb1 := hideal1 ctx hhyps1
                refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
                · rw [h5Oth 2 (by omega) (by omega) (by omega) (by omega)] at hs
                  rw [h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega)] at hid
                  rw [bv64Extends_stkDen hwf1 hpL hpL hpkML hpkML hpkCL hpkCL hext15 hwf5 hs
                    (h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega))
                    (h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega)) ctx]
                  exact hb1.1 s hs hid
                · rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega)] at ht
                  rw [bv64Extends_stepDen hwf1 hpL hpL hpkML hpkML hpkCL hpkCL hext15 hwf5 ht ctx]
                  exact hb1.2 t ht
              clear hsep hcExp hcbV hclV haidV httV hspV hpkM hpkC hpkH1 hpkH2 hpkH3 hpkH4 hpkH5
                htmIdx htmIdx0 htmIdxT htcIdxT hptrs
              refine wp_loop_inv (ts := [i64])
                (fun (e, ()) ml =>
                  ∃ (hdrL poolL tmL tcL tmpML tmpCL ixL ix2L : List (BitVec 64)),
                    (Bv64WorkMem work unit.toNat hdrL poolL tmL tcL tmpML tmpCL ixL ix2L ⋆ R) ml ∧
                    Bv64StateWf unit.toNat hdrL poolL tmL tcL ∧
                    Bv64IdealSound hdrL poolL tmL tcL ∧
                    Bv64Extends hdr pool tmon tcoef hdrL poolL tmL tcL ∧
                    hdrL.getD 2 0#64 = hdr.getD 2 0#64 ∧
                    hdrL.getD 4 0#64 = hdr.getD 4 0#64 ∧
                    (∀ s < (hdr.getD 2 0#64).toNat,
                      hdrL.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
                      hdrL.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
                      hdrL.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
                    (hdrL.getD 10 0#64).toNat + (hdrL.getD 11 0#64).toNat ≤
                      (hdrL.getD 1 0#64).toNat ∧
                    (hdrL.getD 12 0#64).toNat + (hdrL.getD 13 0#64).toNat ≤
                      (hdrL.getD 1 0#64).toNat ∧
                    (∀ ctx : Context (BitVec 64),
                      polyDenA ctx poolL (polySlice tmL tcL (hdrL.getD 10 0#64).toNat
                        (hdrL.getD 11 0#64).toNat) *
                      (polyDenA ctx poolL (polySlice tmL tcL (hdrL.getD 12 0#64).toNat
                        (hdrL.getD 13 0#64).toNat)) ^ e.toNat =
                      (bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ^
                        exp.toNat))
                (fun (e, ()) _ => e.toNat)
                (fun J hJ => ?_) (fun J (e, ()) ml hinv ih => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    have hg10 : pkH5.getD 10 0#64 = ttop := by
                      rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hg11 : pkH5.getD 11 0#64 = 1#64 := by
                      rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hg12 : pkH5.getD 12 0#64 = curB := by
                      rw [hpkH5', bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hg13 : pkH5.getD 13 0#64 = curL := by
                      rw [hpkH5', bv64_getD_set_self _ _ _ (by simp [hpkH1', hhL])]
                    have hcurBnd : curB.toNat + curL.toNat ≤ (hdr.getD 1 0#64).toNat := by
                      rw [hcbEq, hclEq]
                      exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
                    refine ⟨pkH5, pool, pkM, pkC, tmpMon, tmpCoef, ix, ix2, hwm5, hwf5, hideal5,
                      hext05,
                      by rw [h5Oth 2 (by omega) (by omega) (by omega) (by omega), hpkH1',
                          bv64_getD_set_ne _ _ _ _ (by omega)],
                      by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega), hpkH1',
                          bv64_getD_set_ne _ _ _ _ (by omega)],
                      fun s _ => ⟨by
                          rw [h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega),
                          hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                        by
                          rw [h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega),
                          hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)],
                        by
                          rw [h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega),
                          hpkH1', bv64_getD_set_ne _ _ _ _ (by omega)]⟩,
                      by rw [hg10, hg11, h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                         simpa using h1Bnd,
                      by rw [hg12, hg13, h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
                         have := hext1.2.1; omega,
                      fun ctx => ?_⟩
                    rw [hg10, hg11, hg12, hg13, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      honeDen ctx, BitVec.one_mul,
                      bv64Extends_polyDenA hwf hpL hpL htmL hpkML htcL hpkCL hext1 hwf1 hcurBnd ctx,
                      hcbEq, hclEq]
                    rfl
              · rcases hinv with ⟨hdrL, poolL, tmL, tcL, tmpML, tmpCL, ixL, ix2L, hwmL, hwfL,
                  hidealL, hextL, hspL, hnsL, hstkL, hrBndL, hcBndL, hdenL⟩
                sym =>
                  fstep
                  fstep
                  · -- loop body: e > 0
                    ftactic =>
                      have hePosL : 0 < e.toNat := by
                        change (0#64 : BitVec 64).toNat < e.toNat at hc; simpa using hc
                    fcall hStep using hwmL
                    rename_i r hdrL2 poolL2 tmL2 tcL2 tmpML2 tmpCL2 ixL2 ix2L2 memL2 hstepPost
                    fsteps_nogrp
                    · tactic =>
                        exact hQ 0#64 hdrL2 poolL2 tmL2 tcL2 tmpML2 tmpCL2 ixL2 ix2L2 memL2 hm
                          (fun h => absurd rfl h)
                    · tactic =>
                        have hshr : (e >>> (1 : Nat)).toNat = e.toNat / 2 := by
                          rw [BitVec.toNat_ushiftRight]; change e.toNat >>> 1 = e.toNat / 2
                          exact Nat.shiftRight_eq_div_pow e.toNat 1
                        rw [hshr]; omega
                    · tactic =>
                        obtain ⟨hwfL2, hidealL2, hextL2, hspL2, hnsL2, hstkL2, hrBndL2, hcBndL2,
                          hstepDen⟩ := hstepPost hc
                        have hshr : (e >>> (1 : Nat)).toNat = e.toNat / 2 := by
                          rw [BitVec.toNat_ushiftRight]; change e.toNat >>> 1 = e.toNat / 2
                          exact Nat.shiftRight_eq_div_pow e.toNat 1
                        refine ⟨hdrL2, poolL2, tmL2, tcL2, tmpML2, tmpCL2, ixL2, ix2L2, hm, hwfL2,
                          hidealL2, bv64Extends_trans hextL hextL2, hspL2.trans hspL,
                          hnsL2.trans hnsL,
                          fun s hs => by
                            have hsL : s < (hdrL.getD 2 0#64).toNat := by rw [hspL]; exact hs
                            exact ⟨(hstkL2 s hsL).1.trans (hstkL s hs).1,
                              (hstkL2 s hsL).2.1.trans (hstkL s hs).2.1,
                              (hstkL2 s hsL).2.2.trans (hstkL s hs).2.2⟩,
                          hrBndL2, hcBndL2, fun ctx => ?_⟩
                        rw [hshr, hstepDen ctx, hdenL ctx]
                  · -- loop exit: e == 0
                    ftactic =>
                      obtain ⟨hhLL, hpLL, htmLL, htcLL, htmpMLL, htmpCLL, hixLL, hix2LL, _, _,
                          hsepL⟩ := bv64WorkMem_to_sep hwmL
                      clear hwmL
                    fsteps_nogrp
                    tactic =>
                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ mF pk3 hpk3 _ _
                      have he0 : e.toNat = 0 := by
                        change ¬(0#64 : BitVec 64).toNat < e.toNat at hc; simp at hc; omega
                      have hpk1' : pk1 = hdrL.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                          (hdrL.getD 10 0#64) := by
                        rw [hpk1, hidxB, bv64_getElem_getD0 hdrL (by omega) rfl]
                      have hg11_pk1 : pk1[11]'(by rw [hpk1']; simp [hhLL]) =
                          hdrL.getD 11 0#64 := by
                        rw [bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hhLL]) rfl, hpk1',
                          bv64_getD_set_ne _ _ _ _ (by omega)]
                      have hpk3' : pk3 = ((hdrL.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                          (hdrL.getD 10 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1))
                          (hdrL.getD 11 0#64)).set (192 + ((hdr.getD 2 0#64).toNat - 1)) aid := by
                        rw [hpk3, hpk2, hidxL, hidxI, hg11_pk1, hpk1']
                      have hwmF : (Bv64WorkMem work unit.toNat pk3 poolL tmL tcL tmpML tmpCL ixL
                          ix2L ⋆ R) mF := bv64WorkMem_of_sep (by rw [hpk3']; simp [hhLL]) hpLL
                        htmLL htcLL htmpMLL htmpCLL hixLL hix2LL hu64 hu58 (by framecalc)
                      have hpost := bv64_op_pow_finish hhLL hpL hpLL htmL htcL htmLL htcLL
                        hwf hideal hwfL hidealL hextL hsp1 hspL hnsL hstkL hrBndL
                        (Or.inr ⟨haidEq, hexpPos⟩)
                        (fun ctx => by
                          have hd := hdenL ctx
                          rw [he0, Semiring.pow_zero, Semiring.mul_one] at hd; exact hd)
                        hpk3'
                      exact hQ 1#64 pk3 poolL tmL tcL tmpML tmpCL ixL ix2L mF hwmF
                        fun _ => hpost

end LeanQbe.T.Examples.GrindCheckers.CommRing
