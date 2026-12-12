/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProofKit
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem mul_len_set {α : Type} {l : List α} {i n : Nat} {v : α}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem mul_hdr_lt {h : List (BitVec 64)} (hl : h.length = 2048) {i : Nat}
    (hi : i < 2048) : i < h.length :=
  hl ▸ hi

private theorem mul_sep_pull2_9 {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m) :
    (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem mul_sep_pull2_9_inv {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem mul_sep_assoc_l9 {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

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
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (ma : BitVec 64), (ca : BitVec 64),
    (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm,
     hmtop1, hmtopLe, hp0, hfit0, hbbnd, hmaV, hmV0, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  unfold Func.wp crp_bv64_mul_row_body
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize hmtopV : hdr[0]'(by omega) = mtop0 at *
      generalize httopV : hdr[1]'(by omega) = ttop at *
      generalize hcntV : hdr[14]'(by omega) = cnt0 at *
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
      have hptrs := bv64PtrsEq_mk hpP.symm hpTM.symm hpTC.symm hpTmpM.symm hpTmpC.symm
        hpIx.symm hpIx2.symm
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
        (fun J hJ => ?_)
        (fun J ((mtop : BitVec 64), (cnt : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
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
              have hbjLt : bbase.toNat + j.toNat < ttop.toNat + cnt0.toNat := by
                rw [← httopEq] at hbbnd; omega
              have hsrcC : tc1[bbase.toNat + j.toNat]'(by omega) =
                  tcoef.getD (bbase.toNat + j.toNat) 0#64 :=
                getElem_of_take_eq htc1Pref rfl hbjLt (by omega) (by omega)
              have hsrcM : tm1[bbase.toNat + j.toNat]'(by omega) =
                  tmon.getD (bbase.toNat + j.toNat) 0#64 :=
                getElem_of_take_eq htm1Pref rfl hbjLt (by omega) (by omega)
            fsteps_nogrp
            · tactic => exact bv64_dec_measure hjlt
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
                  (bv64WorkMem_of_ptrs hptrs hhL hp1L htm1L htc1L htmpML htmpCL hixL hix2L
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
                    (tm1[bbase.toNat + j.toNat]'(by omega)).toNat := by
                  rw [hsrcM]
                  exact (monValid_prefix hp1Pref hmLe (by omega) hmbV0).1
                have hmcapLe : (2 * unit).toNat ≤ pool1.length := by
                  rw [hmcapEq, hp1L]; exact Nat.le_refl _
                have hmtopLeC : mtop.toNat ≤ (2 * unit).toNat := by rw [hmcapEq]; omega
                have hsepM : (array64 pP pool1 ⋆ (array64 work hdr ⋆ array64 pTM tm1 ⋆
                    array64 pTC tc1 ⋆ array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆
                    array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R)) ml := mul_sep_pull2_9 hml
              fcall hMonMul using hsepM
              rename_i nm pool2 mem2 hp2L hp2Pref hnmPost
              fsteps
              · tactic =>
                  exact hQ 0#64 hdr pool2 tm1 tc1 mem2
                    (bv64WorkMem_of_ptrs hptrs hhL (hp2L.trans hp1L) htm1L htc1L htmpML htmpCL
                      hixL hix2L hu64 hu58 (mul_sep_pull2_9_inv hm)) (fun h => absurd rfl h)
              · tactic => exact bv64_dec_measure hjlt
              · tactic =>
                  rename_i _ pk1 hpk1 _ _ m3 pk2 hpk2 _ hm3
                  obtain ⟨hnmGt, hnmLe, hnmV, hmonMulDen⟩ := hnmPost hc
                  have hp2L' : pool2.length = 2 * unit.toNat := hp2L.trans hp1L
                  have hpk1' : pk1 = tm1.set (ttop.toNat + cnt.toNat) mtop := hpk1
                  have hpk2' : pk2 = tc1.set (ttop.toNat + cnt.toNat)
                      (ca * tc1[bbase.toNat + j.toNat]'(by omega)) := hpk2
                  have hcnt1 : (cnt + 1).toNat = cnt.toNat + 1 := bv64_add1_toNat cnt (by omega)
                  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                  have hp2p0 : pool2.take mtop0.toNat = pool.take mtop0.toNat :=
                    take_prefix_trans hmLe hp1Pref hp2Pref
                  have hnmU : nm.toNat ≤ 2 * unit.toNat := by rw [hmcapEq] at hnmLe; exact hnmLe
                  refine ⟨pool2, pk1, pk2, hp2L', hpk1' ▸ mul_len_set htm1L,
                    hpk2' ▸ mul_len_set htc1L, mul_sep_pull2_9_inv hm3, by omega, by omega,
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
            fsteps
            tactic =>
              rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
              have hjeq : j.toNat = blen.toNat := by omega
              rw [hjeq] at hden1
              have hpk2' : pk2 = (hdr.set 0 mtop).set 14 cnt := by rw [hpk2, hpk1]
              have hpk2L : pk2.length = 2048 := hpk2' ▸ mul_len_set (mul_len_set hhL)
              have hwm2 : (Bv64WorkMem work unit.toNat pk2 pool1 tm1 tc1 tmpMon tmpCoef ix ix2 ⋆
                  R) m2 :=
                bv64WorkMem_of_ptrs hptrs hpk2L hp1L htm1L htc1L
                  htmpML htmpCL hixL hix2L hu64 hu58 (mul_sep_assoc_l9 hm2)
              refine hQ 1#64 pk2 pool1 tm1 tc1 m2 hwm2 fun _ => ?_
              have hg0 : pk2.getD 0 0#64 = mtop := by
                rw [hpk2', bv64_getD_set_ne _ _ _ _ (by decide),
                  bv64_getD_set_self _ _ _ (mul_hdr_lt hhL (by decide))]
              have hg14 : pk2.getD 14 0#64 = cnt := by
                rw [hpk2', bv64_getD_set_self _ _ _ (mul_len_set hhL ▸ (by decide : 14 < 2048))]
              refine ⟨fun u hu0 hu14 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hpk2', bv64_getD_set_ne _ _ _ _ (Ne.symm hu14),
                  bv64_getD_set_ne _ _ _ _ (Ne.symm hu0)]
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
  subst hhdr'
  obtain ⟨hg0', _, hg1, hg5, hg6, hg2, hg3, hg4, hg10_13, hgStk, hgHyp, hgStp⟩ :=
    hdr_set3_mulSlices_slots (hdr := hdr) (v1 := ttop + k) (v2 := ttop) (v3 := k) hh2L
      (fun u h0 _ _ _ h14 h15 => (hh2Oth u h14 h15).trans (hh1Oth u h0 h14))
  have hg0 : (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k).getD 0 0#64 = hdr1.getD 0 0#64 :=
    hg0'.trans (hh2Oth 0 (by decide) (by decide))
  have httk : (ttop + k).toNat = ttop.toNat + k.toNat := bv64_add_toNat ttop k (by omega)
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat := htm2Pref.trans htm1Pref
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat := htc2Pref.trans htc1Pref
  have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hp1Pref (by exact hwf.1) (by omega) (by omega)]; exact hwf.2.2.1
  have hwf' : Bv64StateWf unit (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k) pool1 tm2 tc2 := by
    refine ⟨by rw [hg0]; have := hwf.1; omega, by rw [hg0]; exact hmU, hp1_0,
      by rw [hg1, httk]; omega, by rw [hg2]; exact hwf.2.2.2.2.1,
      by rw [hg3]; exact hwf.2.2.2.2.2.1, by rw [hg4]; exact hwf.2.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hg0]; rw [hg1, httk] at hu
      by_cases hlt : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htm2Pref hlt (by omega) (by omega)]
        exact hmV1 u (by omega)
      · have hsub : u - ttop.toNat < k.toNat := by omega
        have heq : ttop.toNat + (u - ttop.toNat) = u := by omega
        rw [← heq]; exact hmV2 (u - ttop.toNat) hsub
    · intro s hs
      rw [hg2] at hs
      have hspLe := hwf.2.2.2.2.1
      obtain ⟨hs1, hs2, hs3⟩ := hgStk s (by omega)
      rw [hs1, hs2, hs3, hg1, httk]
      have hss := hwf.2.2.2.2.2.2.2.2.1 s hs
      exact ⟨by rw [← httEq] at hss; omega, hss.2⟩
    · intro h hh
      rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [h1, h2, hg1, httk]
      have hhh := hwf.2.2.2.2.2.2.2.2.2.1 h hh; rw [← httEq] at hhh; omega
    · intro t ht
      rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [t1, t2, hg1, httk]
      have htt := hwf.2.2.2.2.2.2.2.2.2.2 t ht; rw [← httEq] at htt; omega
  have hext : Bv64Extends hdr pool tmon tcoef (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k)
      pool1 tm2 tc2 :=
    ⟨by rw [hg0]; exact hmLe, by rw [hg1, httk, ← httEq]; omega, hp1Pref,
      by rw [← httEq]; exact htm2p, by rw [← httEq]; exact htc2p,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hideal' : Bv64IdealSound (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k) pool1 tm2 tc2 := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hbase := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs
      have hspLe := hwf.2.2.2.2.1
      obtain ⟨hs1, hs2, hs3⟩ := hgStk s (by omega)
      rw [hs3] at hid
      rw [bv64Extends_stkDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' hs hs1 hs2 ctx]
      exact hbase.1 s hs hid
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' ht ctx]
      exact hbase.2 t ht
  refine ⟨hwf', hideal', hext, hg2, hg4,
    fun s hs => hgStk s (Nat.lt_of_lt_of_le hs hwf.2.2.2.2.1), hg10_13,
    by rw [hg5, hg6, hg1, httk]; exact Nat.le_refl _, fun ctx => ?_⟩
  rw [hg5, hg6, hcombDen ctx, hden1 ctx]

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
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (abase : BitVec 64), (alen : BitVec 64),
    (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, habnd, hbbnd, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  unfold Func.wp crp_bv64_mul_slices_body
  dsimp only
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [])
        (fun () ml => ml = mem ∧ (alen = 0#64 ∨ blen = 0#64))
        (fun _ () ml ⟨rfl, h0⟩ => ?_) (fun J0 hJ0 => ?_)
      · sym =>
          fsteps
          tactic =>
            rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
            have httEq : hdr[1]'(mul_hdr_lt hhL (by decide)) = hdr.getD 1 0#64 :=
              bv64_getElem_getD0 hdr (mul_hdr_lt hhL (by decide)) rfl
            have hpk2' : pk2 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64 := by
              rw [hpk2, hpk1, httEq]
            have hwm2 : (Bv64WorkMem work unit.toNat pk2 pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
                R) m2 :=
              bv64WorkMem_of_sep (hpk2' ▸ mul_len_set (mul_len_set hhL)) hpL htmL htcL htmpML
                htmpCL hixL hix2L hu64 hu58 (by
                  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon,
                    bv64PtrTmpCoef, bv64PtrIx, bv64PtrIx2]
                  exact mul_sep_assoc_l9 hm2)
            have hp := bv64RpnKit.mul_slices_zero_post
              (st := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩)
              (abase := abase) (bbase := bbase) hhL
              ⟨hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58⟩
              hwf ((bv64RpnKit_ideal_iff _ _).mpr hideal) h0 hpk2'
            exact hQ 1#64 pk2 pool tmon tcoef tmpMon tmpCoef ix ix2 m2 hwm2 fun _ =>
              ⟨hp.1, (bv64RpnKit_ideal_iff _ _).mp hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
                fun ctx => hp.2.2.2.2.2.2.2.2 ⟨⟩ ctx⟩
      · sym =>
          fsteps_nogrp
          · tactic => exact ⟨rfl, Or.inl hc⟩
          · tactic => exact ⟨rfl, Or.inr hc⟩
          · -- both nonzero: work[14] = 0, loop i < alen calling mul_row, then combine
            tactic =>
              rename_i m0 pk0 hpk0 _ hm0
              generalize httV : hdr[1]'(by omega) = ttop at *
              have httEq : ttop = hdr.getD 1 0#64 :=
                httV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hpk0' : pk0 = hdr.set 14 0#64 := by rw [hpk0]
              have hpk0L : pk0.length = 2048 := hpk0' ▸ mul_len_set hhL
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
              have hptrs := bv64PtrsEq_mk hpP.symm hpTM.symm hpTC.symm hpTmpM.symm hpTmpC.symm
                hpIx.symm hpIx2.symm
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
                (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hinv ih => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    have hwm0 : (Bv64WorkMem work unit.toNat pk0 pool tmon tcoef tmpMon tmpCoef ix
                        ix2 ⋆ R) m0 := bv64WorkMem_of_ptrs hptrs hpk0L hpL htmL htcL htmpML htmpCL
                      hixL hix2L hu64 hu58 (mul_sep_assoc_l9 hm0)
                    have hg0 : pk0.getD 0 0#64 = hdr.getD 0 0#64 := by
                      rw [hpk0', bv64_getD_set_ne _ _ _ _ (by decide)]
                    have hg14 : pk0.getD 14 0#64 = 0#64 := by
                      rw [hpk0', bv64_getD_set_self _ _ _ (mul_hdr_lt hhL (by decide))]
                    refine ⟨pk0, pool, tmon, tcoef, hwm0, Nat.zero_le _,
                      fun u _ h14 => by rw [hpk0', bv64_getD_set_ne _ _ _ _ (Ne.symm h14)],
                      by rw [hg0]; exact Nat.le_refl _, by rw [hg0]; exact hwf.2.1, rfl,
                      by rw [hg14, httEq]; simpa using hwf.2.2.2.1, rfl, rfl,
                      fun k hk => by
                        rw [hg0]; rw [hg14, httEq] at hk
                        exact hwf.2.2.2.2.2.2.2.1 k (by simpa using hk),
                      fun ctx => by rw [hg14]; simp [polySlice_zero, polyDenA]⟩
              · rcases hinv with ⟨hdr1, pool1, tm1, tc1, hwm1, hile, hh1Oth, hmLe, hmU, hp1Pref,
                  hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
                obtain ⟨hh1L, hp1L, htm1L, htc1L, _, _, _, _, _, _, hsep1⟩ :=
                  bv64WorkMem_to_ptrs hptrs hwm1
                clear hwm1 hJ0 hpk0' hpk0L hm0
                sym =>
                  fstep
                  fstep
                  · -- loop body: i < alen
                    ftactic =>
                      clear hComb hideal
                      have hwm1 : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef
                          ix ix2 ⋆ R) ml :=
                        bv64WorkMem_of_ptrs hptrs hh1L hp1L htm1L htc1L htmpML htmpCL hixL hix2L
                          hu64 hu58 hsep1
                      have hilt : i.toNat < alen.toNat := hc
                      have haiLt : abase.toNat + i.toNat < ttop.toNat := by
                        rw [← httEq] at habnd; omega
                      have hsrcM : tm1[abase.toNat + i.toNat]'(by omega) =
                          tmon.getD (abase.toNat + i.toNat) 0#64 :=
                        getElem_of_take_eq htm1Pref rfl haiLt (by omega) (by omega)
                      have hsrcC : tc1[abase.toNat + i.toNat]'(by omega) =
                          tcoef.getD (abase.toNat + i.toNat) 0#64 :=
                        getElem_of_take_eq htc1Pref rfl haiLt (by omega) (by omega)
                      have hm1Ge1 : 1 ≤ (hdr1.getD 0 0#64).toNat := by have := hwf.1; omega
                      have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
                        rw [list_getD_prefix 0#64 hp1Pref (by exact hwf.1) (by omega) (by omega)]
                        exact hwf.2.2.1
                      have hh1_1 : hdr1.getD 1 0#64 = ttop := by
                        rw [hh1Oth 1 (by decide) (by decide), httEq]
                      have hmaV1 : MonValid pool1 (hdr1.getD 0 0#64).toNat
                          (tm1[abase.toNat + i.toNat]'(by omega)).toNat := by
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
                    fsteps
                    fcall hRow using hwm1
                    rename_i r hdr2 pool2 tm2 tc2 mem2 hrowPost
                    fsteps
                    · tactic =>
                        exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpMon tmpCoef ix ix2 mem2 hm
                          (fun h => absurd rfl h)
                    · tactic => exact bv64_dec_measure hilt
                    · tactic =>
                        obtain ⟨hh2Oth, hm2Le, hm2U, hp2Pref, _, hfit2, htm2Pref, htc2Pref,
                          hmV2, hrowDen⟩ := hrowPost hc
                        have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                        have hp2p0 : pool2.take (hdr.getD 0 0#64).toNat =
                            pool.take (hdr.getD 0 0#64).toNat :=
                          take_prefix_trans hmLe hp1Pref hp2Pref
                        have htm2p0 : tm2.take ttop.toNat = tmon.take ttop.toNat :=
                          take_prefix_trans (Nat.le_add_right _ _) htm1Pref
                            (by rw [hh1_1] at htm2Pref; exact htm2Pref)
                        have htc2p0 : tc2.take ttop.toNat = tcoef.take ttop.toNat :=
                          take_prefix_trans (Nat.le_add_right _ _) htc1Pref
                            (by rw [hh1_1] at htc2Pref; exact htc2Pref)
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
                        bv64WorkMem_of_ptrs hptrs hh1L hp1L htm1L htc1L htmpML htmpCL hixL hix2L
                          hu64 hu58 hsep1
                      generalize hcntV : hdr1[14]'(by omega) = cnt at *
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
                          hsep3⟩ := bv64WorkMem_to_ptrs hptrs hm
                      clear hwm1 hsep1 hm
                    fsteps
                    tactic =>
                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m4 pk3 hpk3 _ hm4
                      have hpk3' : pk3 = ((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k := by
                        rw [hpk3, hpk2, hpk1]
                      have hpk3L : pk3.length = 2048 :=
                        hpk3' ▸ mul_len_set (mul_len_set (mul_len_set hh2L))
                      have hwm4 : (Bv64WorkMem work unit.toNat pk3 pool1 tm2 tc2 tmpMon2 tmpCoef2
                          ix2_1 ix2_2 ⋆ R) m4 :=
                        bv64WorkMem_of_ptrs hptrs hpk3L hp1L htm2L htc2L
                          htmpM2L htmpC2L hix21L hix22L hu64 hu58 (mul_sep_assoc_l9 hm4)
                      have hpost := bv64_mul_slices_post hhL hpL hp1L htmL htcL htm1L htc1L htm2L
                        htc2L hwf hideal httEq hmLe hmU hp1Pref hfitC hkLe hh1Oth hh2Oth hh2L
                        htm1Pref htc1Pref htm2Pref htc2Pref (by rw [hcntEq]; exact hmV1) hmV2
                        (by rw [hcntEq]; exact hden1) hcombDen hpk3' hu58
                      exact hQ 1#64 pk3 pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 m4 hwm4
                        fun _ => hpost

/-! ## 3. `crp_bv64_pow_step_wp` & `crp_bv64_op_pow_wp` -/

/-- `crp_bv64_pow_step` satisfies `bv64PowStepSpec`. -/
public theorem crp_bv64_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec) :
    ∀ xs m Q X, bv64PowStepSpec xs m Q X → Func.wp Γ crp_bv64_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine bv64RpnKit.pow_step_wp Γ (bv64_has_mulSlices hMul) (work, unit, e, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, R, hm, hwf,
      (bv64RpnKit_ideal_iff _ _).mpr hideal, hePos, hrBnd, hcBnd,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', h2, h4, hstk, hr', hc',
    fun ctx => hden ⟨⟩ ctx⟩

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

/-- `crp_bv64_op_pow` satisfies `bv64OpPowSpec`. -/
public theorem crp_bv64_op_pow_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_pow_step" bv64PowStepSpec) :
    ∀ xs m Q X, bv64OpPowSpec xs m Q X → Func.wp Γ crp_bv64_op_pow_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (exp : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe0 : (hdr[2]'(mul_hdr_lt hhL (by decide))).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr (mul_hdr_lt hhL (by decide)) rfl]; exact hwf.2.2.2.2.1
  generalize htmArr : array64 (work + 2048 * 8 + 2 * unit * 8) tmon = arrTM at hsep
  unfold Func.wp crp_bv64_op_pow_body
  dsimp only
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic =>
        exact hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp
        have hcFit := hc
        have hspEq0 : hdr[2]'(mul_hdr_lt hhL (by decide)) = hdr.getD 2 0#64 :=
          bv64_getElem_getD0 hdr (mul_hdr_lt hhL (by decide)) rfl
        have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
          rw [hspEq0] at hcSp; change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp
          exact Nat.le_of_not_lt hcSp
        have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
        have h63_0 : (hdr[2]'(mul_hdr_lt hhL (by decide))).toNat + 63 =
            64 + ((hdr.getD 2 0#64).toNat - 1) := by rw [hspEq0]; omega
        have h127_0 : (hdr[2]'(mul_hdr_lt hhL (by decide))).toNat + 127 =
            128 + ((hdr.getD 2 0#64).toNat - 1) := by rw [hspEq0]; omega
        have h191_0 : (hdr[2]'(mul_hdr_lt hhL (by decide))).toNat + 191 =
            192 + ((hdr.getD 2 0#64).toNat - 1) := by rw [hspEq0]; omega
        have httEq0 : hdr[1]'(mul_hdr_lt hhL (by decide)) = hdr.getD 1 0#64 :=
          bv64_getElem_getD0 hdr (mul_hdr_lt hhL (by decide)) rfl
        have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
          rw [httEq0] at hcFit; change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcFit
          exact Nat.lt_of_not_le hcFit
        generalize httV : hdr[1]'(mul_hdr_lt hhL (by decide)) = ttop at httEq0 ⊢
        have httLtT : ttop.toNat < tmon.length := by rw [httEq0, htmL]; exact httLt
        have httLtC : ttop.toNat < tcoef.length := by rw [httEq0, htcL]; exact httLt
        rw [← htmArr] at hsep; clear htmArr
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
        have hptrs := bv64PtrsEq_mk hpP.symm hpTM.symm hpTC.symm hpTmpM.symm hpTmpC.symm
          hpIx.symm hpIx2.symm
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm
        sym =>
          fsteps
          · -- exp == 0
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ m4 pkH4 hpkH4 _ hm4
              have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by rw [hpkM, httEq0]
              have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat 1#64 := by rw [hpkC, httEq0]
              have hpkH1' : pkH1 = hdr.set 1 (hdr.getD 1 0#64 + 1#64) := by rw [hpkH1, httEq0]
              have hpkH4' : pkH4 = ((pkH1.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                  (hdr.getD 1 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
                  (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
                rw [hpkH4, hpkH3, hpkH2, h63_0, h127_0, h191_0, httEq0]
              have hpkH4L : pkH4.length = 2048 := hpkH4' ▸
                mul_len_set (mul_len_set (mul_len_set (hpkH1' ▸ mul_len_set hhL)))
              have hpkML : pkM.length = unit.toNat := hpkM' ▸ mul_len_set htmL
              have hpkCL : pkC.length = unit.toNat := hpkC' ▸ mul_len_set htcL
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                bv64_op_pow_init_one hhL hpL htmL htcL hwf hideal rfl httLt hu58 hpkM' hpkC' hpkH1'
              have hwm4 : (Bv64WorkMem work unit.toNat pkH4 pool pkM pkC tmpMon tmpCoef ix ix2 ⋆
                  R) m4 :=
                bv64WorkMem_of_ptrs hptrs hpkH4L hpL hpkML hpkCL
                  htmpML htmpCL hixL hix2L hu64 hu58 (mul_sep_assoc_l9 hm4)
              have hexp0 : exp.toNat = 0 := by rw [hc]; rfl
              have hpost := bv64RpnKit.op_pow_exp0_finish
                (st0 := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩)
                (st1 := ⟨pool, pkM, pkC, tmpMon, tmpCoef, ix, ix2⟩) hhL
                ⟨hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58⟩
                ⟨hpL, hpkML, hpkCL, htmpML, htmpCL, hixL, hix2L, hu64, hu58⟩
                hwf ((bv64RpnKit_ideal_iff _ _).mpr hideal)
                hwf1 ((bv64RpnKit_ideal_iff _ _).mpr hideal1)
                hext1 hsp1 hexp0 h1Bnd (fun _ ctx => honeDen ctx) hpkH1' hpkH4'
              exact hQ 1#64 pkH4 pool pkM pkC tmpMon tmpCoef ix ix2 m4 hwm4 fun _ =>
                ⟨hpost.1, hpost.2.1, (bv64RpnKit_ideal_iff _ _).mp hpost.2.2.1, hpost.2.2.2.1,
                  hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
                  fun ctx => hpost.2.2.2.2.2.2.2 ⟨⟩ ctx⟩
          · -- exp > 0: delegate loop + exit to `bv64RpnKit.op_pow_loop_wp`
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ m5 pkH5 hpkH5 _ hm5
              have hexpPos : 0 < exp.toNat :=
                Nat.pos_of_ne_zero fun hz => hc (BitVec.eq_of_toNat_eq hz)
              generalize hcbV : hdr[(hdr[2]'(by omega)).toNat + 63]'(by omega) = curB at ⊢
              generalize hclV : hdr[(hdr[2]'(by omega)).toNat + 127]'(by omega) = curL at ⊢
              generalize haidV : hdr[(hdr[2]'(by omega)).toNat + 191]'(by omega) = aid at ⊢
              generalize hspV : hdr[2]'(mul_hdr_lt hhL (by decide)) = sp at ⊢
              have hspEq : sp = hdr.getD 2 0#64 := hspV.symm.trans hspEq0
              have hcbEq : curB = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hcbV.symm.trans (bv64_getElem_getD0 hdr (by omega) h63_0)
              have hclEq : curL = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hclV.symm.trans (bv64_getElem_getD0 hdr (by omega) h127_0)
              have haidEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                haidV.symm.trans (bv64_getElem_getD0 hdr (by omega) h191_0)
              have hpkH5' : pkH5 = (((pkH1.set 10 ttop).set 11 1#64).set 12 curB).set 13 curL := by
                rw [hpkH5, hpkH4, hpkH3, hpkH2, hcbV, hclV]
              have hpkH5L : pkH5.length = 2048 := hpkH5' ▸ mul_len_set (mul_len_set
                (mul_len_set (mul_len_set (hpkH1 ▸ mul_len_set hhL))))
              have hpkML : pkM.length = unit.toNat := hpkM ▸ mul_len_set htmL
              have hpkCL : pkC.length = unit.toNat := hpkC ▸ mul_len_set htcL
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                bv64_op_pow_init_one hhL hpL htmL htcL hwf hideal httEq0
                  (by rw [httEq0]; exact httLt) hu58 hpkM hpkC hpkH1
              have hwm5 : (Bv64WorkMem work unit.toNat pkH5 pool pkM pkC tmpMon tmpCoef ix ix2 ⋆ R)
                  m5 := bv64WorkMem_of_ptrs hptrs hpkH5L hpL hpkML hpkCL htmpML htmpCL hixL hix2L
                hu64 hu58 (mul_sep_assoc_l9 hm5)
              exact bv64RpnKit.op_pow_loop_wp "crp_bv64_pow_step" Γ (bv64_has_powStep hStep)
                work unit exp ttop curB curL aid sp hdr pkH1 pkH5
                ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩
                ⟨pool, pkM, pkC, tmpMon, tmpCoef, ix, ix2⟩ R m5 Q X
                hhL ⟨hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58⟩
                hwf ((bv64RpnKit_ideal_iff _ _).mpr hideal) hwm5
                hwf1 ((bv64RpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 hexpPos
                hspEq httEq0 hcbEq hclEq haidEq h1Bnd (fun _ ctx => honeDen ctx) hpkH1 hpkH5'
                fun r hdr' st' m' hm' hpost =>
                  hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2
                    m' hm' fun hr =>
                      let hp := hpost hr
                      ⟨hp.1, hp.2.1, (bv64RpnKit_ideal_iff _ _).mp hp.2.2.1, hp.2.2.2.1,
                        hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
                        fun ctx => hp.2.2.2.2.2.2.2 ⟨⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
