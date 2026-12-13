/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_count_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness of `kissat_congruence_count_binaries`
(`Proofs.Congruence.kissat_congruence_count_binaries`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private abbrev CbMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (ws1 : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R

fc_unfold CbMem

private theorem cbMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆ R) m) :
    CbMem hp h vs vs.work_stk1 R m := by
  simpa only [CbMem, congCountBinsArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp,
    sep_assoc] using hm

private theorem cbMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ws1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CbMem hp h vs ws1 R m) :
    (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs (vs.set .work_stk1 ws1) ⋆ R) m := by
  have harr : ArrSet h congCountBinsArrs (vs.set .work_stk1 ws1) =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.work_stk1 ws1)) := by
    simp only [congCountBinsArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [CbMem, sep_assoc] using hm

public theorem kissat_congruence_count_binaries_wp (Γ : Env) :
    ∀ a m Q X, congCountBinsSpec a m Q X →
      Func.wp Γ kissat_congruence_count_binaries_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hwb, hlen, hwbd, hm0, hQ⟩
  have hmem0 := cbMem_of_arrSet hm0; clear hm0
  have hmx := hwb.max_vars_lt; have hwc := hwb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv_le := hwb.cur_vars_le
  have hwvec_len := hlen .watch_vec (by decide)
  have hwstk_len := hlen .watch_stk (by decide)
  have hws1_len := hlen .work_stk1 (by decide)
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwvec_len
  change vs.watch_stk.length = h.wcap.toNat at hwstk_len
  change vs.work_stk1.length = 2 * h.max_vars.toNat at hws1_len
  dsimp only [Func.wp, kissat_congruence_count_binaries_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) mi => ∃ ws1 : List (BitVec 32),
            i.toNat ≤ 2 * h.cur_vars.toNat ∧ ws1.length = 2 * h.max_vars.toNat ∧
            CbMem hp h vs ws1 R mi)
          (fun (i, ()) _ => 2 * h.cur_vars.toNat - i.toNat)
          (fun Ji hJi => by
            sym =>
              fsteps
              ftactic =>
                exact ⟨vs.work_stk1, Nat.zero_le _, hws1_len, hmem0⟩)
          (fun Ji (i, ()) mi ⟨ws1, hi_le, hws1l, hmi⟩ ihi => ?_)
        have hm_eq : (h.cur_vars <<< (OfNat.ofNat 1 : BitVec 64)).toNat =
            2 * h.cur_vars.toNat := by
          change (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
          rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep; fstep
          · ftactic =>
              have hi_lt : i.toNat < 2 * h.cur_vars.toNat := by wnf_omega
              sym =>
                fsteps
                · ftactic => bv_alg
                · ftactic =>
                    rename_i _ pk hpk _ hm'
                    subst pk
                    exact ⟨ws1.set i.toNat 0#32, by bv_alg, by simp [hws1l], by
                      simpa only [CbMem, sep_assoc] using hm'⟩
          · ftactic =>
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (fun (l, ()) ml => ∃ ws1_l : List (BitVec 32),
                        l.toNat ≤ 2 * h.cur_vars.toNat ∧ ws1_l.length = 2 * h.max_vars.toNat ∧
                        CbMem hp h vs ws1_l R ml)
                      (fun (l, ()) _ => 2 * h.cur_vars.toNat - l.toNat)
                      (fun Jl hJl => by
                        sym =>
                          fsteps
                          ftactic => exact ⟨ws1, Nat.zero_le _, hws1l, hmi⟩)
                      (fun Jl (l, ()) ml ⟨ws1_l, hl_le, hws1ll, hml⟩ ihl => ?_)
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fstep; fstep
                      · ftactic =>
                          have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by wnf_omega
                          have hwbd_l := hwbd l.toNat hl_lt
                          let offNat := vs.watch_vec[2 * l.toNat].toNat
                          let wszNat := vs.watch_vec[2 * l.toNat + 1].toNat
                          have hoff_eq : offNat = watchOff vs.watch_vec l.toNat := by
                            dsimp only [offNat]; unfold watchOff
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          have hwsz_eq : wszNat = watchSize vs.watch_vec l.toNat := by
                            dsimp only [wszNat]; unfold watchSize
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          have hoff_bd : offNat + wszNat ≤ h.wcap.toNat := by
                            rw [hoff_eq, hwsz_eq]; exact hwbd_l
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_loop_inv (ts := [i64, i32])
                                  (fun (p, _cnt, ()) mp =>
                                    offNat ≤ p.toNat ∧ p.toNat ≤ offNat + wszNat + 1 ∧
                                    CbMem hp h vs ws1_l R mp)
                                  (fun (p, _cnt, ()) _ => offNat + wszNat + 1 - p.toNat)
                                  (fun Jp hJp => by
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        refine ⟨?_, ?_, hml⟩
                                        · change offNat ≤
                                            (BitVec.setWidth 64 vs.watch_vec[2 * l.toNat]).toNat
                                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
                                            exact Nat.lt_of_lt_of_le
                                              (vs.watch_vec[2 * l.toNat]).isLt (by decide))]
                                          exact Nat.le_refl _
                                        · change (BitVec.setWidth 64
                                              vs.watch_vec[2 * l.toNat]).toNat ≤ _
                                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
                                            exact Nat.lt_of_lt_of_le
                                              (vs.watch_vec[2 * l.toNat]).isLt (by decide))]
                                          omega)
                                  (fun Jp (p, cnt, ()) mp ⟨hp_lo, hp_hi, hmp⟩ ihp => ?_)
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hp_lt : p.toNat < offNat + wszNat := by assumption
                                      refine wp_join_group (ts := [i64, i32])
                                        (fun (p', _cnt', ()) mp' => mp' = mp ∧
                                          p.toNat < p'.toNat ∧ p'.toNat ≤ offNat + wszNat + 1)
                                        (fun _ ⟨p', cnt', ⟨⟩⟩ mp' ⟨rfl, hp_gt, hp2⟩ => by
                                          sym =>
                                            fsteps
                                            · ftactic => omega
                                            · ftactic => exact ⟨by omega, hp2, hmp⟩)
                                        (fun Jw hJw => by
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact ⟨rfl, by bv_alg, by bv_alg⟩
                                            · ftactic => exact ⟨rfl, by bv_alg, by bv_alg⟩)
                                  · ftactic =>
                                      have hlx : (l ^^^ 1#64).toNat < 2 * h.cur_vars.toNat := by
                                        rw [BitVec.toNat_xor,
                                          show (1#64 : BitVec 64).toNat = 1 from rfl]
                                        change litNeg l.toNat < 2 * h.cur_vars.toNat
                                        rw [litNeg_eq]; split <;> omega
                                      sym =>
                                        fsteps
                                        · ftactic => bv_alg
                                        · ftactic =>
                                            rename_i _ pk hpk _ hm'
                                            subst pk
                                            exact ⟨ws1_l.set (l ^^^ 1#64).toNat cnt, by bv_alg,
                                              by simp [hws1ll],
                                              by simpa only [CbMem, sep_assoc] using hm'⟩
                      · ftactic =>
                          sym =>
                            fsteps
                            ftactic => exact hQ ws1_l ml hws1ll (cbMem_to_arrSet hml)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
