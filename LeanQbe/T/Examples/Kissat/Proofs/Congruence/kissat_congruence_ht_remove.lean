/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_ht_remove
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness of `kissat_congruence_ht_remove`
(`Proofs.Congruence.kissat_congruence_ht_remove`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem bv64_and_sub_lt {x y : BitVec 64} (hy : 0 < y.toNat) :
    (x &&& (y - 1#64)).toNat < y.toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ y.toNat; omega))]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt hy Nat.zero_lt_one)

public theorem kissat_congruence_ht_remove_wp (Γ : Env) :
    ∀ a m Q X, congHtRemoveSpec a m Q X →
      Func.wp Γ kissat_congruence_ht_remove_body a m Q X := by
  rintro ⟨hp, ht_off, ht_sz, g, tag_arity, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hmx, hsc, hlen, har_le, hsz_pos, hht_bd, hm0, hQ⟩
  unfold dimacsBound at hmx hsc
  have htmpl := hlen .tmp_lits (by decide)
  have hscrl := hlen .scratch_buf (by decide)
  change vs.tmp_lits.length = h.max_vars.toNat at htmpl
  change vs.scratch_buf.length = h.scratch_cap.toNat at hscrl
  have har_mod : (tag_arity &&& 0xFFFFFFFF#64).toNat = tag_arity.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hm0_arr : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m0 := by
    have hm := hm0
    simp only [congHtRemoveArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp] at hm
    exact sep_cast hm (by ac_rfl)
  clear hm0
  dsimp only [Func.wp, kissat_congruence_ht_remove_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i64, i32])
          (fun (_hv, i, ()) mi => mi = m0 ∧ i.toNat ≤ (tag_arity &&& 0xFFFFFFFF#64).toNat)
          (fun (_, i, ()) _ => (tag_arity &&& 0xFFFFFFFF#64).toNat - i.toNat)
          (fun J1 hJ1 => by
            sym =>
              fsteps
              ftactic => exact ⟨rfl, Nat.zero_le _⟩)
          (fun J1 (hv, i, ()) mi ⟨hmi, hi_le⟩ ih1 => ?_)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep
          fstep
          · ftactic =>
              have hi_lt : i.toNat < (tag_arity &&& 0xFFFFFFFF#64).toNat := by wnf_omega
              have hi_tmp : (BitVec.setWidth 64 i).toNat < vs.tmp_lits.length := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide))]
                omega
              subst mi
              have hi1 : (i + 1 : BitVec 32).toNat = i.toNat + 1 := by bv_omega
              sym =>
                fsteps
                · ftactic => rw [hi1]; omega
                · ftactic => exact ⟨rfl, by rw [hi1]; omega⟩
          · ftactic =>
              have hslot0 : ((hv &&& (ht_sz - 1#64))).toNat < ht_sz.toNat :=
                bv64_and_sub_lt hsz_pos
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_break_group (rs := []) (brkTs := [i64, i64]) (lpTs := [i64, i64])
                    (fun _ mf => ∃ scr' : List (BitVec 32),
                      scr'.length = h.scratch_cap.toNat ∧
                      (∀ idx, idx < ht_off.toNat ∨ ht_off.toNat + ht_sz.toNat ≤ idx →
                        scr'[idx]? = vs.scratch_buf[idx]?) ∧
                      (∀ k < ht_sz.toNat,
                        scr'[ht_off.toNat + k]? = vs.scratch_buf[ht_off.toNat + k]? ∨
                        scr'[ht_off.toNat + k]? = some 0xFFFFFFFE#32) ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                        array (t := i32) h.scratch_buf scr' ⋆ R) mf)
                    (fun rem (slot, probes, ()) mp =>
                      slot.toNat < ht_sz.toNat ∧ probes.toNat ≤ ht_sz.toNat ∧
                      ht_sz.toNat - probes.toNat ≤ rem ∧
                      ∃ scr' : List (BitVec 32),
                        scr'.length = h.scratch_cap.toNat ∧
                        (∀ idx, idx < ht_off.toNat ∨ ht_off.toNat + ht_sz.toNat ≤ idx →
                          scr'[idx]? = vs.scratch_buf[idx]?) ∧
                        (∀ k < ht_sz.toNat,
                          scr'[ht_off.toNat + k]? = vs.scratch_buf[ht_off.toNat + k]? ∨
                          scr'[ht_off.toNat + k]? = some 0xFFFFFFFE#32) ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                          array (t := i32) h.scratch_buf scr' ⋆ R) mp)
                    ?_ ?_ ?_
                  · intro _ _ mf ⟨scr', hlen', hout, hin, hmf⟩
                    sym => fsteps; ftactic =>
                      refine hQ scr' mf hlen' hout hin ?_
                      have hmf' : (Eq (h.At hp) ⋆ ArrSet h congHtRemoveArrs
                          (vs.set .scratch_buf scr') ⋆ R) mf := by
                        simp only [congHtRemoveArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp]
                        exact sep_cast hmf (by ac_rfl)
                      exact hmf'
                  · intro Bp Lp rem ⟨slot, probes, ⟨⟩⟩ mp hBp hLp
                      ⟨hslot_lt, hpr_le, hrem, scr', hlen', hout, hin, hmp⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fstep
                      fstep
                      · ftactic =>
                          have hpr_lt : probes.toNat < ht_sz.toNat := by assumption
                          have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := by bv_omega
                          have hslot_nx :
                              (((slot + 1#64) &&& (ht_sz - 1#64))).toNat < ht_sz.toNat :=
                            bv64_and_sub_lt hsz_pos
                          have hidx_eq : (ht_off + slot).toNat = ht_off.toNat + slot.toNat := by
                            bv_omega
                          have hidx_scr : (ht_off + slot).toNat < scr'.length := by omega
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨scr', hlen', hout, hin, hmp⟩
                            · ftactic =>
                                rename_i _ pk hpk _ hmp'
                                subst pk
                                refine ⟨scr'.set (ht_off + slot).toNat 0xFFFFFFFE#32,
                                  by simp [hlen'],
                                  fun idx hidx => by
                                    rw [List.getElem?_set_ne (by omega)]; exact hout idx hidx,
                                  fun k hk => by
                                    by_cases hks : k = slot.toNat
                                    · subst hks; right
                                      rw [← hidx_eq, List.getElem?_set_self (by omega)]
                                    · rw [List.getElem?_set_ne (by omega)]; exact hin k hk,
                                  ?_⟩
                                rw [← hidx_eq] at hmp'
                                exact sep_cast hmp' (by ac_rfl)
                            · ftactic =>
                                exact hLp (ht_sz.toNat - (probes.toNat + 1))
                                  (((slot + 1#64) &&& (ht_sz - 1#64)), probes + 1#64, ()) mp
                                  (by omega)
                                  ⟨hslot_nx, by rw [hpr1]; omega, by rw [hpr1]; omega,
                                    scr', hlen', hout, hin, hmp⟩
                      · ftactic => exact hBp (slot, probes, ()) mp ⟨scr', hlen', hout, hin, hmp⟩
                  · intro _ L _ hL
                    sym =>
                      fsteps
                      ftactic =>
                        exact hL ht_sz.toNat ((hv &&& (ht_sz - 1#64)), 0#64, ()) mi
                          ⟨hslot0, Nat.zero_le _, Nat.le_refl _, vs.scratch_buf, hscrl,
                            fun _ _ => rfl, fun _ _ => Or.inl rfl, hmi ▸ hm0_arr⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
