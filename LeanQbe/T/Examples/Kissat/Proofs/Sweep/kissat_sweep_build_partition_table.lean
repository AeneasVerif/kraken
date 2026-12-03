/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_build_partition_table
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array

/-!
# Soundness of `kissat_sweep_build_partition_table` (`Proofs.Sweep`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private abbrev buildPhtHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (scr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
  array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i64) h.sim_sig vs.sim_sig ⋆
  array (t := i32) h.scratch_buf scr ⋆ R

private theorem buildPhtHeap_eq (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (scr : List (BitVec 32)) (R : Mem 64 → Prop) :
    buildPhtHeap h hp vs scr R =
      (Eq (h.At hp) ⋆ ArrSet h sweepBuildPhtArrs { vs with scratch_buf := scr } ⋆ R) := by
  simp only [buildPhtHeap, sweepBuildPhtArrs, ArrSet, ArrSet.sepL, arrAtom,
    array64_eq_array, sep_assoc, sep_emp, List.map]

public theorem kissat_sweep_build_partition_table_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X,
      sweepBuildPhtSpec args m Q X →
      Func.wp Γ kissat_sweep_build_partition_table_body args m Q X := by
  rintro ⟨hp, nv, smask, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv_lt, hcap_lt, hcur_le, hlens, hmaxv_pos, hnv_lv, hnv_mv,
      hcone, hm, hpost⟩
  rw [← buildPhtHeap_eq] at hm
  dsimp only [buildPhtHeap] at hm
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlens .values (by decide)
  have hw1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlens .work_stk1 (by decide)
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlens .sim_sig (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hle8k : kittenMaxVars h.scratch_cap.toNat ≤ 8192 :=
    swp_kittenMaxVars_le h.scratch_cap.toNat
  have hge_scr : kittenMinScr ≤ h.scratch_cap.toNat :=
    swp_kittenMaxVars_minScr (Nat.ne_of_gt hmaxv_pos)
  have hmv_ne0 : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    intro hz
    have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_zero,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    exact Nat.ne_of_gt hmaxv_pos ht
  have hlay := swp_layout_of_mv_ne hcap_lt hmv_ne0
  rcases hlay with ⟨_, hL_valid, hL_maxV, hL_scrLen, hL_ge512, hL_le8k, hL_phtLt, hL_k6⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 =
      BitVec.ofNat 32 L.maxV := by
    apply BitVec.eq_of_toNat_eq
    have hL_eq : L.maxV = kittenMaxVars h.scratch_cap.toNat := hL_maxV
    rw [hL_eq]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hpht_merged_eq :
      h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + BitVec.setWidth 32 (BitVec.ofNat 64
        (kittenMaxVars h.scratch_cap.toNat))) * (4 : BitVec 64) =
      h.scratch_buf + BitVec.ofNat 64 (4 * L.phtMerged) := by
    have hL_le : L.maxV ≤ 8192 := hL_le8k
    rw [hmv_eq]
    congr 1
    apply BitVec.eq_of_toNat_eq
    unfold KittenLayout.phtMerged
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add,
      show ((1280 : BitVec 32)).toNat = 1280 by decide,
      show ((4 : BitVec 64)).toNat = 4 by decide]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold Func.wp kissat_sweep_build_partition_table_body
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMaxV (h.scratch_cap, ()) m _ _ ?_)
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          let Inv1 := fun (st : BitVec 32 × List (BitVec 32)) (ml : Mem 64) =>
            st.1.toNat ≤ swpPhtSz ∧ st.2.length = h.scratch_cap.toNat ∧
            (∀ idx < h.scratch_cap.toNat, idx < swpPhtHead ∨ swpPhtNext ≤ idx →
              st.2[idx]? = vs.scratch_buf[idx]?) ∧
            SwpPhtHeadInit st.1.toNat st.2 ∧
            buildPhtHeap h hp vs st.2 R ml
          refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
            (fun st => st.1) (fun st => swpPhtSz - st.1.toNat) Inv1 ?_ ?_
          · intro _ hL1
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hL1 (0#32, vs.scratch_buf) m
                  ⟨Nat.zero_le _, hscr_len, fun _ _ _ => rfl, swp_pht_init_zero vs.scratch_buf, hm⟩
          · rintro L1 ⟨b, scr⟩ ml ⟨hb_le, hlen_l, hfr_l, hinit_l, hm_l⟩ hL1
            rw [Blocks.get_here]; dsimp only
            dsimp only [Inv1] at hb_le hlen_l hfr_l hinit_l hm_l hL1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m1 scr1 hscr1 hlen1 hm1
                  have hb_lt : b.toNat < swpPhtSz := by
                    unfold swpPhtSz
                    exact (by assumption : b.toNat < BitVec.toNat 1024#32)
                  have hb1 : (b + 1#32).toNat = b.toNat + 1 :=
                    swp_bv32_add1_toNat (by unfold swpPhtSz at hb_lt; omega)
                  have hidx_eq : (256#32 + b).toNat = swpPhtHead + b.toNat := by
                    unfold swpPhtHead
                    rw [BitVec.toNat_add, show (256#32).toNat = 256 by decide,
                      Nat.mod_eq_of_lt (by unfold swpPhtSz at hb_lt; omega)]
                  have hscr1' : scr1 = scr.set (swpPhtHead + b.toNat) 0xFFFFFFFF#32 := by
                    unfold swpPhtHead; exact hscr1
                  refine hL1 (b + 1#32, scr1) m1 (by
                      dsimp only; rw [hb1]; unfold swpPhtSz at hb_lt ⊢; omega)
                    ⟨by rw [hb1]; unfold swpPhtSz at hb_lt ⊢; omega,
                     by rw [hlen1, hlen_l], ?_, ?_, ?_⟩
                  · intro idx hidx hcond
                    rw [hscr1', List.getElem?_set_ne]
                    · exact hfr_l idx hidx hcond
                    · unfold swpPhtHead at hcond ⊢
                      unfold swpPhtNext at hcond
                      unfold swpPhtSz at hb_lt
                      omega
                  · rw [hb1, hscr1']
                    exact swp_pht_init_step hb_lt hlen_l (by
                      unfold swpPhtHead swpPhtSz
                      have hkb := hL_k6; unfold KittenLayout.k6Base at hkb; omega) hinit_l
                  · simpa only [sep_assoc] using hm1
              · ftactic =>
                  have hb_ge : swpPhtSz ≤ b.toNat := by
                    unfold swpPhtSz
                    exact Nat.le_of_not_lt (by assumption : ¬b.toNat < BitVec.toNat 1024#32)
                  have hb_eq : b.toNat = swpPhtSz := by omega
                  have hpht0 : SweepPhtOk 0 scr := by
                    apply swp_pht_init_done
                    rw [← hb_eq]; exact hinit_l
                  have hfr0 : ∀ idx < h.scratch_cap.toNat,
                      idx < swpPhtHead ∨ L.phtMerged ≤ idx →
                      scr[idx]? = vs.scratch_buf[idx]? := by
                    intro idx hidx hcond
                    apply hfr_l idx hidx
                    rcases hcond with h1 | h2
                    · exact Or.inl h1
                    · unfold KittenLayout.phtMerged at h2
                      unfold swpPhtNext; exact Or.inr (by omega)
                  let Inv2 := fun (st : BitVec 32 × List (BitVec 32)) (ml2 : Mem 64) =>
                    st.1.toNat ≤ nv.toNat ∧ st.2.length = h.scratch_cap.toNat ∧
                    (∀ idx < h.scratch_cap.toNat, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
                      st.2[idx]? = vs.scratch_buf[idx]?) ∧
                    SweepPhtOk st.1.toNat st.2 ∧
                    buildPhtHeap h hp vs st.2 R ml2
                  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                    (fun st => st.1) (fun st => nv.toNat - st.1.toNat) Inv2 ?_ ?_
                  · intro _ hL2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL2 (0#32, scr) ml
                          ⟨Nat.zero_le _, hlen_l, hfr0, hpht0, hm_l⟩
                  · rintro L2 ⟨i, scr2⟩ ml2 ⟨hi_le, hlen2, hfr2, hpht2, hm2⟩ hL2
                    rw [Blocks.get_here]; dsimp only
                    dsimp only [Inv2] at hi_le hlen2 hfr2 hpht2 hm2 hL2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hi_lt : i.toNat < nv.toNat := by assumption
                          have hi_1280 : swpPhtNext + i.toNat < scr2.length := by
                            have hkb := hL_k6
                            unfold swpPhtNext
                            unfold KittenLayout.k6Base at hkb
                            omega
                          have hgv_lt : (vs.work_stk1[i.toNat]'(by omega)).toNat <
                              h.cur_vars.toNat := by
                            have h1 := hcone i.toNat hi_lt
                            rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
                          have hi_1 : (i + 1#32).toNat = i.toNat + 1 :=
                            swp_bv32_add1_toNat (by omega)
                          let P_Js := fun (mj : Mem 64) =>
                            ∃ scr3 : List (BitVec 32),
                              scr3.length = h.scratch_cap.toNat ∧
                              (∀ idx < h.scratch_cap.toNat,
                                idx < swpPhtHead ∨ L.phtMerged ≤ idx →
                                scr3[idx]? = vs.scratch_buf[idx]?) ∧
                              SweepPhtOk (i.toNat + 1) scr3 ∧
                              buildPhtHeap h hp vs scr3 R mj
                          refine wp_join0 P_Js ?_ ?_
                          · rintro Js mj ⟨scr3, hlen3, hfr3, hpht3, hm3⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hL2 (i + 1#32, scr3) mj
                                  (by dsimp only; rw [hi_1]; omega)
                                  ⟨by rw [hi_1]; omega, hlen3, hfr3, ?_, hm3⟩
                                rw [hi_1]; exact hpht3
                          · intro Js hJs
                            dsimp only
                            refine wp_join0 (fun mj => mj = ml2 ∧
                                buildPhtHeap h hp vs scr2 R mj) ?_ ?_
                            · rintro _ mj ⟨rfl, hm_j1⟩
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i scr3 hscr3 hlen3 hm3
                                  have hscr3' :
                                      scr3 = scr2.set (swpPhtNext + i.toNat) 0xFFFFFFFF#32 := by
                                    rw [hscr3]; congr 1; unfold swpPhtNext; omega
                                  refine ⟨scr3, by rw [hlen3, hlen2], ?_, ?_, ?_⟩
                                  · intro idx hidx hcond
                                    rw [hscr3', List.getElem?_set_ne]
                                    · exact hfr2 idx hidx hcond
                                    · have hnl : nv.toNat ≤ L.maxV := hnv_lv
                                      unfold swpPhtHead at hcond
                                      unfold swpPhtNext at ⊢
                                      unfold KittenLayout.phtMerged at hcond
                                      omega
                                  · rw [hscr3']
                                    exact swp_pht_insert_skip hi_lt hlen2 (by
                                      unfold swpPhtNext
                                      have hkb := hL_k6; unfold KittenLayout.k6Base at hkb; omega)
                                      hpht2
                                  · simpa only [sep_assoc] using hm3
                            · intro Js1 hJs1
                              simp only [hpht_merged_eq]
                              have hpm_lt : L.phtMerged + i.toNat < scr2.length := by
                                have hkb : L.k6Base + 32 ≤ h.scratch_cap.toNat := hL_k6
                                have hnl : nv.toNat ≤ L.maxV := hnv_lv
                                unfold KittenLayout.phtMerged
                                unfold KittenLayout.k6Base at hkb
                                omega
                              have hvals_bd : ((vs.work_stk1[i.toNat]'(by omega)) <<<
                                  1#32).toNat < vs.values.length := by
                                have hshl := swp_bv32_shl1_or1_lt
                                  (b := 0#32) hgv_lt (by unfold dimacsBound at hmv_lt; omega)
                                have h0 : (0#32 &&& 1#32) = 0#32 := by decide
                                rw [h0, BitVec.or_zero, BitVec.toNat_zero, Nat.add_zero] at hshl
                                omega
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_join_state1 (fun key : BitVec 64 => key)
                                      (fun _ mj => mj = ml2) ?_ ?_
                                    · rintro Js_key key mj rfl
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i scr3 hscr3 hlen3 _ _ scr4 hscr4 hlen4 hm4
                                          let hidx : BitVec 32 :=
                                            ((key ^^^ (key >>> 17#64) ^^^ (key >>> 34#64) ^^^
                                              (key >>> 51#64)) &&&
                                              (BitVec.ofNat 32 swpPhtMask).setWidth 64).setWidth 32
                                          have hidx_lt : hidx.toNat < swpPhtSz := swp_hash_lt key
                                          have hmask64 :
                                              (BitVec.ofNat 32 swpPhtMask).setWidth 64 =
                                                1023#64 := by decide
                                          have hidx_nat :
                                              (key ^^^ key >>> 17 ^^^ key >>> 34 ^^^
                                                key >>> 51).toNat % 1024 = hidx.toNat := by
                                            dsimp only [hidx]
                                            rw [BitVec.toNat_setWidth, BitVec.toNat_and,
                                              show (BitVec.setWidth 64
                                                (BitVec.ofNat 32 swpPhtMask)).toNat =
                                                2 ^ 10 - 1 from rfl,
                                              Nat.and_two_pow_sub_one_eq_mod,
                                              Nat.mod_eq_of_lt (Nat.lt_trans
                                                (Nat.mod_lt _ (by decide)) (by decide))]
                                            rfl
                                          have hidx_eq :
                                              (256#32 + BitVec.setWidth 32 ((key ^^^ key >>> 17 ^^^
                                                key >>> 34 ^^^ key >>> 51) &&& 1023#64)).toNat =
                                              swpPhtHead + hidx.toNat := by
                                            have hh : hidx = BitVec.setWidth 32
                                                ((key ^^^ key >>> 17 ^^^ key >>> 34 ^^^
                                                  key >>> 51) &&& 1023#64) := by
                                              simp only [hidx, hmask64]; rfl
                                            rw [← hh]
                                            unfold swpPhtHead
                                            rw [BitVec.toNat_add, show (256#32).toNat = 256 by
                                              decide, Nat.mod_eq_of_lt (by
                                              unfold swpPhtSz at hidx_lt; omega)]
                                          have hhead_bd :
                                              swpPhtHead + hidx.toNat < scr2.length := by
                                            have hkb := hL_k6
                                            unfold KittenLayout.k6Base at hkb
                                            unfold swpPhtHead
                                            unfold swpPhtSz at hidx_lt
                                            omega
                                          have hget_eq :
                                              scr2[(256#32 + BitVec.setWidth 32 ((key ^^^
                                                key >>> 17 ^^^ key >>> 34 ^^^ key >>> 51) &&&
                                                1023#64)).toNat]'(by omega) =
                                              scr2[swpPhtHead + hidx.toNat]?.getD
                                                0xFFFFFFFF#32 := by
                                            simp only [hidx_eq]
                                            rw [List.getElem?_eq_getElem hhead_bd, Option.getD_some]
                                          have hscr3' : scr3 = scr2.set (swpPhtNext + i.toNat)
                                              (scr2[swpPhtHead + hidx.toNat]?.getD
                                                0xFFFFFFFF#32) := by
                                            have hge1 :
                                                scr2[256 + (key ^^^ key >>> 17 ^^^ key >>> 34 ^^^
                                                  key >>> 51).toNat % 1024]'(by
                                                  rw [hidx_nat]; exact hhead_bd) =
                                                scr2[swpPhtHead + hidx.toNat]?.getD
                                                  0xFFFFFFFF#32 := by
                                              simp only [hidx_nat]
                                              change scr2[swpPhtHead + hidx.toNat]'hhead_bd = _
                                              rw [List.getElem?_eq_getElem hhead_bd,
                                                Option.getD_some]
                                            rw [hscr3, hge1]; congr 1
                                            unfold swpPhtNext; omega
                                          have hscr4' : scr4 = scr3.set (swpPhtHead + hidx.toNat)
                                              (BitVec.ofNat 32 i.toNat) := by
                                            rw [hscr4, show (2 ^ 10 : Nat) = 1024 from rfl,
                                              hidx_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                                            rfl
                                          refine ⟨scr4, by rw [hlen4, hlen3, hlen2], ?_, ?_, ?_⟩
                                          · intro idx hidx_bd hcond
                                            rw [hscr4', hscr3', List.getElem?_set_ne,
                                              List.getElem?_set_ne]
                                            · exact hfr2 idx hidx_bd hcond
                                            · have hnl : nv.toNat ≤ L.maxV := hnv_lv
                                              unfold swpPhtHead at hcond
                                              unfold swpPhtNext at ⊢
                                              unfold KittenLayout.phtMerged at hcond
                                              omega
                                            · unfold swpPhtHead at hcond ⊢
                                              unfold swpPhtSz at hidx_lt
                                              unfold KittenLayout.phtMerged at hcond
                                              have hge5 : 512 ≤ L.maxV := hL_ge512
                                              omega
                                          · rw [hscr4', hscr3']
                                            exact swp_pht_insert_bucket hi_lt (by omega) hidx_lt
                                              hlen2 (by
                                                unfold swpPhtNext
                                                have hkb := hL_k6; unfold KittenLayout.k6Base at hkb
                                                omega) hpht2
                                          · simpa only [sep_assoc] using hm4
                                    · intro Js_key hJs_key
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                                · ftactic => exact ⟨rfl, hm2⟩
                                · ftactic => exact ⟨rfl, hm2⟩
                      · ftactic =>
                          rename_i hc2
                          have hi_eq : i.toNat = nv.toNat := by omega
                          rw [hi_eq] at hpht2
                          refine hpost scr2 ml2 hlen2 hfr2 hpht2 ?_
                          rw [← buildPhtHeap_eq]; exact hm2

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
