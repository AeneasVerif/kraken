/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_assign_map
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_assign_map` (`Proofs.Compact.kissat_compact_assign_map`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private def AssignHdrBox (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ R

private structure AssignMapSt (h : FullHdr) (vals : List (BitVec 8))
    (lvl ws1₀ ws2₀ : List (BitVec 32)) where
  ncv : BitVec 64
  has_fixed : Bool
  v : BitVec 64
  ws1 : List (BitVec 32)
  ws2 : List (BitVec 32)
  hv : v.toNat ≤ h.cur_vars.toNat
  hnv : ncv.toNat ≤ v.toNat
  hlen1 : ws1.length = ws1₀.length
  hlen2 : ws2.length = ws2₀.length
  hmap : ∀ u < v.toNat,
    ws1[u]? = some 0xFFFFFFFF#32 ∨
    ∃ nv < ncv.toNat, nv ≤ u ∧
      ws1[u]? = some (BitVec.ofNat 32 nv) ∧ ws2[nv]? = some (BitVec.ofNat 32 u)
  hinv : ∀ nv < ncv.toNat,
    ∃ ov < v.toNat, nv ≤ ov ∧
      ws2[nv]? = some (BitVec.ofNat 32 ov) ∧ ws1[ov]? = some (BitVec.ofNat 32 nv)
  hfix_none : has_fixed = false → ∀ nv < ncv.toNat, ∀ ov : BitVec 32,
    ws2[nv]? = some ov →
    ¬(lvl[ov.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov.toNat]?.getD 0#8 ≠ 0#8)
  hfix_uniq : ∀ nv1 nv2, nv1 < ncv.toNat → nv2 < ncv.toNat → nv1 ≠ nv2 →
    ∀ ov1 ov2 : BitVec 32, ws2[nv1]? = some ov1 → ws2[nv2]? = some ov2 →
      ¬((lvl[ov1.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov1.toNat]?.getD 0#8 ≠ 0#8) ∧
        (lvl[ov2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov2.toNat]?.getD 0#8 ≠ 0#8))

/-- Canonical FrameCalc WP proof for `kissat_compact_assign_map`. -/
public theorem kissat_compact_assign_map_wp (Γ : Env) :
    ∀ a m Q X, compactAssignMapSpec a m Q X →
      Func.wp Γ kissat_compact_assign_map_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hs
  obtain ⟨h, vals, fl, lvl, ws1₀, ws2₀, R, hok, hm, hQ⟩ := hs
  have hcv_lt := hok.cur_vars_lt
  have hvals_len := hok.vals_len
  have hvals_lt := hok.vals_lt
  have hfl_len := hok.fl_len
  have hfl_lt := hok.fl_lt
  have hlvl_len := hok.lvl_len
  have hlvl_lt := hok.lvl_lt
  have hws1_len := hok.ws1_len
  have hws1_lt := hok.ws1_lt
  have hws2_len := hok.ws2_len
  have hws2_lt := hok.ws2_lt
  unfold Func.wp kissat_compact_assign_map_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st : AssignMapSt h vals lvl ws1₀ ws2₀ => (st.ncv, st.has_fixed, st.v, ()))
        (fun st => h.cur_vars.toNat - st.v.toNat)
        (fun st => array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 st.ws1 ⋆
          array (t := i32) h.work_stk2 st.ws2 ⋆ AssignHdrBox hp h R)
        ?_ ?_
      · intro Jloop hJloop
        sym =>
          fstep
          ftactic =>
            exact hJloop ⟨0#64, false, 0#64, ws1₀, ws2₀, Nat.zero_le _, Nat.zero_le _, rfl, rfl,
              (fun _ hu => by simp at hu), (fun _ hnv => by simp at hnv),
              (fun _ _ hnv => by simp at hnv), (fun _ _ h1 => by simp at h1)⟩ m
              (by unfold AssignHdrBox; framecalc using hm)
      · rintro Jloop st mL hmL hstep
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep
          fstep
          · ftactic =>
              have hv_lt : st.v.toNat < h.cur_vars.toNat := hc
              have hnv_le : st.ncv.toNat ≤ st.v.toNat := st.hnv
              have hlen1_eq : st.ws1.length = ws1₀.length := st.hlen1
              have hlen2_eq : st.ws2.length = ws2₀.length := st.hlen2
              have hv1_eq : (st.v + 1#64).toNat = st.v.toNat + 1 := by grind (instances := 0)
              have h2v_eq : (st.v <<< 1#64).toNat = 2 * st.v.toNat := by grind (instances := 0)
              have h2v_lt : (st.v <<< 1#64).toNat < vals.length := by grind (instances := 0)
              have hv_fl : st.v.toNat < fl.length := by omega
              have hv_lvl : st.v.toNat < lvl.length := by omega
              have hv_ws1 : st.v.toNat < st.ws1.length := by omega
              have hncv_lt : st.ncv.toNat < st.ws2.length := by omega
              have hv4_div : (st.v * 4#64).toNat / 4 = st.v.toNat := by grind (instances := 0)
              have hncv4_div : (st.ncv * 4#64).toNat / 4 = st.ncv.toNat := by
                grind (instances := 0)
              have hncv1_eq : (st.ncv + 1#64).toNat = st.ncv.toNat + 1 := by
                grind (instances := 0)
              have hncv32 : st.ncv.setWidth 32 = BitVec.ofNat 32 st.ncv.toNat := by
                grind (instances := 0)
              have hv32 : st.v.setWidth 32 = BitVec.ofNat 32 st.v.toNat := by
                grind (instances := 0)
              let PostJ := fun (xs : Tup Val [i64, .bool]) (mN : Mem 64) =>
                xs.1.toNat ≤ st.v.toNat + 1 ∧
                ∃ ws1' ws2' : List (BitVec 32),
                  ws1'.length = ws1₀.length ∧ ws2'.length = ws2₀.length ∧
                  (∀ u < st.v.toNat + 1,
                    ws1'[u]? = some 0xFFFFFFFF#32 ∨
                    ∃ nv < xs.1.toNat, nv ≤ u ∧
                      ws1'[u]? = some (BitVec.ofNat 32 nv) ∧
                      ws2'[nv]? = some (BitVec.ofNat 32 u)) ∧
                  (∀ nv < xs.1.toNat,
                    ∃ ov < st.v.toNat + 1, nv ≤ ov ∧
                      ws2'[nv]? = some (BitVec.ofNat 32 ov) ∧
                      ws1'[ov]? = some (BitVec.ofNat 32 nv)) ∧
                  (xs.2.1 = false → ∀ nv < xs.1.toNat, ∀ ov : BitVec 32,
                    ws2'[nv]? = some ov →
                    ¬(lvl[ov.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov.toNat]?.getD 0#8 ≠ 0#8)) ∧
                  (∀ nv1 nv2, nv1 < xs.1.toNat → nv2 < xs.1.toNat → nv1 ≠ nv2 →
                    ∀ ov1 ov2 : BitVec 32, ws2'[nv1]? = some ov1 → ws2'[nv2]? = some ov2 →
                      ¬((lvl[ov1.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * ov1.toNat]?.getD 0#8 ≠ 0#8) ∧
                        (lvl[ov2.toNat]?.getD 0#32 = 0#32 ∧
                          vals[2 * ov2.toNat]?.getD 0#8 ≠ 0#8))) ∧
                  (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
                    array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1' ⋆
                    array (t := i32) h.work_stk2 ws2' ⋆ AssignHdrBox hp h R) mN
              have hdrop : ∀ ws1' (m1 : Mem 64),
                  ws1' = st.ws1.set st.v.toNat 0xFFFFFFFF#32 → ws1'.length = st.ws1.length →
                  (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
                    array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1' ⋆
                    array (t := i32) h.work_stk2 st.ws2 ⋆ AssignHdrBox hp h R) m1 →
                  PostJ (st.ncv, st.has_fixed, ()) m1 := by
                intro ws1' m1 hws1' hlen1_s hm1
                dsimp only [PostJ]
                refine ⟨by omega, ws1', st.ws2, hlen1_s.trans st.hlen1, st.hlen2,
                  fun u hu => ?_, fun nv hnv => ?_, st.hfix_none, st.hfix_uniq, hm1⟩
                · by_cases huv : u = st.v.toNat
                  · subst huv; rw [hws1']; exact Or.inl (List.getElem?_set_self hv_ws1)
                  · rcases st.hmap u (by omega) with hff | ⟨nv, h1, h2, h4, h5⟩
                    · rw [hws1']; exact Or.inl ((List.getElem?_set_ne (Ne.symm huv)).trans hff)
                    · rw [hws1']
                      exact Or.inr ⟨nv, h1, h2, (List.getElem?_set_ne (Ne.symm huv)).trans h4, h5⟩
                · obtain ⟨ov, hov_lt, h1, h3, h4⟩ := st.hinv nv hnv
                  refine ⟨ov, by omega, h1, h3, ?_⟩
                  rw [hws1']; exact (List.getElem?_set_ne (by omega)).trans h4
              have hkeep : ∀ (hf' : Bool) ws1' ws2' (m2 : Mem 64),
                  ws1' = st.ws1.set st.v.toNat (st.ncv.setWidth 32) →
                  ws1'.length = st.ws1.length →
                  ws2' = st.ws2.set st.ncv.toNat (st.v.setWidth 32) →
                  ws2'.length = st.ws2.length →
                  (hf' = false → st.has_fixed = false ∧
                    ¬(lvl[st.v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * st.v.toNat]?.getD 0#8 ≠ 0#8)) →
                  ((lvl[st.v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * st.v.toNat]?.getD 0#8 ≠ 0#8) →
                    st.has_fixed = false) →
                  (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
                    array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1' ⋆
                    array (t := i32) h.work_stk2 ws2' ⋆ AssignHdrBox hp h R) m2 →
                  PostJ (st.ncv + 1#64, hf', ()) m2 := by
                intro hf' ws1' ws2' m2 hws1' hlen1_s hws2' hlen2_s hfix_f hfix_t hm2
                dsimp only [PostJ]
                refine ⟨by rw [hncv1_eq]; omega, ws1', ws2', hlen1_s.trans st.hlen1,
                  hlen2_s.trans st.hlen2, fun u hu => ?_, fun nv hnv => ?_,
                  fun hhf nv hnv ov hov => ?_, fun nv1 nv2 h1 h2 hne ov1 ov2 ho1 ho2 => ?_, hm2⟩
                · by_cases huv : u = st.v.toNat
                  · subst huv; right
                    refine ⟨st.ncv.toNat, by rw [hncv1_eq]; omega, st.hnv, ?_, ?_⟩
                    · rw [hws1', List.getElem?_set_self hv_ws1, hncv32]
                    · rw [hws2', List.getElem?_set_self hncv_lt, hv32]
                  · rcases st.hmap u (by omega) with hff | ⟨nv, h1, h2, h4, h5⟩
                    · rw [hws1']; exact Or.inl ((List.getElem?_set_ne (Ne.symm huv)).trans hff)
                    · refine Or.inr ⟨nv, by rw [hncv1_eq]; omega, h2, ?_, ?_⟩
                      · rw [hws1']; exact (List.getElem?_set_ne (Ne.symm huv)).trans h4
                      · rw [hws2']; exact (List.getElem?_set_ne (by omega)).trans h5
                · rw [hncv1_eq] at hnv
                  by_cases hnk : nv = st.ncv.toNat
                  · subst hnk
                    refine ⟨st.v.toNat, by omega, st.hnv, ?_, ?_⟩
                    · rw [hws2', List.getElem?_set_self hncv_lt, hv32]
                    · rw [hws1', List.getElem?_set_self hv_ws1, hncv32]
                  · obtain ⟨ov, hov_lt, h1, h3, h4⟩ := st.hinv nv (by omega)
                    refine ⟨ov, by omega, h1, ?_, ?_⟩
                    · rw [hws2']; exact (List.getElem?_set_ne (Ne.symm hnk)).trans h3
                    · rw [hws1']; exact (List.getElem?_set_ne (by omega)).trans h4
                · rw [hncv1_eq] at hnv
                  rcases hfix_f hhf with ⟨hsf, hnot_v⟩
                  by_cases hnk : nv = st.ncv.toNat
                  · subst hnk
                    rw [hws2', List.getElem?_set_self hncv_lt, hv32, Option.some_inj] at hov
                    subst hov
                    have h_nat : (BitVec.ofNat 32 st.v.toNat).toNat = st.v.toNat := by
                      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                    rwa [h_nat]
                  · rw [hws2', List.getElem?_set_ne (Ne.symm hnk)] at hov
                    exact st.hfix_none hsf nv (by omega) ov hov
                · rw [hncv1_eq] at h1 h2
                  rintro ⟨hf1, hf2⟩
                  have h_nat : (BitVec.ofNat 32 st.v.toNat).toNat = st.v.toNat := by
                    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                  by_cases hn1 : nv1 = st.ncv.toNat
                  · subst hn1
                    have hn2_lt : nv2 < st.ncv.toNat := by omega
                    rw [hws2', List.getElem?_set_self hncv_lt, hv32, Option.some_inj] at ho1
                    subst ho1; rw [h_nat] at hf1
                    rw [hws2', List.getElem?_set_ne hne] at ho2
                    exact st.hfix_none (hfix_t hf1) nv2 hn2_lt ov2 ho2 hf2
                  · by_cases hn2 : nv2 = st.ncv.toNat
                    · subst hn2
                      have hn1_lt : nv1 < st.ncv.toNat := by omega
                      rw [hws2', List.getElem?_set_self hncv_lt, hv32, Option.some_inj] at ho2
                      subst ho2; rw [h_nat] at hf2
                      rw [hws2', List.getElem?_set_ne hne.symm] at ho1
                      exact st.hfix_none (hfix_t hf2) nv1 hn1_lt ov1 ho1 hf1
                    · rw [hws2', List.getElem?_set_ne (Ne.symm hn1)] at ho1
                      rw [hws2', List.getElem?_set_ne (Ne.symm hn2)] at ho2
                      exact st.hfix_uniq nv1 nv2 (by omega) (by omega) hne ov1 ov2 ho1 ho2
                        ⟨hf1, hf2⟩
              refine wp_join_group (ts := [i64, .bool]) PostJ
                (fun _ ⟨ncv', hf', ⟨⟩⟩ mN
                    ⟨hnv_le', ws1', ws2', hlen1', hlen2', hmap', hinv', hfn', hfu', hmN⟩ => by
                  sym => fsteps; ftactic =>
                    exact hstep ⟨ncv', hf', st.v + 1#64, ws1', ws2', by rw [hv1_eq]; omega,
                      by rw [hv1_eq]; exact hnv_le', hlen1', hlen2',
                      by rw [hv1_eq]; exact hmap', by rw [hv1_eq]; exact hinv',
                      hfn', hfu'⟩ mN (by rw [hv1_eq]; omega) hmN)
                (fun Jn hJn => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m1 ws1' hws1' hlen1_s hm1
                        rw [hv4_div] at hws1'
                        exact hdrop ws1' m1 hws1' hlen1_s
                          (by simpa only [Std.ExtHashMap.sep_assoc] using hm1)
                    · ftactic =>
                        refine wp_join_group (ts := [i64, .bool]) PostJ
                          (fun _ _ mE hpost => by sym => fsteps; ftactic => exact hpost) ?_
                        intro Js hJs
                        refine wp_join_group (ts := [])
                          (fun () mE => mE = mL ∧
                            ¬(lvl[st.v.toNat]?.getD 0#32 = 0#32 ∧
                              vals[2 * st.v.toNat]?.getD 0#8 ≠ 0#8)) ?_ ?_
                        · intro _ ⟨⟩ mE ⟨hmE, hnot_v⟩
                          subst mE
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps
                            · ftactic =>
                                rename_i m1 ws1' hws1' hlen1_s _ m2 ws2' hws2' hlen2_s hm2
                                rw [hv4_div] at hws1'; rw [hncv4_div] at hws2'
                                exact hkeep st.has_fixed ws1' ws2' m2 hws1' hlen1_s hws2' hlen2_s
                                  (fun h => ⟨h, hnot_v⟩) (fun h => absurd h hnot_v)
                                  (by simpa only [Std.ExtHashMap.sep_assoc] using hm2)
                            · ftactic =>
                                rename_i m1 ws1' hws1' hlen1_s hm1
                                rw [hv4_div] at hws1'
                                exact hdrop ws1' m1 hws1' hlen1_s
                                  (by simpa only [Std.ExtHashMap.sep_assoc] using hm1)
                        · intro Js1 hJs1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                sym =>
                                  fsteps
                                  · ftactic =>
                                      rename_i m1 ws1' hws1' hlen1_s hm1
                                      rw [hv4_div] at hws1'
                                      exact hdrop ws1' m1 hws1' hlen1_s
                                        (by simpa only [Std.ExtHashMap.sep_assoc] using hm1)
                                  · ftactic =>
                                      rename_i m1 ws1' hws1' hlen1_s _ m2 ws2' hws2' hlen2_s hm2
                                      rw [hv4_div] at hws1'; rw [hncv4_div] at hws2'
                                      have hsf : st.has_fixed = false := by grind
                                      exact hkeep true ws1' ws2' m2 hws1' hlen1_s hws2' hlen2_s
                                        (fun h => Bool.noConfusion h) (fun _ => hsf)
                                        (by simpa only [Std.ExtHashMap.sep_assoc] using hm2)
                            · ftactic =>
                                refine ⟨rfl, fun ⟨_, hvz⟩ => ?_⟩
                                apply hvz
                                rw [← h2v_eq, List.getElem?_eq_getElem h2v_lt, Option.getD_some]
                                have hc_z : BitVec.signExtend 32
                                    (vals[(st.v <<< (1 : BitVec 64)).toNat]'h2v_lt) =
                                    0#32 := by simpa using hc
                                grind
                            · ftactic =>
                                refine ⟨rfl, fun ⟨hl0, _⟩ => ?_⟩
                                have hc_ne : lvl[(st.v * 4#64).toNat / 4]?.getD 0#32 ≠ 0#32 := by
                                  rw [List.getElem?_eq_getElem (by rw [hv4_div]; exact hv_lvl),
                                    Option.getD_some]
                                  simpa using hc
                                rw [hv4_div] at hc_ne
                                exact hc_ne hl0)
          · ftactic =>
              have hv_eq : st.v.toNat = h.cur_vars.toNat := by
                have := st.hv
                omega
              sym => fstep; ftactic =>
                exact hQ st.ncv st.ws1 st.ws2 mL st.hlen1 st.hlen2
                  ⟨hv_eq ▸ st.hnv, hcv_lt, hv_eq ▸ st.hmap, hv_eq ▸ st.hinv⟩
                  st.hfix_uniq (by unfold AssignHdrBox at hmL; framecalc using hmL)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
