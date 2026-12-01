/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_assign_map
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_assign_map` (`Proofs.Compact.kissat_compact_assign_map`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure AssignMapSt (h : FullHdr) (vals : List (BitVec 8))
    (ws1₀ ws2₀ : List (BitVec 32)) where
  ncv : BitVec 64
  v : BitVec 64
  ws1 : List (BitVec 32)
  ws2 : List (BitVec 32)
  hv : v.toNat ≤ h.cur_vars.toNat
  hnv : ncv.toNat ≤ v.toNat
  hlen1 : ws1.length = ws1₀.length
  hlen2 : ws2.length = ws2₀.length
  hmap : ∀ u < v.toNat,
    ws1[u]? = some 0xFFFFFFFF#32 ∨
    ∃ nv < ncv.toNat, nv ≤ u ∧ vals[2 * u]?.getD 0#8 = 0#8 ∧
      ws1[u]? = some (BitVec.ofNat 32 nv) ∧ ws2[nv]? = some (BitVec.ofNat 32 u)
  hinv : ∀ nv < ncv.toNat,
    ∃ ov < v.toNat, nv ≤ ov ∧ vals[2 * ov]?.getD 0#8 = 0#8 ∧
      ws2[nv]? = some (BitVec.ofNat 32 ov) ∧ ws1[ov]? = some (BitVec.ofNat 32 nv)

/-- Canonical FrameCalc WP proof for `kissat_compact_assign_map`. -/
public theorem kissat_compact_assign_map_wp (Γ : Env) :
    ∀ a m Q X, compactAssignMapSpec a m Q X →
      Func.wp Γ kissat_compact_assign_map_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hs
  obtain ⟨h, vals, ws1₀, ws2₀, R, hok, hm, hQ⟩ := hs
  have hcv_lt := hok.cur_vars_lt
  have hvals_len := hok.vals_len
  have hvals_lt := hok.vals_lt
  have hws1_len := hok.ws1_len
  have hws1_lt := hok.ws1_lt
  have hws2_len := hok.ws2_len
  have hws2_lt := hok.ws2_lt
  unfold Func.wp kissat_compact_assign_map_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st : AssignMapSt h vals ws1₀ ws2₀ => (st.ncv, st.v, ()))
        (fun st => h.cur_vars.toNat - st.v.toNat)
        (fun st => Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.work_stk1 st.ws1 ⋆ array (t := i32) h.work_stk2 st.ws2 ⋆ R)
        ?_ ?_
      · intro Jloop hJloop
        sym =>
          fstep
          ftactic =>
            exact hJloop ⟨0#64, 0#64, ws1₀, ws2₀, Nat.zero_le _, Nat.zero_le _, rfl, rfl,
              (fun _ hu => by simp at hu), (fun _ hnv => by simp at hnv)⟩ m hm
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
              have hv1_eq : (st.v + 1#64).toNat = st.v.toNat + 1 := bv64_add1_toNat (by omega)
              have h2v_eq : (st.v <<< 1#64).toNat = 2 * st.v.toNat := bv64_shl1_toNat (by omega)
              have h2v_lt : (st.v <<< 1#64).toNat < vals.length := by rw [h2v_eq]; omega
              have hv_ws1 : st.v.toNat < st.ws1.length := by omega
              have hncv_lt : st.ncv.toNat < st.ws2.length := by omega
              have hv4_div : (st.v * 4#64).toNat / 4 = st.v.toNat := bv64_mul4_div4 (by omega)
              have hncv4_div : (st.ncv * 4#64).toNat / 4 = st.ncv.toNat :=
                bv64_mul4_div4 (by omega)
              have hncv1_eq : (st.ncv + (1 : BitVec 64)).toNat = st.ncv.toNat + 1 :=
                bv64_add1_toNat (by omega)
              have hncv32 : st.ncv.setWidth 32 = BitVec.ofNat 32 st.ncv.toNat :=
                bv64_setWidth32_eq_ofNat (by omega)
              have hv32 : st.v.setWidth 32 = BitVec.ofNat 32 st.v.toNat :=
                bv64_setWidth32_eq_ofNat (by omega)
              refine wp_join_group (ts := [i64])
                (fun (ncv', ()) mN =>
                  ncv'.toNat ≤ st.v.toNat + 1 ∧
                  ∃ ws1' ws2' : List (BitVec 32),
                    ws1'.length = ws1₀.length ∧ ws2'.length = ws2₀.length ∧
                    (∀ u < st.v.toNat + 1,
                      ws1'[u]? = some 0xFFFFFFFF#32 ∨
                      ∃ nv < ncv'.toNat, nv ≤ u ∧ vals[2 * u]?.getD 0#8 = 0#8 ∧
                        ws1'[u]? = some (BitVec.ofNat 32 nv) ∧
                        ws2'[nv]? = some (BitVec.ofNat 32 u)) ∧
                    (∀ nv < ncv'.toNat,
                      ∃ ov < st.v.toNat + 1, nv ≤ ov ∧ vals[2 * ov]?.getD 0#8 = 0#8 ∧
                        ws2'[nv]? = some (BitVec.ofNat 32 ov) ∧
                        ws1'[ov]? = some (BitVec.ofNat 32 nv)) ∧
                    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                      array (t := i32) h.work_stk1 ws1' ⋆
                      array (t := i32) h.work_stk2 ws2' ⋆ R) mN)
                (fun _ ⟨ncv', ⟨⟩⟩ mN ⟨hnv_le', ws1', ws2', hlen1', hlen2', hmap', hinv', hmN⟩ => by
                  sym => fsteps; ftactic =>
                    exact hstep ⟨ncv', st.v + 1#64, ws1', ws2', by rw [hv1_eq]; omega,
                      by rw [hv1_eq]; exact hnv_le', hlen1', hlen2',
                      by rw [hv1_eq]; exact hmap', by rw [hv1_eq]; exact hinv'⟩
                      mN (by rw [hv1_eq]; omega) hmN)
                (fun Jn hJn => by
                  refine wp_join_group (ts := [])
                    (fun () mE => mE = mL)
                    (fun _ ⟨⟩ mE hmE => by
                      subst mE
                      sym => fsteps; ftactic =>
                        rename_i m1 ws1' hws1' hlen1_s hm1
                        rw [hv4_div] at hws1'
                        refine ⟨by omega, ws1', st.ws2, hlen1_s.trans st.hlen1, st.hlen2,
                            fun u hu => ?_, fun nv hnv => ?_, ?_⟩
                        · by_cases huv : u = st.v.toNat
                          · subst huv; rw [hws1']; exact Or.inl (List.getElem?_set_self hv_ws1)
                          · rcases st.hmap u (by omega) with hff | ⟨nv, h1, h2, h3, h4, h5⟩
                            · rw [hws1']
                              exact Or.inl ((List.getElem?_set_ne (Ne.symm huv)).trans hff)
                            · rw [hws1']
                              exact Or.inr ⟨nv, h1, h2, h3,
                                (List.getElem?_set_ne (Ne.symm huv)).trans h4, h5⟩
                        · obtain ⟨ov, hov_lt, h1, h2, h3, h4⟩ := st.hinv nv hnv
                          refine ⟨ov, by omega, h1, h2, h3, ?_⟩
                          rw [hws1']
                          exact (List.getElem?_set_ne (by omega)).trans h4
                        · simpa only [Std.ExtHashMap.sep_assoc] using hm1)
                    (fun Je hJe => by
                      sym =>
                        fsteps
                        · ftactic =>
                            have hsext : (vals[(st.v <<< 1#64).toNat]'h2v_lt).signExtend 32 =
                                0#32 := by simpa using hc
                            have hv_zero : vals[2 * st.v.toNat]?.getD 0#8 = 0#8 := by
                              rw [List.getElem?_eq_getElem
                                  (by omega : 2 * st.v.toNat < vals.length),
                                Option.getD_some]
                              refine bv8_sext32_eq0 ?_
                              simpa only [h2v_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.pow_one,
                                Nat.mul_comm st.v.toNat 2,
                                Nat.mod_eq_of_lt (by omega : 2 * st.v.toNat < 2 ^ 64)] using hsext
                            rename_i m1 ws1' hws1' hlen1_s _ m2 ws2' hws2' hlen2_s hm2
                            rw [hv4_div] at hws1'
                            rw [hncv4_div] at hws2'
                            refine ⟨by rw [hncv1_eq]; omega, ws1', ws2', hlen1_s.trans st.hlen1,
                                hlen2_s.trans st.hlen2, fun u hu => ?_, fun nv hnv => ?_, ?_⟩
                            · by_cases huv : u = st.v.toNat
                              · subst huv; right
                                refine ⟨st.ncv.toNat, by rw [hncv1_eq]; omega, st.hnv,
                                  hv_zero, ?_, ?_⟩
                                · rw [hws1', List.getElem?_set_self hv_ws1, hncv32]
                                · rw [hws2', List.getElem?_set_self hncv_lt, hv32]
                              · rcases st.hmap u (by omega) with hff | ⟨nv, h1, h2, h3, h4, h5⟩
                                · rw [hws1']
                                  exact Or.inl ((List.getElem?_set_ne (Ne.symm huv)).trans hff)
                                · refine Or.inr ⟨nv, by rw [hncv1_eq]; omega, h2, h3, ?_, ?_⟩
                                  · rw [hws1']; exact (List.getElem?_set_ne (Ne.symm huv)).trans h4
                                  · rw [hws2']; exact (List.getElem?_set_ne (by omega)).trans h5
                            · rw [hncv1_eq] at hnv
                              by_cases hnk : nv = st.ncv.toNat
                              · subst hnk
                                refine ⟨st.v.toNat, by omega, st.hnv, hv_zero, ?_, ?_⟩
                                · rw [hws2', List.getElem?_set_self hncv_lt, hv32]
                                · rw [hws1', List.getElem?_set_self hv_ws1, hncv32]
                              · obtain ⟨ov, hov_lt, h1, h2, h3, h4⟩ := st.hinv nv (by omega)
                                refine ⟨ov, by omega, h1, h2, ?_, ?_⟩
                                · rw [hws2']; exact (List.getElem?_set_ne (Ne.symm hnk)).trans h3
                                · rw [hws1']; exact (List.getElem?_set_ne (by omega)).trans h4
                            · simpa only [Std.ExtHashMap.sep_assoc] using hm2
                        · ftactic => rfl
                        · ftactic => rfl))
          · ftactic =>
              have hv_eq : st.v.toNat = h.cur_vars.toNat := by
                have := st.hv
                omega
              sym => fstep; ftactic =>
                exact hQ st.ncv st.ws1 st.ws2 mL st.hlen1 st.hlen2
                  ⟨hv_eq ▸ st.hnv, hcv_lt, hv_eq ▸ st.hmap, hv_eq ▸ st.hinv⟩ hmL

end LeanQbe.T.Examples.Kissat.Proofs.Compact
