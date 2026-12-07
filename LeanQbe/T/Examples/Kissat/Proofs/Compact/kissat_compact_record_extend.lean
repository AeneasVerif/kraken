/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_record_extend
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_record_extend`
(`Proofs.Compact.kissat_compact_record_extend`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private def cntFix (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (hi : Nat) : Nat :=
  (List.range hi).countP (fun u =>
    decide (lvl[u]?.getD 0#32 = 0#32 ∧ vals[2 * u]?.getD 0#8 ≠ 0#8))

private theorem cntFix_step (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (u : Nat) :
    cntFix vals lvl (u + 1) =
      cntFix vals lvl u +
        (if lvl[u]?.getD 0#32 = 0#32 ∧ vals[2 * u]?.getD 0#8 ≠ 0#8 then 1 else 0) := by
  dsimp only [cntFix]
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  by_cases hne : lvl[u]?.getD 0#32 = 0#32 ∧ vals[2 * u]?.getD 0#8 ≠ 0#8 <;> simp [hne]

private theorem cntFix_mono (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    {a b : Nat} (hab : a ≤ b) :
    cntFix vals lvl a ≤ cntFix vals lvl b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, cntFix_step]
    exact Nat.le_trans (ih (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

private structure ExtLoop1St (old_cv : BitVec 64) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) where
  nfix : BitVec 64
  v : BitVec 64
  hv : v.toNat ≤ old_cv.toNat
  hnf : nfix.toNat ≤ v.toNat
  hcnt : nfix.toNat = cntFix vals lvl v.toNat

private structure ExtLoop2St (h : FullHdr) (old_cv : BitVec 64) (vals : List (BitVec 8))
    (lvl ext0 : List (BitVec 32)) where
  v2 : BitVec 64
  p : BitVec 64
  ext2 : List (BitVec 32)
  hv2 : v2.toNat ≤ old_cv.toNat
  hp : p.toNat = h.extend_len.toNat + cntFix vals lvl v2.toNat
  hext : ext2.length = ext0.length

private structure ExtLoop3St (ncv p0 : BitVec 64) (ext0 : List (BitVec 32)) where
  p3 : BitVec 64
  nv : BitVec 64
  ext3 : List (BitVec 32)
  hnv : nv.toNat ≤ ncv.toNat
  hp3 : p3.toNat ≤ p0.toNat + 1 + nv.toNat
  hext : ext3.length = ext0.length

/-- Canonical FrameCalc WP proof for `kissat_compact_record_extend`. -/
public theorem kissat_compact_record_extend_wp (Γ : Env) :
    ∀ a m Q X, compactRecordExtSpec a m Q X →
      Func.wp Γ kissat_compact_record_extend_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X hs
  obtain ⟨h, vals, lvl, ws2, ext0, R, hok, hm, hQ⟩ := hs
  have hold_lt := hok.old_cv_lt
  have hec_lt := hok.extend_cap_lt
  have hncv_le := hok.ncv_le
  have hel_le := hok.extend_len_le
  have hv_len := hok.vals_len
  have hv_lt := hok.vals_lt
  have hlvl_len := hok.lvl_len
  have hlvl_lt := hok.lvl_lt
  have hws2_len := hok.ws2_len
  have hws2_lt := hok.ws2_lt
  have hext_len := hok.extStk_len
  unfold dimacsBound at hold_lt hec_lt
  have hset_self : h.set_extend_len h.extend_len = h := by cases h; rfl
  unfold Func.wp kissat_compact_record_extend_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        sym => fsteps; ftactic =>
          exact hQ false h.extend_len ext0 m rfl hel_le (fun _ => ⟨rfl, rfl⟩)
            (by rw [hset_self]; exact hm)
    · ftactic =>
        refine wp_while_state
          (fun st1 : ExtLoop1St old_cv vals lvl => (st1.nfix, st1.v, ()))
          (fun st1 => old_cv.toNat - st1.v.toNat)
          (fun _ m1 => m1 = m)
          ?_ ?_
        · intro J1 hJ1
          sym => fstep; ftactic =>
            exact hJ1 ⟨0#64, 0#64, Nat.zero_le _, Nat.zero_le _, rfl⟩ m rfl
        · rintro J1 st1 m1 hm1 hstep1
          subst hm1
          rw [Blocks.get_here]; dsimp only
          sym =>
            fstep
            fstep
            · ftactic =>
                have hv_lt1 : st1.v.toNat < old_cv.toNat := hc
                have hnf_le1 : st1.nfix.toNat ≤ st1.v.toNat := st1.hnf
                have hv1_eq : (st1.v + 1#64).toNat = st1.v.toNat + 1 := bv64_add1_toNat (by omega)
                have hv_lvl : st1.v.toNat < lvl.length := by omega
                have hv4_div : st1.v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = st1.v.toNat := by omega
                have h2v_eq : (st1.v <<< (1 : BitVec 64)).toNat = 2 * st1.v.toNat :=
                  bv64_shl1_bv_toNat (by omega)
                have h2v_lt : (st1.v <<< (1 : BitVec 64)).toNat < vals.length := by
                  rw [h2v_eq]; omega
                have hnf1_eq : (st1.nfix + 1#64).toNat = st1.nfix.toNat + 1 :=
                  bv64_add1_toNat (by omega)
                sym =>
                  fsteps
                  · ftactic =>
                      have hl0 : lvl[st1.v.toNat]?.getD 0#32 = 0#32 := by
                        rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]
                        simpa [hv4_div] using
                          (by assumption :
                            lvl[st1.v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega) = 0#32)
                      have hsext : (vals[(st1.v <<< (1 : BitVec 64)).toNat]'h2v_lt).signExtend 32 ≠
                          0#32 := by simpa using hc
                      have hnz : lvl[st1.v.toNat]?.getD 0#32 = 0#32 ∧
                          vals[2 * st1.v.toNat]?.getD 0#8 ≠ 0#8 := by
                        refine ⟨hl0, ?_⟩
                        rw [List.getElem?_eq_getElem
                          (by omega : 2 * st1.v.toNat < vals.length), Option.getD_some]
                        intro hz
                        apply hsext
                        rw [show (vals[(st1.v <<< (1 : BitVec 64)).toNat]'h2v_lt) = 0#8 by
                          simpa only [h2v_eq] using hz]
                        rfl
                      exact hstep1 ⟨st1.nfix + 1#64, st1.v + 1#64, by rw [hv1_eq]; omega,
                        by rw [hv1_eq, hnf1_eq]; omega,
                        by rw [hv1_eq, hnf1_eq, cntFix_step, ite_eq_left hnz, st1.hcnt]⟩
                        m1 (by rw [hv1_eq]; omega) rfl
                  · ftactic =>
                      have hsext : (vals[(st1.v <<< (1 : BitVec 64)).toNat]'h2v_lt).signExtend 32 =
                          0#32 := by simpa using hc
                      have hze : ¬ (lvl[st1.v.toNat]?.getD 0#32 = 0#32 ∧
                          vals[2 * st1.v.toNat]?.getD 0#8 ≠ 0#8) := by
                        intro ⟨_, hne⟩
                        rw [List.getElem?_eq_getElem
                          (by omega : 2 * st1.v.toNat < vals.length), Option.getD_some] at hne
                        exact hne (bv8_sext32_eq0_of_eq0 (by
                          simpa only [h2v_eq] using hsext))
                      have := st1.hnf
                      exact hstep1 ⟨st1.nfix, st1.v + 1#64, by rw [hv1_eq]; omega,
                        by rw [hv1_eq]; omega,
                        by rw [hv1_eq, cntFix_step, ite_eq_right hze, st1.hcnt]; omega⟩
                        m1 (by rw [hv1_eq]; omega) rfl
                  · ftactic =>
                      have hlne : lvl[st1.v.toNat]?.getD 0#32 ≠ 0#32 := by
                        rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]
                        simpa [hv4_div] using hc
                      have hze : ¬ (lvl[st1.v.toNat]?.getD 0#32 = 0#32 ∧
                          vals[2 * st1.v.toNat]?.getD 0#8 ≠ 0#8) := fun ⟨hl0, _⟩ => hlne hl0
                      have := st1.hnf
                      exact hstep1 ⟨st1.nfix, st1.v + 1#64, by rw [hv1_eq]; omega,
                        by rw [hv1_eq]; omega,
                        by rw [hv1_eq, cntFix_step, ite_eq_right hze, st1.hcnt]; omega⟩
                        m1 (by rw [hv1_eq]; omega) rfl
            · ftactic =>
                have hv1_eq : st1.v.toNat = old_cv.toNat := by have := st1.hv; omega
                have hnf_le_cv : st1.nfix.toNat ≤ old_cv.toNat := hv1_eq ▸ st1.hnf
                have hnf_tot : st1.nfix.toNat = cntFix vals lvl old_cv.toNat :=
                  hv1_eq ▸ st1.hcnt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ false h.extend_len ext0 m1 rfl hel_le (fun _ => ⟨rfl, rfl⟩)
                        (by rw [hset_self]; exact hm)
                  · ftactic =>
                      have hneed_le : st1.nfix.toNat + ncv.toNat + 1 ≤
                          h.extend_cap.toNat - h.extend_len.toNat := by
                        have hcmp :
                            (st1.nfix + ncv + 1#64).toNat ≤
                              (h.extend_cap - h.extend_len).toNat := by
                          bv_omega
                        grind (instances := 0)
                      refine wp_while_state
                        (fun st2 : ExtLoop2St h old_cv vals lvl ext0 => (st2.v2, st2.p, ()))
                        (fun st2 => old_cv.toNat - st2.v2.toNat)
                        (fun st2 => Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                          array (t := i32) h.extend_stk st2.ext2 ⋆ R)
                        ?_ ?_
                      · intro J2 hJ2
                        sym => fstep; ftactic =>
                          exact hJ2 ⟨0#64, h.extend_len, ext0, Nat.zero_le _, by simp [cntFix], rfl⟩
                            m1 hm
                      · rintro J2 st2 m2 hm2 hstep2
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fstep
                          fstep
                          · ftactic =>
                              have hv2_lt : st2.v2.toNat < old_cv.toNat := hc
                              clear hc
                              have hp2_eq : st2.p.toNat =
                                  h.extend_len.toNat + cntFix vals lvl st2.v2.toNat := st2.hp
                              have hext2_eq : st2.ext2.length = ext0.length := st2.hext
                              have hv2_1_eq : (st2.v2 + 1#64).toNat = st2.v2.toNat + 1 :=
                                bv64_add1_toNat (by omega)
                              have hv2_lvl : st2.v2.toNat < lvl.length := by omega
                              have hv2_4_div : st2.v2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                  st2.v2.toNat := by omega
                              have h2v2_eq :
                                  (st2.v2 <<< (1 : BitVec 64)).toNat = 2 * st2.v2.toNat :=
                                bv64_shl1_bv_toNat (by omega)
                              have h2v2_lt : (st2.v2 <<< (1 : BitVec 64)).toNat < vals.length := by
                                rw [h2v2_eq]; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [i64])
                                    (fun (p', ()) mJ =>
                                      p'.toNat =
                                        h.extend_len.toNat + cntFix vals lvl (st2.v2.toNat + 1) ∧
                                      ∃ extJ : List (BitVec 32), extJ.length = ext0.length ∧
                                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                          array (t := i32) h.level lvl ⋆
                                          array (t := i32) h.work_stk2 ws2 ⋆
                                          array (t := i32) h.extend_stk extJ ⋆ R) mJ)
                                    ?_ ?_
                                  · rintro _ ⟨p', ⟨⟩⟩ mJ ⟨hp', extJ, hextJ, hmJ⟩
                                    sym => fsteps; ftactic =>
                                      exact hstep2 ⟨st2.v2 + 1#64, p', extJ,
                                        by rw [hv2_1_eq]; omega,
                                        by rw [hv2_1_eq]; exact hp', hextJ⟩
                                        mJ (by rw [hv2_1_eq]; omega) hmJ
                                  · intro Jext hJext
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hl0 : lvl[st2.v2.toNat]?.getD 0#32 = 0#32 := by
                                            rw [List.getElem?_eq_getElem hv2_lvl, Option.getD_some]
                                            simpa [hv2_4_div] using
                                              (by assumption :
                                                lvl[st2.v2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                                  omega) = 0#32)
                                          have hsext : BitVec.signExtend 32
                                              (vals[(st2.v2 <<< (1 : BitVec 64)).toNat]'h2v2_lt) ≠
                                                0#32 := by simpa using hc
                                          have hnz2 : lvl[st2.v2.toNat]?.getD 0#32 = 0#32 ∧
                                              vals[2 * st2.v2.toNat]?.getD 0#8 ≠ 0#8 := by
                                            refine ⟨hl0, ?_⟩
                                            rw [List.getElem?_eq_getElem
                                              (by omega : 2 * st2.v2.toNat < vals.length),
                                              Option.getD_some]
                                            intro hz
                                            apply hsext
                                            rw [show
                                              (vals[(st2.v2 <<< (1 : BitVec 64)).toNat]'h2v2_lt) =
                                                0#8 by simpa only [h2v2_eq] using hz]
                                            rfl
                                          have hcf_lt :
                                              cntFix vals lvl st2.v2.toNat + 1 ≤
                                                st1.nfix.toNat := by
                                            have h1 := cntFix_step vals lvl st2.v2.toNat
                                            rw [ite_eq_left hnz2] at h1
                                            have h2 := cntFix_mono vals lvl
                                              (show st2.v2.toNat + 1 ≤ old_cv.toNat by omega)
                                            omega
                                          have hp_lt : st2.p.toNat < st2.ext2.length := by omega
                                          have hp1_eq : (st2.p + (1 : BitVec 64)).toNat =
                                              st2.p.toNat + 1 := bv64_add1_toNat (by omega)
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                rename_i mJ extJ _ hlenJ hmJ
                                                refine ⟨(by rw [hp1_eq, cntFix_step,
                                                  ite_eq_left hnz2]; omega),
                                                  extJ, hlenJ.trans st2.hext, ?_⟩
                                                simpa only [Std.ExtHashMap.sep_assoc] using hmJ
                                            · ftactic =>
                                                rename_i mJ extJ _ hlenJ hmJ
                                                refine ⟨(by rw [hp1_eq, cntFix_step,
                                                  ite_eq_left hnz2]; omega),
                                                  extJ, hlenJ.trans st2.hext, ?_⟩
                                                simpa only [Std.ExtHashMap.sep_assoc] using hmJ
                                      · ftactic =>
                                          have hsext : BitVec.signExtend 32
                                              (vals[(st2.v2 <<< (1 : BitVec 64)).toNat]'h2v2_lt) =
                                                0#32 := by simpa using hc
                                          have hze2 : ¬ (lvl[st2.v2.toNat]?.getD 0#32 = 0#32 ∧
                                              vals[2 * st2.v2.toNat]?.getD 0#8 ≠ 0#8) := by
                                            intro ⟨_, hne⟩
                                            rw [List.getElem?_eq_getElem
                                              (by omega : 2 * st2.v2.toNat < vals.length),
                                              Option.getD_some] at hne
                                            exact hne (bv8_sext32_eq0_of_eq0 (by
                                              simpa only [h2v2_eq] using hsext))
                                          refine ⟨by rw [cntFix_step, ite_eq_right hze2]; omega,
                                            st2.ext2, st2.hext, hm2⟩
                                      · ftactic =>
                                          have hlne : lvl[st2.v2.toNat]?.getD 0#32 ≠ 0#32 := by
                                            rw [List.getElem?_eq_getElem hv2_lvl, Option.getD_some]
                                            simpa [hv2_4_div] using hc
                                          have hze2 : ¬ (lvl[st2.v2.toNat]?.getD 0#32 = 0#32 ∧
                                              vals[2 * st2.v2.toNat]?.getD 0#8 ≠ 0#8) :=
                                            fun ⟨hl0, _⟩ => hlne hl0
                                          refine ⟨by rw [cntFix_step, ite_eq_right hze2]; omega,
                                            st2.ext2, st2.hext, hm2⟩
                          · ftactic =>
                              have hv2_eq : st2.v2.toNat = old_cv.toNat := by
                                have := st2.hv2; omega
                              have hp_eq_tot :
                                  st2.p.toNat = h.extend_len.toNat + st1.nfix.toNat := by
                                rw [st2.hp, hv2_eq, hnf_tot]
                              have hp_lt_tag : st2.p.toNat < st2.ext2.length := by
                                rw [st2.hext, hext_len]; omega
                              have hp1_eq : (st2.p + 1#64).toNat = st2.p.toNat + 1 :=
                                bv64_add1_toNat (by omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_while_state
                                    (fun st3 : ExtLoop3St ncv st2.p ext0 => (st3.p3, st3.nv, ()))
                                    (fun st3 => ncv.toNat - st3.nv.toNat)
                                    (fun st3 => Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                      array (t := i32) h.level lvl ⋆
                                      array (t := i32) h.work_stk2 ws2 ⋆
                                      array (t := i32) h.extend_stk st3.ext3 ⋆ R)
                                    ?_ ?_
                                  · intro J3 hJ3
                                    sym => fstep; ftactic =>
                                      rename_i m2_tag ext2_tag _ hext2_tag hm2_tag
                                      refine hJ3 ⟨st2.p + 1#64, 0#64, ext2_tag, Nat.zero_le _,
                                        by grind (instances := 0),
                                        hext2_tag.trans st2.hext⟩ m2_tag ?_
                                      simpa only [Std.ExtHashMap.sep_assoc] using hm2_tag
                                  · rintro J3 st3 m3 hm3 hstep3
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fstep
                                      fstep
                                      · ftactic =>
                                          have hnv_lt : st3.nv.toNat < ncv.toNat := hc
                                          have hp3_le3 :
                                              st3.p3.toNat ≤ st2.p.toNat + 1 + st3.nv.toNat :=
                                            st3.hp3
                                          have hext3_eq : st3.ext3.length = ext0.length := st3.hext
                                          have hnv_ws2 : st3.nv.toNat < ws2.length := by omega
                                          have hp3_lt : st3.p3.toNat < st3.ext3.length := by omega
                                          have hnv1_eq : (st3.nv + 1#64).toNat =
                                              st3.nv.toNat + 1 := bv64_add1_toNat (by omega)
                                          have hp3_1_eq : (st3.p3 + 1#64).toNat =
                                              st3.p3.toNat + 1 := bv64_add1_toNat (by omega)
                                          sym => fsteps; ftactic =>
                                            rename_i m3' ext3' _ hext3' hm3'
                                            refine hstep3 ⟨st3.p3 + 1#64, st3.nv + 1#64, ext3',
                                              by rw [hnv1_eq]; omega,
                                              by rw [hp3_1_eq, hnv1_eq]; omega,
                                              hext3'.trans st3.hext⟩ m3' (by rw [hnv1_eq]; omega) ?_
                                            simpa only [Std.ExtHashMap.sep_assoc] using hm3'
                                      · ftactic =>
                                          have hnv_eq : st3.nv.toNat = ncv.toNat := by
                                            have := st3.hnv; omega
                                          have hp3_le_cap : st3.p3.toNat ≤ h.extend_cap.toNat := by
                                            have := st3.hp3; rw [hnv_eq] at this; omega
                                          sym => fsteps; ftactic =>
                                            rename_i m_ret hm_ret
                                            exact hQ true st3.p3 st3.ext3 m_ret st3.hext hp3_le_cap
                                              (fun hfalse => Bool.noConfusion hfalse)
                                              (by simpa only [Std.ExtHashMap.sep_assoc]
                                                  using hm_ret)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
