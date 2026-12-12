/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_backbone_analyze`
(`Proofs.Backbone.kissat_backbone_analyze`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem bb_analyze_add1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bb_analyze_sub1 {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ a.toNat; exact h))]; rfl

private theorem bb_analyze_mul4_div4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat / 4 = a.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h, Nat.mul_div_right _ (by decide : 0 < 4)]

private theorem bb_analyze_idx4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    (x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4) = x.toNat := by
  change x.toNat * 4 % 2 ^ 64 / 4 = x.toNat
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hx]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

private theorem bb_analyze_sub1_idx4 {t : Nat} (ht1 : 0 < t) (ht4 : 4 * t < 2 ^ 64) :
    (2 ^ 64 - 1 % 2 ^ 64 + t) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = t - 1 := by
  have hsub : (2 ^ 64 - 1 % 2 ^ 64 + t) % 2 ^ 64 = t - 1 := by
    have h1 : 2 ^ 64 - 1 % 2 ^ 64 + t = 2 ^ 64 + (t - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  change (t - 1) * 4 % 2 ^ 64 / 4 = t - 1
  rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

private theorem bb_analyze_arr_congr (h : FullHdr) (vs : ArrVals) (mrk' : List (BitVec 8)) :
    ArrSet h bbAnalyzeArrs { vs with mark := mrk' } =
      (array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i8) h.mark mrk') := by
  exact arrSet_bbAnalyze h { vs with mark := mrk' }

private def BbAnalyzeOutInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop) (st : BitVec 64 × BitVec 32 × List (BitVec 8))
    (m' : Mem 64) : Prop :=
  let (_, res, mrk_c) := st
  mrk_c.length = h.max_vars.toNat ∧
  (∀ v < h.max_vars.toNat, mrk_c[v]?.getD 0#8 ≠ 0#8 →
    ∃ i, h.res_sz.toNat ≤ i ∧ i < h.trail_end.toNat ∧
      (vs.trail[i]?.getD 0#32).toNat / 2 = v) ∧
  (res ≠ 0xFFFFFFFF#32 →
    res.toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [res.toNat ^^^ 1])) ∧
  (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk_c } ⋆ R) m'

private def BbAnalyzeTraceInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (saved : Nat) (R : Mem 64 → Prop)
    (st : BitVec 64 × List (BitVec 8)) (m' : Mem 64) : Prop :=
  let (t, mrk_t) := st
  mrk_t.length = h.max_vars.toNat ∧
  h.res_sz.toNat ≤ t.toNat ∧ t.toNat ≤ h.trail_end.toNat ∧
  (∃ i1 i2, h.res_sz.toNat ≤ i1 ∧ i1 < i2 ∧ saved ≤ i2 ∧ i2 < t.toNat ∧
    (∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨
      v = (vs.trail[i2]?.getD 0#32).toNat / 2) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.trail[i1]?.getD 0#32).toNat ^^^ 1,
                  (vs.trail[i2]?.getD 0#32).toNat ^^^ 1])) ∧
  (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk_t } ⋆ R) m'

private def BbAnalyzeClearInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop)
    (st : BitVec 64 × List (BitVec 8)) (m' : Mem 64) : Prop :=
  let (k, mrk_k) := st
  mrk_k.length = h.max_vars.toNat ∧
  h.res_sz.toNat ≤ k.toNat ∧ k.toNat ≤ h.trail_end.toNat ∧
  (∀ v < h.max_vars.toNat, mrk_k[v]?.getD 0#8 ≠ 0#8 →
    ∃ i, k.toNat ≤ i ∧ i < h.trail_end.toNat ∧
      (vs.trail[i]?.getD 0#32).toNat / 2 = v) ∧
  (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk_k } ⋆ R) m'

private theorem bb_analyze_init_trace {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {idx0 idx1 : Nat} (hidx0_ge : saved ≤ idx0) (hidx0_lt : idx0 < h.trail_end.toNat)
    (hidx0_eq : (vs.trail[idx0]?.getD 0#32).toNat = c0.toNat ^^^ 1)
    (hidx1_ge : h.res_sz.toNat ≤ idx1) (hidx1_lt : idx1 < h.trail_end.toNat)
    (hidx1_eq : (vs.trail[idx1]?.getD 0#32).toNat = c1.toNat ^^^ 1)
    (hidx_ne : idx0 ≠ idx1) {hp : BitVec 64} {R : Mem 64 → Prop} {mt : Mem 64}
    (hmt : (Eq (h.At hp) ⋆
      ArrSet h bbAnalyzeArrs
        { vs with mark := (vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8 } ⋆ R) mt) :
    BbAnalyzeTraceInv F_cur h vs hp saved R
      (h.trail_end, (vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8) mt := by
  have hm_len : vs.mark.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .mark (by decide)
  have hc0v : c0.toNat / 2 < h.max_vars.toNat := by
    have := hpre.c0_lt; have := hpre.hdr_ok.cur_vars_le; omega
  have hc1v : c1.toNat / 2 < h.max_vars.toNat := by
    have := hpre.c1_lt; have := hpre.hdr_ok.cur_vars_le; omega
  have hmi_iff : ∀ v < h.max_vars.toNat,
      ((vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8)[v]?.getD 0#8 ≠ 0#8 ↔
        v = c0.toNat / 2 ∨ v = c1.toNat / 2 := fun v hv => by
    by_cases h1 : v = c1.toNat / 2
    · subst h1
      rw [List.getElem?_set_self (by simp [hm_len]; omega), Option.getD_some]
      exact ⟨fun _ => Or.inr rfl, fun _ => by decide⟩
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h0 : v = c0.toNat / 2
      · subst h0
        rw [List.getElem?_set_self (by rw [hm_len]; omega), Option.getD_some]
        exact ⟨fun _ => Or.inl rfl, fun _ => by decide⟩
      · rw [List.getElem?_set_ne (Ne.symm h0), hpre.trail_ok.mrk_zero v hv]
        exact ⟨fun hne => absurd rfl hne,
          fun ho => ho.elim (fun he => absurd he h0) (fun he => absurd he h1)⟩
  have hs0_sav := hpre.saved0_le
  have hte_le := hpre.hdr_ok.trail_end_le
  have hmx := hpre.hdr_ok.max_vars_lt
  refine ⟨by simp [hm_len], by omega, Nat.le_refl _, ?_, hmt⟩
  rcases Nat.lt_or_gt_of_ne hidx_ne with h01 | h10
  · refine ⟨idx0, idx1, Nat.le_trans hs0_sav hidx0_ge, h01, by omega, hidx1_lt, fun v hv => by
      rw [hidx0_eq, hidx1_eq, nat_xor1_div2, nat_xor1_div2]; exact hmi_iff v hv,
      by rw [hidx0_eq, hidx1_eq, nat_xor1_xor1, nat_xor1_xor1]; exact hpre.ent_c⟩
  · refine ⟨idx1, idx0, hidx1_ge, h10, hidx0_ge, hidx0_lt, fun v hv => by
      rw [hidx0_eq, hidx1_eq, nat_xor1_div2, nat_xor1_div2, or_comm]; exact hmi_iff v hv,
      by rw [hidx0_eq, hidx1_eq, nat_xor1_xor1, nat_xor1_xor1]; exact bb_entails_comm2 hpre.ent_c⟩

private theorem bb_analyze_clear_mrk2 {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {mrk_c : List (BitVec 8)} (hmc_len : mrk_c.length = h.max_vars.toNat)
    (hmc_dom : ∀ v < h.max_vars.toNat, mrk_c[v]?.getD 0#8 ≠ 0#8 →
      ∃ i, h.res_sz.toNat ≤ i ∧ i < h.trail_end.toNat ∧
        (vs.trail[i]?.getD 0#32).toNat / 2 = v) :
    let mrk_c2 := (mrk_c.set (c0.toNat / 2) 0#8).set (c1.toNat / 2) 0#8
    mrk_c2.length = h.max_vars.toNat ∧
    ∀ v < h.max_vars.toNat, mrk_c2[v]?.getD 0#8 ≠ 0#8 →
      ∃ i, h.res_sz.toNat ≤ i ∧ i < h.trail_end.toNat ∧
        (vs.trail[i]?.getD 0#32).toNat / 2 = v := by
  have hc0v : c0.toNat / 2 < mrk_c.length := by
    have := hpre.c0_lt; have := hpre.hdr_ok.cur_vars_le; omega
  have hc1v : c1.toNat / 2 < (mrk_c.set (c0.toNat / 2) 0#8).length := by
    rw [List.length_set]
    have := hpre.c1_lt; have := hpre.hdr_ok.cur_vars_le; omega
  refine ⟨by simp [hmc_len], fun v hv hnz => ?_⟩
  by_cases h1 : v = c1.toNat / 2
  · subst h1; rw [List.getElem?_set_self hc1v, Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm h1)] at hnz
    by_cases h0 : v = c0.toNat / 2
    · subst h0; rw [List.getElem?_set_self hc0v, Option.getD_some] at hnz
      exact absurd rfl hnz
    · rw [List.getElem?_set_ne (Ne.symm h0)] at hnz
      exact hmc_dom v hv hnz

private theorem bb_analyze_trace_nz_dom {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {t : BitVec 64} {mrk_t : List (BitVec 8)}
    {i1 i2 : Nat} (_hi1_ge : h.res_sz.toNat ≤ i1) (hi12 : i1 < i2) (hi2_lt : i2 < t.toNat)
    (ht_le : t.toNat ≤ h.trail_end.toNat)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 →
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2)
    (hm_znz : mrk_t[(vs.trail[t.toNat - 1]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) :
    t.toNat - 1 = i2 := by
  have hz_lt := hpre.trail_ok.trl_lits_lt (t.toNat - 1) (by omega)
  have hzv_lt : (vs.trail[t.toNat - 1]?.getD 0#32).toNat / 2 < h.max_vars.toNat := by
    have := hpre.hdr_ok.cur_vars_le; omega
  rcases hdom _ hzv_lt hm_znz with he1 | he2
  · have := hpre.trail_ok.trl_vars_nodup (t.toNat - 1) i1 (by omega) (by omega) he1
    omega
  · exact hpre.trail_ok.trl_vars_nodup (t.toNat - 1) i2 (by omega) (by omega) he2

private theorem bb_analyze_clear_mrk1_dom {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {mrk_t : List (BitVec 8)} (hmt_len : mrk_t.length = h.max_vars.toNat)
    {i1 i2 : Nat} (hi12 : i1 < i2) (hi2_lt : i2 < h.trail_end.toNat)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2) :
    let v2 := (vs.trail[i2]?.getD 0#32).toNat / 2
    let mrk1 := mrk_t.set v2 0#8
    mrk1.length = h.max_vars.toNat ∧
    ∀ v < h.max_vars.toNat, mrk1[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 := by
  intro v2 mrk1
  have hi2_lit := hpre.trail_ok.trl_lits_lt i2 hi2_lt
  have hv2_lt : v2 < h.max_vars.toNat := by have := hpre.hdr_ok.cur_vars_le; omega
  have hv2_mrk : v2 < mrk_t.length := by rw [hmt_len]; exact hv2_lt
  have hv1_ne_v2 : (vs.trail[i1]?.getD 0#32).toNat / 2 ≠ v2 := fun he => by
    have := hpre.trail_ok.trl_vars_nodup i1 i2 (by omega) hi2_lt he; omega
  refine ⟨by simp [mrk1, hmt_len], fun v hv => by
    dsimp only [mrk1]
    by_cases he : v = v2
    · subst he; rw [List.getElem?_set_self hv2_mrk, Option.getD_some]
      exact ⟨fun hne => absurd rfl hne, fun h => absurd h.symm hv1_ne_v2⟩
    · rw [List.getElem?_set_ne (Ne.symm he), hdom v hv]
      exact ⟨fun ho => ho.elim id fun h2 => absurd h2 he, Or.inl⟩⟩

private theorem bb_analyze_trace_res {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {t : BitVec 64} {mrk_t : List (BitVec 8)} (hmt_len : mrk_t.length = h.max_vars.toNat)
    (ht_le : t.toNat ≤ h.trail_end.toNat)
    {i1 i2 : Nat} (hi1_ge : h.res_sz.toNat ≤ i1) (hi12 : i1 < i2) (hi2_sav : saved ≤ i2)
    (hi2_lt : i2 < t.toNat) (hi2_eq : t.toNat - 1 = i2)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2)
    (hent2 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.trail[i1]?.getD 0#32).toNat ^^^ 1,
                  (vs.trail[i2]?.getD 0#32).toNat ^^^ 1]))
    {z rsn : BitVec 32} (hz_eq : z = vs.trail[t.toNat - 1]?.getD 0#32)
    (hrsn_eq : rsn = vs.reason[z.toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_ne_ff : rsn ≠ 0xFFFFFFFF#32) :
    let p_l := (rsn &&& pwLitMask) ^^^ 1#32
    let v2 := z.toNat / 2
    let mrk1 := mrk_t.set v2 0#8
    p_l.toNat < 2 * h.cur_vars.toNat ∧
    (mrk1[p_l.toNat / 2]?.getD 0#8 ≠ 0#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [p_l.toNat ^^^ 1])) ∧
    (mrk1[p_l.toNat / 2]?.getD 0#8 = 0#8 →
      ∃ j1 j2, h.res_sz.toNat ≤ j1 ∧ j1 < j2 ∧ saved ≤ j2 ∧ j2 < t.toNat - 1 ∧
        (∀ v < h.max_vars.toNat, (mrk1.set (p_l.toNat / 2) 1#8)[v]?.getD 0#8 ≠ 0#8 ↔
          v = (vs.trail[j1]?.getD 0#32).toNat / 2 ∨
          v = (vs.trail[j2]?.getD 0#32).toNat / 2) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(vs.trail[j1]?.getD 0#32).toNat ^^^ 1,
                      (vs.trail[j2]?.getD 0#32).toNat ^^^ 1])) := by
  intro p_l v2 mrk1
  have hi2_ne_sav : i2 ≠ saved := fun he => by
    have hrsn_get : vs.reason[(vs.trail[i2]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
      rw [← hi2_eq, ← hz_eq, hrsn_eq]
    rw [he, hpre.rsn_sav] at hrsn_get
    exact hrsn_ne_ff hrsn_get.symm
  have hi2_gt_s : saved < i2 := by omega
  obtain ⟨_, hnq_lt, hent_z, j, hj_ge, hj_lt, hj_eq⟩ :=
    (hpre.probe_seg.2.2 i2 (by omega) (by omega)).2 hi2_gt_s
  have hrsn_get : vs.reason[(vs.trail[i2]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    rw [← hi2_eq, ← hz_eq, hrsn_eq]
  rw [hrsn_get] at hnq_lt hent_z hj_eq
  have hp_eq : p_l.toNat = (vs.trail[j]?.getD 0#32).toNat := by
    dsimp only [p_l]; rw [bv32_xor1_toNat, hj_eq]
  have hp_lt : p_l.toNat < 2 * h.cur_vars.toNat := by
    rw [hp_eq]; exact hpre.trail_ok.trl_lits_lt j (by omega)
  have hpv_lt : p_l.toNat / 2 < h.max_vars.toNat := by
    have := hpre.hdr_ok.cur_vars_le; omega
  obtain ⟨hm1_len, hm1_iff⟩ := bb_analyze_clear_mrk1_dom hpre hmt_len hi12 (by omega) hdom
  have hm1_eq : mrk1 = mrk_t.set ((vs.trail[i2]?.getD 0#32).toNat / 2) 0#8 := by
    dsimp only [mrk1, v2]; rw [hz_eq, hi2_eq]
  have hent_res : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [p_l.toNat ^^^ 1, (vs.trail[i1]?.getD 0#32).toNat ^^^ 1]) := by
    refine backbone_resolve2 (bb_entails_comm2 hent2) ?_
    simpa [p_l, bv32_xor1_toNat, nat_xor1_xor1] using hent_z
  refine ⟨hp_lt, fun hm1_pnz => ?_, fun hm1_pz => ?_⟩
  · rw [hm1_eq] at hm1_pnz
    have hj_eq_i1 : j = i1 := hpre.trail_ok.trl_vars_nodup j i1 (by omega) (by omega) (by
      rw [← hp_eq]; exact (hm1_iff _ hpv_lt).mp hm1_pnz)
    have hp_eq_i1 : (vs.trail[i1]?.getD 0#32).toNat = p_l.toNat := by
      rw [← hj_eq_i1, hp_eq]
    exact backbone_collapse_eq (by rwa [hp_eq_i1] at hent_res)
  · have hj_ne_i1 : j ≠ i1 := fun he => by
      subst he
      have hnz := (hm1_iff _ hpv_lt).mpr (by rw [hp_eq])
      rw [← hm1_eq] at hnz
      exact hnz hm1_pz
    have hm1_pv : p_l.toNat / 2 < mrk1.length := by rw [hm1_eq, hm1_len]; exact hpv_lt
    have hm2_iff : ∀ v < h.max_vars.toNat,
        (mrk1.set (p_l.toNat / 2) 1#8)[v]?.getD 0#8 ≠ 0#8 ↔
          v = (vs.trail[j]?.getD 0#32).toNat / 2 ∨
          v = (vs.trail[i1]?.getD 0#32).toNat / 2 := fun v hv => by
      by_cases he : v = p_l.toNat / 2
      · subst he; rw [List.getElem?_set_self hm1_pv, Option.getD_some]
        exact ⟨fun _ => Or.inl (by rw [hp_eq]), fun _ => by decide⟩
      · rw [List.getElem?_set_ne (Ne.symm he), hm1_eq, hm1_iff v hv]
        exact ⟨Or.inr, fun ho => ho.elim (fun h_eq => absurd (by rw [hp_eq]; exact h_eq) he) id⟩
    rcases Nat.lt_or_gt_of_ne hj_ne_i1 with hji | hij
    · exact ⟨j, i1, Nat.le_trans hpre.saved0_le hj_ge, hji, by omega, by omega, hm2_iff,
        by rwa [hp_eq] at hent_res⟩
    · exact ⟨i1, j, hi1_ge, hij, hj_ge, by omega,
        fun v hv => by rw [or_comm]; exact hm2_iff v hv,
        bb_entails_comm2 (by rwa [hp_eq] at hent_res)⟩

private theorem bb_analyze_clear_grp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {c0 c1 : BitVec 32} {saved : Nat}
    {hp : BitVec 64} {R : Mem 64 → Prop} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {t_c : BitVec 64} {res : BitVec 32} {mrk_c : List (BitVec 8)} {m_cl : Mem 64}
    (hout : BbAnalyzeOutInv F_cur h vs hp R (t_c, res, mrk_c) m_cl)
    (hQ : ∀ (uip : BitVec 32) (mrk' : List (BitVec 8)) (m' : Mem 64),
      BbAnalyzePost F_cur h uip mrk' →
      (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk' } ⋆ R) m' →
      Q (uip, ()) m') :
    wp Γ Q X
      (Expr.let_ (op2 (.lshr i32) (Arg.var c0) (Arg.imm 1)) fun p_1 =>
        Expr.let_ (op1 (.zext 32 64) (Arg.var p_1.1)) fun p_2 =>
          Expr.let_ (op2 (.add i64) (Arg.var h.mark) (Arg.var p_2.1)) fun p_3 =>
            Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0)) fun p_4 =>
              Expr.store (Arg.var p_4.1) (Arg.var p_3.1)
                (Expr.let_ (op2 (.lshr i32) (Arg.var c1) (Arg.imm 1)) fun p_5 =>
                  Expr.let_ (op1 (.zext 32 64) (Arg.var p_5.1)) fun p_6 =>
                    Expr.let_ (op2 (.add i64) (Arg.var h.mark) (Arg.var p_6.1)) fun p_7 =>
                      Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0)) fun p_8 =>
                        Expr.store (Arg.var p_8.1) (Arg.var p_7.1)
                          (Expr.group (sig := [[i64]])
                            (fun Js => Blocks.cons (fun p_9 =>
                              Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p_10 =>
                                Expr.load i64 (Arg.var p_10.1) fun ld =>
                                  Expr.let_ (op2 (.cmp .ult i64 .bool (by decide))
                                      (Arg.var p_9.1) (Arg.var ld)) fun p_11 =>
                                    Expr.jnz (Arg.var p_11.1)
                                      (Expr.let_ (op2 (.mul i64) (Arg.var p_9.1) (Arg.imm 4))
                                        fun p =>
                                        Expr.let_ (op2 (.add i64) (Arg.var h.trail) (Arg.var p.1))
                                          fun p =>
                                          Expr.load i32 (Arg.var p.1) fun ld =>
                                            Expr.let_ (op2 (.lshr i32) (Arg.var ld) (Arg.imm 1))
                                              fun p =>
                                              Expr.let_ (op1 (.zext 32 64) (Arg.var p.1)) fun p =>
                                                Expr.let_ (op2 (.add i64) (Arg.var h.mark)
                                                    (Arg.var p.1)) fun p =>
                                                  Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0))
                                                    fun p_12 =>
                                                    Expr.store (Arg.var p_12.1) (Arg.var p.1)
                                                      (Expr.let_ (op2 (.add i64) (Arg.var p_9.1)
                                                          (Arg.imm 1)) fun p_13 =>
                                                        Expr.jump Js.1 (Arg.var p_13.1, ())))
                                      (Expr.ret (Arg.var res, ()))) Blocks.nil)
                            (fun Js => Expr.jump Js.1 (Arg.var h.res_sz, ()))))) m_cl := by
  simp only [op1_eq_mk, op2_eq_mk]
  rcases hout with ⟨hmc_len, hmc_dom, hres_ok, hm_cl⟩
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre.hdr_ok.cur_vars_le
  have hte := hpre.hdr_ok.trail_end_le
  have htrl_len : vs.trail.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .trail (by decide)
  have hc0_lt := hpre.c0_lt
  have hc1_lt := hpre.c1_lt
  have hc0v : (BitVec.setWidth 64 (c0 >>> 1#32)).toNat = c0.toNat / 2 := by
    rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]
  have hc1v : (BitVec.setWidth 64 (c1 >>> 1#32)).toNat = c1.toNat / 2 := by
    rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]
  have hc0_mc : (BitVec.setWidth 64 (c0 >>> 1#32)).toNat < mrk_c.length := by
    rw [hmc_len, hc0v]; omega
  have hc1_mc : (BitVec.setWidth 64 (c1 >>> 1#32)).toNat <
      (mrk_c.set (BitVec.setWidth 64 (c0 >>> 1#32)).toNat 0#8).length := by
    rw [List.length_set, hmc_len, hc1v]; omega
  rw [bb_analyze_arr_congr] at hm_cl
  sym =>
    fsteps_nogrp
    ftactic =>
      obtain ⟨hmc2_len, hmc2_dom⟩ := bb_analyze_clear_mrk2 hpre hmc_len hmc_dom
      let mrk_c2 := (mrk_c.set (c0.toNat / 2) 0#8).set (c1.toNat / 2) 0#8
      have hmc2_eq :
          ((mrk_c.set (BitVec.setWidth 64 (c0 >>> 1#32)).toNat 0#8).set
            (BitVec.setWidth 64 (c1 >>> 1#32)).toNat 0#8) = mrk_c2 := by
        rw [hc0v, hc1v]
      refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
        (fun st => h.trail_end.toNat - st.1.toNat) (BbAnalyzeClearInv h vs hp R) ?_ ?_
      · intro Jk hJk
        refine hJk (h.res_sz, mrk_c2) _
          ⟨hmc2_len, Nat.le_refl _,
           by have := hpre.saved0_le; have := hpre.probe_seg.1; omega, hmc2_dom, ?_⟩
        rw [bb_analyze_arr_congr, ← hmc2_eq]
        subst_vars; framecalc
      · rintro Jk ⟨k, mrk_k⟩ mk ⟨hmk_len, hk_ge, hk_le, hmk_dom, hmk⟩ ihk
        rw [Blocks.get_here]
        rw [bb_analyze_arr_congr] at hmk
        sym =>
          fstep; fstep; fstep; fstep
          · ftactic =>
              have hk_lt : k.toNat < h.trail_end.toNat := by omega
              have hk_idx : k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = k.toNat :=
                bb_analyze_idx4 k (by omega)
              have hzk_lt := hpre.trail_ok.trl_lits_lt k.toNat hk_lt
              have hk_trl : k.toNat < vs.trail.length := by omega
              have hzk_trl : k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.trail.length := by
                rw [hk_idx]; exact hk_trl
              have hzk_mrk :
                  (BitVec.setWidth 64 (vs.trail[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hzk_trl
                    >>> 1#32)).toNat < mrk_k.length := by
                rw [bv32_setWidth64_toNat, bv32_lshr1_toNat, hmk_len]
                have h1 : vs.trail[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hzk_trl =
                    vs.trail[k.toNat]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem hk_trl, Option.getD_some]
                  congr 1
                rw [h1]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
                    bb_analyze_add1 (by omega)
                  have hzk_eq :
                      vs.trail[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hzk_trl =
                        vs.trail[k.toNat]?.getD 0#32 := by
                    rw [List.getElem?_eq_getElem hk_trl, Option.getD_some]
                    congr 1
                  let zk := vs.trail[k.toNat]?.getD 0#32
                  let mrk_k1 := mrk_k.set (zk.toNat / 2) 0#8
                  have hmk1_eq :
                      mrk_k.set
                        (BitVec.setWidth 64
                          (vs.trail[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hzk_trl >>>
                            1#32)).toNat 0#8 = mrk_k1 := by
                    dsimp only [mrk_k1, zk]
                    rw [hzk_eq, bv32_setWidth64_toNat, bv32_lshr1_toNat]
                  refine ihk (k + 1#64, mrk_k1) _ (by dsimp only; omega)
                    ⟨by simp [mrk_k1, hmk_len], by omega, by omega,
                     fun v hv hnz => ?_, ?_⟩
                  · have hv_ne_k : v ≠ zk.toNat / 2 := fun he => by
                      subst he
                      have hzv_k : zk.toNat / 2 < mrk_k.length := by rw [hmk_len]; omega
                      rw [List.getElem?_set_self hzv_k, Option.getD_some] at hnz
                      exact hnz rfl
                    rw [List.getElem?_set_ne hv_ne_k.symm] at hnz
                    obtain ⟨i, hi1, hi2, hieq⟩ := hmk_dom v hv hnz
                    have hi_ne_k : i ≠ k.toNat := fun he => by
                      subst he; exact hv_ne_k hieq.symm
                    exact ⟨i, by omega, hi2, hieq⟩
                  · rw [bb_analyze_arr_congr, ← hmk1_eq]
                    subst_vars; framecalc
          · ftactic =>
              have hk_eq : k.toNat = h.trail_end.toNat := by omega
              refine hQ res mrk_k mk
                ⟨hmk_len, fun v hv => Classical.byContradiction fun hnz => by
                  obtain ⟨i, hi1, hi2, _⟩ := hmk_dom v hv hnz; omega, hres_ok⟩ ?_
              rw [bb_analyze_arr_congr]; exact hmk

private theorem bb_analyze_trace_res_grp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {c0 c1 : BitVec 32} {saved : Nat}
    {hp t t' : BitVec 64} {R : Mem 64 → Prop} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {mrk_t pk : List (BitVec 8)} (hmt_len : mrk_t.length = h.max_vars.toNat)
    (ht_le : t.toNat ≤ h.trail_end.toNat)
    {i1 i2 : Nat} (hi1_ge : h.res_sz.toNat ≤ i1) (hi12 : i1 < i2) (hi2_sav : saved ≤ i2)
    (hi2_lt : i2 < t.toNat) (hi2_eq : t.toNat - 1 = i2)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2)
    (hent2 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.trail[i1]?.getD 0#32).toNat ^^^ 1,
                  (vs.trail[i2]?.getD 0#32).toNat ^^^ 1]))
    {z rsn rsn_raw : BitVec 32} (hz_eq : z = vs.trail[t.toNat - 1]?.getD 0#32)
    (hrsn_eq : rsn = vs.reason[z.toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_raw_eq : rsn_raw = rsn) (hrsn_ne_ff : rsn ≠ 0xFFFFFFFF#32)
    (ht'_eq : t' = t - 1#64)
    (hpk_eq : pk = mrk_t.set (z.toNat / 2) 0#8)
    {mpk : Mem 64}
    (hmpk :
      (Eq (h.At hp) ⋆ array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.trail vs.trail ⋆ array (t := i8) h.mark pk ⋆ R) mpk)
    {B : Cont [i64, i32]} {L : Cont [i64]}
    (hB : ∀ st m'', BbAnalyzeOutInv F_cur h vs hp R st m'' → B (st.1, st.2.1, ()) m'')
    (hL : ∀ st' m'', st'.1.toNat < t.toNat →
      BbAnalyzeTraceInv F_cur h vs hp saved R st' m'' → L (st'.1, ()) m'') :
    wp Γ Q X
      (Expr.let_ (op2 (.and i32) (Arg.var rsn_raw) (Arg.imm 2147483647)) fun p =>
        Expr.let_ (op2 (.xor i32) (Arg.var p.1) (Arg.imm 1)) fun p =>
          Expr.let_ (op2 (.lshr i32) (Arg.var p.1) (Arg.imm 1)) fun p_1 =>
            Expr.let_ (op1 (.zext 32 64) (Arg.var p_1.1)) fun p_2 =>
              Expr.let_ (op2 (.add i64) (Arg.var h.mark) (Arg.var p_2.1)) fun p_3 =>
                Expr.load i8 (Arg.var p_3.1) fun ld =>
                  Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0)) fun p_4 =>
                    Expr.let_ (op1 (.zext 8 32) (Arg.var ld)) fun p_5 =>
                      Expr.let_ (op1 (.zext 8 32) (Arg.var p_4.1)) fun p_6 =>
                        Expr.let_ (op2 (.cmp .ne i32 .bool (by decide))
                            (Arg.var p_5.1) (Arg.var p_6.1)) fun p_7 =>
                          Expr.jnz (Arg.var p_7.1)
                            (Expr.jump B (Arg.var t', Arg.var p.1, ()))
                            (Expr.let_ (op1 (.zext 32 64) (Arg.var p_1.1)) fun p =>
                              Expr.let_ (op2 (.add i64) (Arg.var h.mark) (Arg.var p.1)) fun p =>
                                Expr.let_ (op1 (.trunc 32 8) (Arg.imm 1)) fun p_8 =>
                                  Expr.store (Arg.var p_8.1) (Arg.var p.1)
                                    (Expr.jump L (Arg.var t', ())))) mpk := by
  simp only [op1_eq_mk, op2_eq_mk]
  subst rsn_raw; subst pk; subst t'
  have hcv := hpre.hdr_ok.cur_vars_le
  have hte := hpre.hdr_ok.trail_end_le
  have ht_gt : h.res_sz.toNat < t.toNat := by omega
  have htsub : (t - 1#64).toNat = t.toNat - 1 :=
    bb_analyze_sub1 (by omega)
  obtain ⟨hm1_len, hm1_iff⟩ := bb_analyze_clear_mrk1_dom hpre hmt_len hi12 (by omega) hdom
  have hm1_eq :
      mrk_t.set (z.toNat / 2) 0#8 = mrk_t.set ((vs.trail[i2]?.getD 0#32).toNat / 2) 0#8 := by
    rw [hz_eq, hi2_eq]
  have hmrk1_iff : ∀ v < h.max_vars.toNat,
      (mrk_t.set (z.toNat / 2) 0#8)[v]?.getD 0#8 ≠ 0#8 ↔
        v = (vs.trail[i1]?.getD 0#32).toNat / 2 := by
    rw [hm1_eq]; exact hm1_iff
  obtain ⟨hp_lt, hp_uip, hp_step⟩ := bb_analyze_trace_res hpre hmt_len ht_le hi1_ge hi12 hi2_sav
    hi2_lt hi2_eq hdom hent2 hz_eq hrsn_eq hrsn_ne_ff
  let p_l := (rsn &&& 2147483647#32) ^^^ 1#32
  have hp_lt' : p_l.toNat < 2 * h.cur_vars.toNat := hp_lt
  have hpv_lt : p_l.toNat / 2 < h.max_vars.toNat := by
    dsimp only [p_l] at hp_lt' ⊢; omega
  have hpv_mrk :
      (((rsn &&& 2147483647#32) ^^^ 1#32) >>> 1#32).toNat <
        (mrk_t.set (z.toNat / 2) 0#8).length := by
    rw [List.length_set, hmt_len, bv32_lshr1_toNat]
    exact hpv_lt
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm1_pnz : (mrk_t.set (z.toNat / 2) 0#8)[p_l.toNat / 2]?.getD 0#8 ≠ 0#8 := fun h0 => by
          have hne :
              ((mrk_t.set (z.toNat / 2) 0#8)[
                (((rsn &&& 2147483647#32) ^^^ 1#32) >>> 1#32).toNat]'hpv_mrk).setWidth 32 ≠
                0#32 := by assumption
          apply hne; apply (bv8_zext32_eq0 _).mpr
          have h1 :
              ((mrk_t.set (z.toNat / 2) 0#8)[
                (((rsn &&& 2147483647#32) ^^^ 1#32) >>> 1#32).toNat]'hpv_mrk) =
                (mrk_t.set (z.toNat / 2) 0#8)[p_l.toNat / 2]'(by
                  rw [List.length_set, hmt_len]; exact hpv_lt) := by
            congr 1
          rw [List.getElem?_eq_getElem (by rw [List.length_set, hmt_len]; exact hpv_lt),
            Option.getD_some] at h0
          rw [h1, h0]
        refine hB (t - 1#64, p_l, mrk_t.set (z.toNat / 2) 0#8) _
          ⟨by simp [hmt_len],
           fun v hv hnz => ⟨i1, hi1_ge, by omega, ((hmrk1_iff v hv).mp hnz).symm⟩,
           fun _ => ⟨hp_lt', hp_uip hm1_pnz⟩, ?_⟩
        rw [bb_analyze_arr_congr]; framecalc
    · ftactic =>
        have hm1_pz : (mrk_t.set (z.toNat / 2) 0#8)[p_l.toNat / 2]?.getD 0#8 = 0#8 := by
          have h0 :
              ((mrk_t.set (z.toNat / 2) 0#8)[
                (((rsn &&& 2147483647#32) ^^^ 1#32) >>> 1#32).toNat]'hpv_mrk).setWidth 32 =
                0#32 := by assumption
          have h0' := (bv8_zext32_eq0 _).mp h0
          have h1 :
              (mrk_t.set (z.toNat / 2) 0#8)[p_l.toNat / 2]'(by
                rw [List.length_set, hmt_len]; exact hpv_lt) =
                ((mrk_t.set (z.toNat / 2) 0#8)[
                  (((rsn &&& 2147483647#32) ^^^ 1#32) >>> 1#32).toNat]'hpv_mrk) := by
            congr 1
          rw [List.getElem?_eq_getElem (by rw [List.length_set, hmt_len]; exact hpv_lt),
            Option.getD_some, h1, h0']
        obtain ⟨j1, j2, hj1_ge, hj12, hj2_sav, hj2_lt, hj_dom, hj_ent⟩ := hp_step hm1_pz
        let mrk2 := (mrk_t.set (z.toNat / 2) 0#8).set (p_l.toNat / 2) 1#8
        have hm2_eq :
            (mrk_t.set (z.toNat / 2) 0#8).set
              (((rsn &&& 2147483647#32) ^^^ 1#32) >>> 1#32).toNat 1#8 = mrk2 := by
          dsimp only [mrk2]; rw [bv32_lshr1_toNat]
        refine hL (t - 1#64, mrk2) _ (by dsimp only; omega)
          ⟨by simp [mrk2, hmt_len], by omega, by omega,
           ⟨j1, j2, hj1_ge, hj12, hj2_sav, by omega, hj_dom, hj_ent⟩, ?_⟩
        rw [bb_analyze_arr_congr, ← hm2_eq]
        subst_vars; framecalc

/-- FrameCalc WP soundness proof for `kissat_backbone_analyze`. -/
public theorem kissat_backbone_analyze_wp (Γ : Env) :
    ∀ a m Q X, backboneAnalyzeSpec a m Q X →
      Func.wp Γ kissat_backbone_analyze_body a m Q X := by
  rintro ⟨hp, c0, c1, saved, ⟨⟩⟩ m0 Q X ⟨F_cur, h, vs, R, hpre, hm0, hQ⟩
  rw [arrSet_bbAnalyze] at hm0
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hpre.hdr_ok.cur_vars_le
  have hte := hpre.hdr_ok.trail_end_le
  have hlvl_len : vs.level.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .level (by decide)
  have hrsns_len : vs.reason.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .trail (by decide)
  have hmrk_len : vs.mark.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .mark (by decide)
  have hc0_lt := hpre.c0_lt
  have hc1_lt := hpre.c1_lt
  have hc0v : (BitVec.setWidth 64 (c0 >>> 1#32)).toNat = c0.toNat / 2 := by
    rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]
  have hc1v : (BitVec.setWidth 64 (c1 >>> 1#32)).toNat = c1.toNat / 2 := by
    rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]
  have hc0_idx : (BitVec.setWidth 64 (c0 >>> 1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      c0.toNat / 2 := by rw [hc0v]; exact bb_analyze_idx4 ⟨c0.toNat / 2, by omega⟩ (by simp; omega)
  have hc1_idx : (BitVec.setWidth 64 (c1 >>> 1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      c1.toNat / 2 := by rw [hc1v]; exact bb_analyze_idx4 ⟨c1.toNat / 2, by omega⟩ (by simp; omega)
  obtain ⟨idx0, hidx0_ge, hidx0_lt, hidx0_eq⟩ := hpre.idx0_ex
  unfold Func.wp kissat_backbone_analyze_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlv1_0 : (vs.level[c1.toNat / 2]?.getD 0#32).toNat = 0 := by
          have h1 : vs.level[(c1 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega) = 0#32 := by
            assumption
          have h2 : (vs.level[c1.toNat / 2]'(by omega)).toNat =
              (vs.level[(c1 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega)).toNat := by
            congr 1
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, h2, h1]; rfl
        have hc1_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1]) := by
          rcases hpre.idx1_ex with ⟨_, h1⟩ | ⟨idx1, hidx1_lt, hidx1_eq⟩
          · exact h1
          · have h1 := hpre.trail_ok.l0_entails idx1 hidx1_lt
              (by rw [hidx1_eq, nat_xor1_div2]; exact hlv1_0)
            rwa [hidx1_eq] at h1
        refine hQ (c0 ^^^ 1#32) vs.mark _
          ⟨hmrk_len, hpre.trail_ok.mrk_zero, fun _ =>
            ⟨by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hc0_lt,
             by rw [bv32_xor1_toNat, nat_xor1_xor1]
                exact backbone_resolve_l0 hpre.ent_c hc1_ent⟩⟩ ?_
        rw [arrSet_bbAnalyze]; exact hm0
    · ftactic =>
        have hlv0_0 : (vs.level[c0.toNat / 2]?.getD 0#32).toNat = 0 := by
          have h1 : vs.level[(c0 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega) = 0#32 := by
            assumption
          have h2 : (vs.level[c0.toNat / 2]'(by omega)).toNat =
              (vs.level[(c0 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega)).toNat := by
            congr 1
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, h2, h1]; rfl
        have hc0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat ^^^ 1]) := by
          have h1 := hpre.trail_ok.l0_entails idx0 hidx0_lt
            (by rw [hidx0_eq, nat_xor1_div2]; exact hlv0_0)
          rwa [hidx0_eq] at h1
        refine hQ (c1 ^^^ 1#32) vs.mark _
          ⟨hmrk_len, hpre.trail_ok.mrk_zero, fun _ =>
            ⟨by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hc1_lt,
             by rw [bv32_xor1_toNat, nat_xor1_xor1]
                exact backbone_resolve_l0 (bb_entails_comm2 hpre.ent_c) hc0_ent⟩⟩ ?_
        rw [arrSet_bbAnalyze]; exact hm0
    · ftactic =>
        have hce : c0 = c1 := by assumption
        subst hce
        refine hQ (c0 ^^^ 1#32) vs.mark _
          ⟨hmrk_len, hpre.trail_ok.mrk_zero, fun _ =>
            ⟨by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hc0_lt,
             by rw [bv32_xor1_toNat, nat_xor1_xor1]; exact backbone_collapse_eq hpre.ent_c⟩⟩ ?_
        rw [arrSet_bbAnalyze]; exact hm0
    · ftactic =>
        have hlv1_ne : vs.level[(c1 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega) ≠ 0#32 := by
          assumption
        have hc_ne : c0 ≠ c1 := by assumption
        rcases hpre.idx1_ex with ⟨hlv1_z, _⟩ | ⟨idx1, hidx1_lt, hidx1_eq⟩
        · have h2 : (vs.level[(c1 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega)).toNat =
              (vs.level[c1.toNat / 2]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
          exact absurd (BitVec.eq_of_toNat_eq (h2.trans hlv1_z : _ = (0#32).toNat)) hlv1_ne
        have hidx1_ge : h.res_sz.toNat ≤ idx1 :=
          Classical.byContradiction fun hlt => by
            have h1 := hpre.trail_ok.saved0_lvl0 idx1 (Nat.lt_of_not_le hlt)
            have h2 : (vs.level[(c1 >>> 1#32).toNat]'(by rw [bv32_lshr1_toNat]; omega)).toNat =
                (vs.level[c1.toNat / 2]'(by omega)).toNat := by
              congr 1
            rw [hidx1_eq, nat_xor1_div2, List.getElem?_eq_getElem (by omega),
              Option.getD_some, ← h2] at h1
            exact hlv1_ne (BitVec.eq_of_toNat_eq h1)
        have hidx_ne : idx0 ≠ idx1 := fun he => by
          subst he
          have h1 := congrArg (· ^^^ 1) (hidx0_eq.symm.trans hidx1_eq)
          rw [nat_xor1_xor1, nat_xor1_xor1] at h1
          exact hc_ne (BitVec.eq_of_toNat_eq h1)
        refine wp_while_break_state
          (fun st : BitVec 64 × BitVec 32 × List (BitVec 8) => (st.1, st.2.1, ()))
          (BbAnalyzeOutInv F_cur h vs hp R)
          (fun st : BitVec 64 × List (BitVec 8) => (st.1, ()))
          (fun st => st.1.toNat) (BbAnalyzeTraceInv F_cur h vs hp saved.toNat R) ?_ ?_ ?_
        · rintro B ⟨t_c, res, mrk_c⟩ m_cl hout
          rw [Blocks.get_here]
          exact bb_analyze_clear_grp hpre hout hQ
        · intro B L ⟨t, mrk_t⟩ mt hB hL ⟨hmt_len, ht_ge, ht_le, ⟨i1, i2, hi1_ge, hi12,
              hi2_sav, hi2_lt, hdom, hent2⟩, hmt⟩
          rw [Blocks.get_here]
          rw [bb_analyze_arr_congr] at hmt
          sym =>
            fstep; fstep
            · ftactic =>
                have ht_gt : h.res_sz.toNat < t.toNat := by omega
                have ht_sub : (t - 1#64).toNat = t.toNat - 1 :=
                  bb_analyze_sub1 (by omega)
                have ht1_trl_n : t.toNat - 1 < vs.trail.length := by omega
                have ht1_idx : (t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = t.toNat - 1 := by
                  rw [bb_analyze_idx4 (t - 1#64) (by omega), ht_sub]
                have ht1_trl : (t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.trail.length := by
                  rw [ht1_idx]; exact ht1_trl_n
                have hz_get : vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl =
                    vs.trail[t.toNat - 1]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem ht1_trl_n, Option.getD_some]
                  congr 1
                let z := vs.trail[t.toNat - 1]?.getD 0#32
                have hz_lt := hpre.trail_ok.trl_lits_lt (t.toNat - 1) (by omega)
                have hzv_lt : (vs.trail[t.toNat - 1]?.getD 0#32).toNat / 2 < h.max_vars.toNat := by
                  omega
                have hzv_mrk_n : z.toNat / 2 < mrk_t.length := by rw [hmt_len]; exact hzv_lt
                have hzv_rsn_n : z.toNat / 2 < vs.reason.length := by rw [hrsns_len]; exact hzv_lt
                have hzv_mrk :
                    (BitVec.setWidth 64
                      (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                        1#32)).toNat < mrk_t.length := by
                  rw [bv32_setWidth64_toNat, bv32_lshr1_toNat, hz_get]; exact hzv_mrk_n
                have hzv_idx :
                    (BitVec.setWidth 64
                      (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                        1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = z.toNat / 2 := by
                  rw [bb_analyze_idx4 _
                      (by rw [bv32_setWidth64_toNat, bv32_lshr1_toNat, hz_get]; omega),
                    bv32_setWidth64_toNat, bv32_lshr1_toNat, hz_get]
                have hzv_rsn :
                    (BitVec.setWidth 64
                      (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                        1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.reason.length := by
                  rw [hzv_idx]; exact hzv_rsn_n
                sym =>
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  fstep; fstep; fstep
                  · ftactic =>
                      have hm_z0_bv :
                          mrk_t[(BitVec.setWidth 64
                            (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                              1#32)).toNat]'hzv_mrk = 0#8 := by
                        exact (bv8_zext32_eq0 _).mp (by assumption)
                      have hm_z0 : mrk_t[z.toNat / 2]?.getD 0#8 = 0#8 := by
                        have h1 : mrk_t[z.toNat / 2]'hzv_mrk_n =
                            mrk_t[(BitVec.setWidth 64
                              (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                                1#32)).toNat]'hzv_mrk := by
                          congr 1; rw [bv32_setWidth64_toNat, bv32_lshr1_toNat, hz_get]
                        rw [List.getElem?_eq_getElem hzv_mrk_n, Option.getD_some, h1, hm_z0_bv]
                      have hi2_ne : i2 ≠ t.toNat - 1 := fun he => by
                        have hnz : mrk_t[z.toNat / 2]?.getD 0#8 ≠ 0#8 :=
                          (hdom _ hzv_lt).mpr (Or.inr (by rw [he]))
                        exact hnz hm_z0
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hL (t - 1#64, mrk_t) mt (by dsimp only; omega)
                            ⟨hmt_len, by omega, by omega,
                             ⟨i1, i2, hi1_ge, hi12, hi2_sav, by omega, hdom, hent2⟩, ?_⟩
                          rw [bb_analyze_arr_congr]; exact hmt
                  · ftactic =>
                      have hm_znz : mrk_t[z.toNat / 2]?.getD 0#8 ≠ 0#8 := fun h0 => by
                        have h1 :
                            (mrk_t[(BitVec.setWidth 64
                              (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                                1#32)).toNat]'hzv_mrk).setWidth 32 ≠ 0#32 := by assumption
                        apply h1; apply (bv8_zext32_eq0 _).mpr
                        have h2 :
                            mrk_t[(BitVec.setWidth 64
                              (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                                1#32)).toNat]'hzv_mrk =
                              mrk_t[z.toNat / 2]'hzv_mrk_n := by
                          congr 1; rw [bv32_setWidth64_toNat, bv32_lshr1_toNat, hz_get]
                        rw [List.getElem?_eq_getElem hzv_mrk_n, Option.getD_some] at h0
                        rw [h2, h0]
                      have hi2_eq : t.toNat - 1 = i2 :=
                        bb_analyze_trace_nz_dom hpre hi1_ge hi12 hi2_lt ht_le
                          (fun v hv => (hdom v hv).mp) hm_znz
                      obtain ⟨hm1_len, hm1_iff⟩ :=
                        bb_analyze_clear_mrk1_dom hpre hmt_len hi12
                          (Nat.lt_of_lt_of_le hi2_lt ht_le) hdom
                      let mrk1 := mrk_t.set (z.toNat / 2) 0#8
                      have hmrk1_eq :
                          mrk_t.set
                            (BitVec.setWidth 64
                              (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                                1#32)).toNat 0#8 = mrk1 := by
                        dsimp only [mrk1, z]; rw [bv32_setWidth64_toNat, bv32_lshr1_toNat, hz_get]
                      have hmrk1_iff : ∀ v < h.max_vars.toNat, mrk1[v]?.getD 0#8 ≠ 0#8 ↔
                          v = (vs.trail[i1]?.getD 0#32).toNat / 2 := by
                        dsimp only [mrk1, z]; rw [hi2_eq]; exact hm1_iff
                      let rsn := vs.reason[z.toNat / 2]?.getD 0xFFFFFFFF#32
                      have hrsn_eq :
                          vs.reason[(BitVec.setWidth 64
                            (vs.trail[(t - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'ht1_trl >>>
                              1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hzv_rsn = rsn := by
                        dsimp only [rsn, z]
                        rw [List.getElem?_eq_getElem hzv_rsn_n, Option.getD_some]
                        congr 1
                      sym =>
                        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                        · ftactic =>
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hB (t - 1#64, 0xFFFFFFFF#32, mrk1) _
                                  ⟨by simp [mrk1, hmt_len],
                                   fun v hv hnz => ⟨i1, hi1_ge, Nat.lt_trans hi12
                                     (Nat.lt_of_lt_of_le hi2_lt ht_le),
                                     ((hmrk1_iff v hv).mp hnz).symm⟩,
                                   fun hc => absurd rfl hc, ?_⟩
                                rw [bb_analyze_arr_congr, ← hmrk1_eq]
                                subst_vars; framecalc
                        · ftactic =>
                            sym =>
                              fstep; fstep; fstep
                              · ftactic =>
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine hB (t - 1#64, 0xFFFFFFFF#32, mrk1) _
                                        ⟨by simp [mrk1, hmt_len],
                                         fun v hv hnz => ⟨i1, hi1_ge, Nat.lt_trans hi12
                                           (Nat.lt_of_lt_of_le hi2_lt ht_le),
                                           ((hmrk1_iff v hv).mp hnz).symm⟩,
                                         fun hc => absurd rfl hc, ?_⟩
                                      rw [bb_analyze_arr_congr, ← hmrk1_eq]
                                      subst_vars; framecalc
                              · ftactic =>
                                  have hzv_raw : (z >>> 1).toNat = z.toNat / 2 := bv32_lshr1_toNat z
                                  have htr_hc :
                                      (2 ^ 64 - 1 % 2 ^ 64 + t.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                                        2 ^ 64 / 4 = t.toNat - 1 :=
                                    bb_analyze_sub1_idx4 (Nat.lt_of_le_of_lt (Nat.zero_le _) ht_gt)
                                      (by omega)
                                  have hz_hc :
                                      vs.trail[(2 ^ 64 - 1 % 2 ^ 64 + t.toNat) % 2 ^ 64 *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                                          by rw [htr_hc]; exact ht1_trl_n) = z := by
                                    dsimp only [z]
                                    rw [List.getElem?_eq_getElem ht1_trl_n, Option.getD_some]
                                    congr 1
                                  have hrsn_hc :
                                      vs.reason[(vs.trail[(2 ^ 64 - 1 % 2 ^ 64 + t.toNat) %
                                        2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                                          by rw [htr_hc]; exact ht1_trl_n) >>> 1).toNat]'(by
                                            rw [hz_hc, hzv_raw]; exact hzv_rsn_n) = rsn := by
                                    dsimp only [rsn]
                                    rw [List.getElem?_eq_getElem hzv_rsn_n, Option.getD_some]
                                    congr 1; rw [hz_hc, hzv_raw]
                                  have hrsn_ne_ff : rsn ≠ 0xFFFFFFFF#32 := fun h0 => by
                                    have h1 :
                                        ¬vs.reason[(vs.trail[(2 ^ 64 - 1 % 2 ^ 64 + t.toNat) %
                                          2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                                            by rw [htr_hc]; exact ht1_trl_n) >>> 1).toNat]'(by
                                              rw [hz_hc, hzv_raw]; exact hzv_rsn_n) =
                                          4294967295#32 := by assumption
                                    exact h1 (hrsn_hc.trans h0)
                                  have hmul_raw : ((t - 1#64) * 4#64).toNat / 4 = t.toNat - 1 := by
                                    rw [bb_analyze_mul4_div4 (by rw [ht_sub]; omega),
                                      ht_sub]
                                  have hz_raw :
                                      vs.trail[((t - 1#64) * 4#64).toNat / 4]'(
                                        by rw [hmul_raw]; exact ht1_trl_n) = z := by
                                    dsimp only [z]
                                    rw [List.getElem?_eq_getElem ht1_trl_n, Option.getD_some]
                                    congr 1
                                  have hrsn_raw :
                                      vs.reason[(vs.trail[((t - 1#64) * 4#64).toNat / 4]'(
                                        by rw [hmul_raw]; exact ht1_trl_n) >>> 1).toNat]'(by
                                          rw [hz_raw, hzv_raw]; exact hzv_rsn_n) = rsn := by
                                    dsimp only [rsn]
                                    rw [List.getElem?_eq_getElem hzv_rsn_n, Option.getD_some]
                                    congr 1; rw [hz_raw, hzv_raw]
                                  have hpk_eq :
                                      mrk_t.set (vs.trail[((t - 1#64) * 4#64).toNat / 4]'(
                                        by rw [hmul_raw]; exact ht1_trl_n) >>> 1).toNat 0#8 =
                                        mrk_t.set (z.toNat / 2) 0#8 := by
                                    rw [hz_raw, hzv_raw]
                                  refine bb_analyze_trace_res_grp hpre hmt_len ht_le hi1_ge hi12
                                    hi2_sav hi2_lt hi2_eq hdom hent2 rfl rfl hrsn_raw hrsn_ne_ff
                                    rfl hpk_eq ?_ hB hL
                                  subst_vars; framecalc
        · intro B L hB hL
          have hmrk0' : (vs.mark.set (BitVec.setWidth 64 (c0 >>> 1#32)).toNat 1#8).set
              (BitVec.setWidth 64 (c1 >>> 1#32)).toNat 1#8 =
              (vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8 := by
            rw [hc0v, hc1v]
          refine hL (h.trail_end, _) _ (bb_analyze_init_trace hpre hidx0_ge hidx0_lt hidx0_eq
            hidx1_ge hidx1_lt hidx1_eq hidx_ne ?_)
          rw [bb_analyze_arr_congr, ← hmrk0']
          subst_vars; framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
