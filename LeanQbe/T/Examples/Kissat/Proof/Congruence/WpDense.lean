module
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpDense0
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpFwdSubsume0
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.ControlComb

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

public section

/-! ### Main theorem: `kissat_congruence_wp` -/

local macro "c0_h4" : tactic => `(tactic| (c0_hstep; c0_hstep; c0_hstep; c0_hstep))

theorem kissat_congruence_wp (Γ : Env)
    (hBin : Γ.Has "kissat_congruence_extract_binaries" Spec.fullCongExtractBinariesSpec)
    (hUnits : Γ.Has "kissat_congruence_find_units_equivs" Spec.fullCongFindUnitsEquivsSpec)
    (hIte : Γ.Has "kissat_congruence_extract_ites" Spec.fullCongExtractIteAllM7Spec)
    (hFid : Γ.Has "kissat_congruence_extract_gates" Spec.fullCongExtractFromFidSpec)
    (hWkl : Γ.Has "kissat_congruence_worklist" Spec.fullCongWorklistSpec)
    (hFwd : Γ.Has "kissat_congruence_forward_subsume" Spec.fullCongFwdSubsumeSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" Dense.Spec.fullDensePropSpec)
    (hNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" fullWatchPushSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec) :
    ∀ a m Q X, Spec.fullCongruenceDenseSpec a m Q X →
      Func.wp Γ kissat_congruence_body a m Q X := by
  rintro ⟨h, tick_lim, ⟨⟩⟩ m0 Q X ⟨c, F0, s0, R, hh, hd0, hm0, hQ⟩
  subst hh
  have hscr_lt31 : c.scratch_cap < 2 ^ 31 := Nat.lt_trans c.hscr (by decide)
  have hscr_lt64 : c.scratch_cap < 2 ^ 64 := Nat.lt_trans hscr_lt31 (by decide)
  have hmax_lt31 : c.max_vars < 2 ^ 31 := Nat.lt_trans c.hmaxv (by decide)
  have hmax_lt64 : c.max_vars < 2 ^ 64 := Nat.lt_trans hmax_lt31 (by decide)
  have hcv_le_max : s0.core.cur_vars ≤ c.max_vars := hd0.1.lengths.core_ok.cur_vars_le
  have hcv_lt64 : s0.core.cur_vars < 2 ^ 64 := Nat.lt_of_le_of_lt hcv_le_max hmax_lt64
  c0_hsplit
  · c0_hsteps!; exact hQ 1#64 s0 m0 hd0 rfl rfl (Or.inl rfl) (fun h => by cases h) hm0
  c0_hsplit
  · c0_hsteps!; exact hQ 1#64 s0 m0 hd0 rfl rfl (Or.inl rfl) (fun h => by cases h) hm0
  have hscr256 : 256 ≤ c.scratch_cap := by
    have hnot : ¬ c.scratch_cap % 2 ^ 64 < (256#64 : BitVec 64).toNat := by assumption
    rw [Nat.mod_eq_of_lt hscr_lt64, BitVec.toNat_ofNat] at hnot; omega
  rcases hd0.1.witness with ⟨F_cur, hW0⟩
  have hdW0 : FullDenseInvW c F0 F_cur s0 :=
    ⟨hd0.1.lengths, hW0, hd0.2.1, hd0.2.2.1, hd0.2.2.2.1, hd0.2.2.2.2.1, hd0.2.2.2.2.2⟩
  c0_hstraight
  c0_hcall hBin
  refine ⟨c, F0, F_cur, _, R, rfl,
    fullDenseInvW_with_antsz_ressz hdW0 0#64 s0.scratch.res_sz,
    by assumption, fun r1 s1 m1 hd1 hcv1 hfuel1 hr1 huns1 hm1 => ?_⟩
  dsimp only at hcv1 hfuel1
  c0_hsplit
  · have hr1_20 : r1 = 20#64 := hc
    c0_hsteps!
    exact hQ 20#64 _ _ (fullDenseInvW_to_dense
      (fullDenseInvW_with_antsz_ressz hd1 0#64 s1.scratch.res_sz))
      hcv1 hfuel1 (Or.inr rfl) (fun _ => huns1 hr1_20) (by assumption)
  have h2cv_nat : (BitVec.ofNat 64 s1.core.cur_vars <<<
      BitVec.signExtend 64 1#32).toNat = 2 * s1.core.cur_vars := by
    have hcv1_lt : (BitVec.ofNat 64 s1.core.cur_vars).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [bv64_sext_one, bv64_shl1_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  c0_hstraight
  refine wp_loop_inv
    (Inv := fun (i, ()) mem' =>
      ∃ si, FullDenseInvW c F0 F_cur si ∧ si.core.cur_vars = s1.core.cur_vars ∧
        si.core.fuel = s1.core.fuel ∧ si.core.repr.length = 2 * c.max_vars ∧
        i.toNat ≤ 2 * s1.core.cur_vars ∧
        (∀ l, l < i.toNat → (si.core.repr[l]?.getD 0#32).toNat = l) ∧
        (FullMem c si ⋆ R) mem')
    (μ := fun (i, ()) _ => 2 * s1.core.cur_vars - i.toNat)
    (fun J19 hJ19 => by
      c0_hsteps!
      exact hJ19 (0#64, ()) m1 ⟨s1, hd1, rfl, rfl, hd1.1.core_ok.repr_len,
        Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), hm1⟩)
    (fun J19 ⟨i, ⟨⟩⟩ mi ⟨si, hdsi, hcvsi, hfsi, hreplen, hi_le, hrep_id, hmi⟩ ih19 => ?_)
  c0_hsplit
  · have hi_lt : i.toNat < 2 * s1.core.cur_vars := by
      have hlt : i.toNat < (BitVec.ofNat 64 s1.core.cur_vars <<<
          BitVec.signExtend 64 1#32).toNat := by assumption
      omega
    have hi_repr : i.toNat < si.core.repr.length := by omega
    have hi1_nat : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt (by omega)
    c0_hsteps!
    refine ih19 (i + 1#64, ()) _ (by dsimp only; omega)
      ⟨_, fullDenseInvW_with_repr hdsi
        (repr' := si.core.repr.set i.toNat (BitVec.setWidth 32 i))
        (by rw [List.length_set, hreplen]),
        hcvsi, hfsi, by rw [List.length_set, hreplen], by omega, fun l hl => ?_, by assumption⟩
    dsimp only; by_cases hli : l = i.toNat
    · subst hli
      rw [List.getElem?_set_self hi_repr, Option.getD_some, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm hli)]; exact hrep_id l (by omega)
  have hcv_si : 2 * si.core.cur_vars ≤ si.core.repr.length := by rw [hcvsi]; omega
  have hrepr_inv : FullCongReprInv F_cur (2 * si.core.cur_vars) si.core.repr :=
    fullCongReprInv_of_id F_cur (2 * si.core.cur_vars) si.core.repr hcv_si
      (fun l hl => hrep_id l (by omega))
  c0_hstraight
  refine wp_loop_inv
    (Inv := fun (k, ()) mem' =>
      ∃ sk, FullDenseInvW c F0 F_cur sk ∧ sk.core = si.core ∧
        k.toNat ≤ si.core.cur_vars ∧ (FullMem c sk ⋆ R) mem')
    (μ := fun (k, ()) _ => si.core.cur_vars - k.toNat)
    (fun J22 hJ22 => by
      c0_hsteps!; exact hJ22 (0#64, ()) mi ⟨si, hdsi, rfl, Nat.zero_le _, hmi⟩)
    (fun J22 ⟨k, ⟨⟩⟩ mk ⟨sk, hdsk, hck, hk_le, hmk⟩ ih22 => ?_)
  c0_hsplit
  · obtain ⟨hk_lt, hk_tm, hk1_nat, hdsk'⟩ :=
      dense_tmk_step (cv := si.core.cur_vars) hdsk (by rw [hck]) (by rw [hcvsi]; exact hc)
        (by rw [hcvsi, hcv1]; exact hcv_le_max)
    c0_hsteps!
    exact ih22 (k + 1#64, ()) _
      (by dsimp only; rw [hk1_nat]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
      ⟨_, hdsk', hck, by rw [hk1_nat]; exact hk_lt, by assumption⟩
  have hrepr_sk : FullCongReprInv F_cur (2 * sk.core.cur_vars) sk.core.repr := by
    rw [hck]; exact hrepr_inv
  c0_hstraight
  refine wp_join_group
    (fun (v32, ()) mem' =>
      mem' = mk ∧ 96 ≤ v32.toNat ∧ v32.toNat ≤ 3 * c.scratch_cap / 8 ∧ v32.toNat ≤ 67108863)
    (fun J31 ⟨v32, ⟨⟩⟩ m31 ⟨hm31, hv32_ge, hv32_half, hv32_cap⟩ => ?_)
    (fun J31 hJ31 => by
      have h67m' : (67108863#64).toNat = 67108863 := by decide
      have hdiv8 : 2 ^ 3 = 8 := by decide
      have hm3s : c.scratch_cap * 3 < 2 ^ 64 := by omega
      c0_hsplit <;>
        (c0_hsteps!; simp [BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hscr_lt64,
          Nat.mod_eq_of_lt hm3s, Nat.shiftRight_eq_div_pow, hdiv8] at hc)
      · exact hJ31 (67108863#64, ()) mk ⟨rfl, by decide, by rw [h67m']; omega, by decide⟩
      · refine hJ31 _ mk ⟨rfl, ?_, ?_, ?_⟩ <;>
          (simp [BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hscr_lt64,
            Nat.mod_eq_of_lt hm3s, Nat.shiftRight_eq_div_pow, hdiv8]; try omega))
  rw [hm31]
  have hv32_scr : v32.toNat ≤ c.scratch_cap := by omega
  have hv32_232 : v32.toNat < 2 ^ 32 := by omega
  have hv35_nat : (BitVec.setWidth 32 (v32 >>> (1 : Nat))).toNat = v32.toNat / 2 := by
    rw [BitVec.toNat_setWidth, bv64_ushiftRight1_toNat]; exact Nat.mod_eq_of_lt (by omega)
  c0_hstraight; c0_hcall hFid
  refine ⟨c, F0, F_cur, sk, R, rfl, hdsk, Nat.zero_le _, hv32_scr, CongGateSeqOk.done, hmk,
    fun g_fid s3 m3 hd3 hcv3 hfl3 hrep3 _ _ hgf_cap hseq3 hm3 => ?_⟩
  have hrepr3 : FullCongReprInv F_cur (2 * s3.core.cur_vars) s3.core.repr := by
    rw [hcv3, hrep3]; exact hrepr_sk
  c0_hstraight
  refine wp_join_group (ts := [i64])
    (fun (g_len, ()) mem' =>
      ∃ s_ext, FullDenseInvW c F0 F_cur s_ext ∧
        s_ext.core.cur_vars = sk.core.cur_vars ∧ s_ext.core.fuel = sk.core.fuel ∧
        FullCongReprInv F_cur (2 * s_ext.core.cur_vars) s_ext.core.repr ∧ g_len.toNat ≤ v32.toNat ∧
        CongGateSeqOk congAndArityMax F_cur s_ext.core.cur_vars s_ext.scratch.scratch_buf
          g_len.toNat 0 ∧ (FullMem c s_ext ⋆ R) mem')
    (fun J38 ⟨g_len, ⟨⟩⟩ m_ext
      ⟨s_ext, hd_ext, hcv_ext, hfl_ext, hrepr_ext, hgl_le, hseq_ext, hm_ext⟩ => ?_)
    (fun J38 hJ38 => by
      c0_hsplit
      · have hgf_le32 : (BitVec.setWidth 32 g_fid).toNat = g_fid.toNat := by
          rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
        have hgf_half : g_fid.toNat ≤ v32.toNat / 2 := by simpa [Nat.shiftRight_eq_div_pow] using hc
        c0_hstraight; c0_hcall hIte
        refine ⟨congAndArityMax, c, F0, F_cur, s3, R, by decide, Nat.le_refl _, rfl, hd3,
          by rw [hgf_le32, hv35_nat]; exact hgf_half, by rw [hv35_nat]; omega,
          by rw [hgf_le32, hcv3]; exact hseq3, hm3,
          fun g_ite s4 m4 hd4 hcv4 hfl4 hrep4 _ _ _ _ _ _ _ hgi1 hgi2 _ hseq4 hm4 => ?_⟩
        have hg4_nat : (BitVec.setWidth 64 g_ite).toNat = g_ite.toNat := bv_zext32_toNat g_ite
        c0_hsteps!; exact hJ38 (BitVec.setWidth 64 g_ite, ()) m4 ⟨s4, hd4, hcv4.trans hcv3,
          hfl4.trans hfl3, by rw [hcv4, hrep4]; exact hrepr3,
          by rw [hg4_nat]; rw [hv35_nat] at hgi2; omega, by rw [hg4_nat, hcv4]; exact hseq4, hm4⟩
      · c0_hsteps!; exact hJ38 (g_fid, ()) m3 ⟨s3, hd3, hcv3, hfl3, hrepr3, hgf_cap,
          by rw [hcv3]; exact hseq3, hm3⟩)
  c0_hstraight
  let s2 := sk
  have hcv2 : s2.core.cur_vars = sk.core.cur_vars := rfl
  have hfuel2 : s2.core.fuel = sk.core.fuel := rfl
  refine fid_cong_attach_loop_wp Γ hNext hWatchPush rfl rfl rfl (by
      rw [hcv_ext, hck, hcvsi, hcv1]; have := hmax_lt31; have := hcv_le_max; dsimp only
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
    hd_ext hm_ext (fun s_att m_att hd_att hcv_att' hfl_att' hrepr_att' hscr_att' hm_att => by
    have hcv_att := hcv_att'.trans hcv_ext; have hfl_att := hfl_att'.trans hfl_ext
    have hrepr_att : FullCongReprInv F_cur (2 * s_att.core.cur_vars) s_att.core.repr := by
      rw [hcv_att', hrepr_att']; exact hrepr_ext
    have hseq_att :
        CongGateSeqOk congAndArityMax F_cur s_att.core.cur_vars s_att.scratch.scratch_buf
          g_len.toNat 0 := by rw [hcv_att', hscr_att']; exact hseq_ext
    c0_hstraight
    refine wp_join_group
      (fun (e0, ()) me0 =>
        ∃ s2a : FullState, FullDenseInvW c F0 F_cur s2a ∧
          s2a.core.cur_vars = s2.core.cur_vars ∧ s2a.core.fuel = s2.core.fuel ∧
          FullCongReprInv F_cur (2 * s2a.core.cur_vars) s2a.core.repr ∧
          CongGateSeqOk congAndArityMax F_cur s2a.core.cur_vars s2a.scratch.scratch_buf
            g_len.toNat 0 ∧
          (e0 = true → F0.Unsat) ∧ (FullMem c s2a ⋆ R) me0)
      (fun Je0 ⟨e0, ⟨⟩⟩ me0 ⟨s2a, hd2a, hcv2a, hfl2a, hrepr2a, hseq2a, huns2a, hm2a⟩ => ?_)
      (fun Je0 hJe0 => by
        c0_hsplit
        · c0_hstraight; c0_hcall hDenseProp
          refine ⟨c, F0, F_cur, s_att, R, rfl, hd_att, hm_att,
            fun okd sd md hdwd hcvd hfld hreprd _ _ _ _ _ hscrd _ _ _ _ hunsd hmd => ?_⟩
          c0_hsplit
          · c0_hsteps!
            exact hJe0 (false, ()) md ⟨sd, hdwd, hcvd.trans hcv_att, hfld.trans hfl_att,
              by rw [hcvd, hreprd]; exact hrepr_att,
              by rw [hcvd, hscrd]; exact hseq_att, (fun h => by cases h), hmd⟩
          · c0_hsteps!
            exact hJe0 (true, ()) md ⟨sd, hdwd, hcvd.trans hcv_att, hfld.trans hfl_att,
              by rw [hcvd, hreprd]; exact hrepr_att,
              by rw [hcvd, hscrd]; exact hseq_att, fun _ => (hunsd (by assumption)).1, hmd⟩
        · c0_hsteps!
          exact hJe0 (false, ()) m_att ⟨s_att, hd_att, hcv_att, hfl_att, hrepr_att, hseq_att,
            (fun h => by cases h), hm_att⟩)
    c0_hstraight
    refine wp_join_group
      (fun (e1, ()) me1 =>
        ∃ s2b : FullState, FullDenseInvW c F0 F_cur s2b ∧
          s2b.core.cur_vars = s2.core.cur_vars ∧ s2b.core.fuel = s2.core.fuel ∧
          FullCongReprInv F_cur (2 * s2b.core.cur_vars) s2b.core.repr ∧
          CongGateSeqOk congAndArityMax F_cur s2b.core.cur_vars s2b.scratch.scratch_buf
            g_len.toNat 0 ∧
          (e1 = true → F0.Unsat) ∧ (FullMem c s2b ⋆ R) me1)
      (fun Je1 ⟨e1, ⟨⟩⟩ me1 ⟨s2b, hd2b, hcv2b, hfl2b, hrepr2b, hseq2b, huns2b, hm2b⟩ => ?_)
      (fun Je1 hJe1 => by
        c0_hsplit
        · c0_hsteps!; rw [hc]
          exact hJe1 (true, ()) me0
            ⟨s2a, hd2a, hcv2a, hfl2a, hrepr2a, hseq2a, (fun _ => huns2a hc), hm2a⟩
        · have he0_f : e0 = false := by simpa using hc
          clear hc; c0_hstraight; c0_hcall hUnits
          refine ⟨c, F0, F_cur, s2a, R, rfl, hd2a, hrepr2a, hm2a,
            fun r2 s2u m2u hd2u hcv2u hfuel2u hscr2u hrepr2u hr2 huns2 hm2u => ?_⟩
          c0_hsplit
          · c0_hsteps!
            exact hJe1 (true, ()) m2u ⟨s2u, hd2u, hcv2u.trans hcv2a, hfuel2u.trans hfl2a,
              hrepr2u, by rw [hcv2u, hscr2u]; exact hseq2a, fun _ => huns2 hc, hm2u⟩
          · c0_hsteps!; rw [he0_f]
            exact hJe1 (false, ()) m2u ⟨s2u, hd2u, hcv2u.trans hcv2a, hfuel2u.trans hfl2a,
              hrepr2u, by rw [hcv2u, hscr2u]; exact hseq2a, (fun h => by cases h), hm2u⟩)
    c0_hstraight
    refine wp_join_group
      (fun (e2, ()) me2 =>
        ∃ s4 : FullState, FullDenseInvW c F0 F_cur s4 ∧
          s4.core.cur_vars = s2.core.cur_vars ∧ s4.core.fuel = s2.core.fuel ∧
          FullCongReprInv F_cur (2 * s4.core.cur_vars) s4.core.repr ∧
          CongGateSeqOk congAndArityMax F_cur s4.core.cur_vars s4.scratch.scratch_buf
            g_len.toNat 0 ∧
          (e2 = true → F0.Unsat) ∧ (FullMem c s4 ⋆ R) me2)
      (fun Je2 ⟨e2, ⟨⟩⟩ me2 ⟨s4, hd4, hcv4, hfl4, hrepr4, hseq4, huns4, hm4⟩ => ?_)
      (fun Je2 hJe2 => by
        c0_hsplit
        · c0_hsteps!; rw [hc]
          exact hJe2 (true, ()) me1
            ⟨s2b, hd2b, hcv2b, hfl2b, hrepr2b, hseq2b, (fun _ => huns2b hc), hm2b⟩
        · have he1_f : e1 = false := by simpa using hc
          clear hc; c0_hsplit
          · c0_hstraight; c0_hcall hDenseProp
            refine ⟨c, F0, F_cur, s2b, R, rfl, hd2b, hm2b,
              fun okd sd md hdwd hcvd hfld hreprd _ _ _ _ _ hscrd _ _ _ _ hunsd hmd => ?_⟩
            c0_hsplit
            · c0_hsteps!; rw [he1_f]
              exact hJe2 (false, ()) md ⟨sd, hdwd, hcvd.trans hcv2b, hfld.trans hfl2b,
                by rw [hcvd, hreprd]; exact hrepr2b,
                by rw [hcvd, hscrd]; exact hseq2b, (fun h => by cases h), hmd⟩
            · c0_hsteps!
              exact hJe2 (true, ()) md ⟨sd, hdwd, hcvd.trans hcv2b, hfld.trans hfl2b,
                by rw [hcvd, hreprd]; exact hrepr2b,
                by rw [hcvd, hscrd]; exact hseq2b, fun _ => (hunsd (by assumption)).1, hmd⟩
          · c0_hsteps!; rw [he1_f]
            exact hJe2 (false, ()) me1 ⟨s2b, hd2b, hcv2b, hfl2b, hrepr2b, hseq2b,
              (fun h => by cases h), hm2b⟩)
    c0_hstraight
    refine wp_join_group
      (fun (_unused, e3, ()) mem' =>
        ∃ s5 : FullState, FullDenseInvW c F0 F_cur s5 ∧
          s5.core.cur_vars = s2.core.cur_vars ∧ s5.core.fuel = s2.core.fuel ∧
          FullCongReprInv F_cur (2 * s5.core.cur_vars) s5.core.repr ∧
          (e3 = true → F0.Unsat) ∧ (FullMem c s5 ⋆ R) mem')
      (fun J40 ⟨_unused, e3, ⟨⟩⟩ m40 ⟨s5, hd5, hcv5, hfl5, hrepr5, huns5, hm5⟩ => ?_)
      (fun J40 hJ40 => ?_)
    · have hnlits_5 : (BitVec.ofNat 64 s1.core.cur_vars <<< (1 : Nat)).toNat =
          2 * s5.core.cur_vars := by
        rw [hcv5, hcv2, hck, hcvsi]
        have := hcv1; have := hcv_le_max
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      c0_hstraight
      refine fid_cong_flush_defrag_wp Γ hDefrag rfl rfl rfl hnlits_5 hd5 hm5
        (fun sd md hdd hcvd hfld hreprd hmd =>
          fid_cong_tail_wp Γ hFwd (cv0 := s0.core.cur_vars) rfl rfl (by rw [hcv1]) hcv_le_max
            hdd (by rw [hcvd, hcv5, hcv2, hck, hcvsi, hcv1])
            (by rw [hfld, hfl5, hfuel2, hck, hfsi, hfuel1])
            (by rw [← hcv1, ← hcvsi, ← hck, ← hcv2, ← hcv5, hreprd]; exact hrepr5) huns5 hmd hQ)
    · c0_hsplit
      · c0_hsteps!; rw [hc]
        exact hJ40 (k, true, ()) me2 ⟨s4, hd4, hcv4, hfl4, hrepr4, fun _ => huns4 hc, hm4⟩
      have he2_f : e2 = false := by simpa using hc
      clear hc
      c0_hsplit; rotate_left
      · c0_hsteps!; rw [he2_f]
        exact hJ40 (k, false, ()) me2 ⟨s4, hd4, hcv4, hfl4, hrepr4, (fun h => by cases h), hm4⟩
      c0_hsplit; rotate_left
      · c0_hsteps!; rw [he2_f]
        exact hJ40 (k, false, ()) me2 ⟨s4, hd4, hcv4, hfl4, hrepr4, (fun h => by cases h), hm4⟩
      have hgl_pos : 0 < g_len.toNat := by assumption
      have hgl_le' : g_len.toNat ≤ v32.toNat := by assumption
      have hv545_nat : (BitVec.ofNat 64 c.scratch_cap - g_len).toNat =
          c.scratch_cap - g_len.toNat := by
        have hcap_mod : (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscr_lt64]
        rw [bv64_sub_toNat (hcap_mod.symm ▸ Nat.le_trans hgl_le hv32_scr), hcap_mod]
      c0_hstraight
      refine wp_loop_inv
        (Inv := fun (v547, ()) mem' =>
          mem' = me2 ∧ (∃ p, 6 ≤ p ∧ p ≤ 23 ∧ v547.toNat = 2 ^ p) ∧
            64 ≤ v547.toNat ∧ v547.toNat ≤ 8388608 ∧
            (v547.toNat = 64 ∨ 2 * v547.toNat ≤ c.scratch_cap - g_len.toNat))
        (μ := fun (v547, ()) _ => 8388608 - v547.toNat)
        (fun J546 hJ546 => by
          c0_hsteps!
          exact hJ546 (64#64, ()) me2
            ⟨rfl, ⟨6, by decide, by decide, by decide⟩, by decide, by decide, Or.inl (by decide)⟩)
        (fun J546 ⟨v547, ⟨⟩⟩ m546
          ⟨hm546, ⟨p547, hp547_6, hp547_23, hv547_p⟩, hv547_ge, hv547_le, hv547_top⟩ ih546 => ?_)
      rw [hm546]; c0_hstraight
      refine wp_join_group
        (fun () mem' => mem' = me2 ∧ v547.toNat + 56 ≤ c.scratch_cap - g_len.toNat)
        (fun J548 ⟨⟩ m548 ⟨hm548, hv547_56⟩ => ?_)
        (fun J548 hJ548 => by
          c0_hsplit; rotate_left
          · c0_hsteps!
            exact hJ548 () me2
              ⟨rfl, cong_ht_bkt_bound hscr256 (Nat.le_trans hgl_le hv32_half) hv547_ge hv547_top⟩
          c0_hsplit; rotate_left
          · c0_hsteps!
            exact hJ548 () me2
              ⟨rfl, cong_ht_bkt_bound hscr256 (Nat.le_trans hgl_le hv32_half) hv547_ge hv547_top⟩
          obtain ⟨hdec, hp', hge', hle', htop'⟩ :=
            dense_ht_step hp547_6 hp547_23 hv547_p hv547_ge hv547_le hscr_lt64
              (Nat.le_trans hgl_le hv32_scr) (by assumption) (by assumption)
          c0_hsteps!; exact ih546 (v547 <<< 1#64, ()) me2 hdec ⟨rfl, hp', hge', hle', htop'⟩)
      rw [hm548]
      obtain ⟨hv551_nat, hv552_nat, hv554_init⟩ := dense_hv551_init hscr_lt64 hv547_56
      c0_hstraight
      refine wp_loop_inv
        (Inv := fun (v554, ()) mem' =>
          mem' = me2 ∧ (∃ p, 4 ≤ p ∧ p ≤ 21 ∧ v554.toNat = 2 ^ p) ∧
            16 ≤ v554.toNat ∧ v554.toNat ≤ congOccBktMax ∧
            3 * v554.toNat + 8 ≤ c.scratch_cap - v547.toNat - g_len.toNat)
        (μ := fun (v554, ()) _ => 2097152 - v554.toNat)
        (fun J553 hJ553 => by
          c0_hsteps!
          exact hJ553 (16#64, ()) me2
            ⟨rfl, ⟨4, by decide, by decide, by decide⟩, by decide, by decide, hv554_init⟩)
        (fun J553 ⟨v554, ⟨⟩⟩ m553
          ⟨hm553, ⟨p, hp4, hp21, hv554_p⟩, hv554_ge, hv554_max, hv554_3⟩ ih553 => ?_)
      rw [hm553]; c0_hstraight
      refine wp_join_group (fun () mem' => mem' = me2)
        (fun J555 ⟨⟩ m555 hm555 => ?_)
        (fun J555 hJ555 => by
          c0_hsplit; rotate_left; · c0_hsteps!; exact hJ555 () me2 rfl
          c0_hsplit; rotate_left; · c0_hsteps!; exact hJ555 () me2 rfl
          c0_hsplit; rotate_left; · c0_hsteps!; exact hJ555 () me2 rfl
          obtain ⟨hdec, hp', hge', hmax', h3'⟩ :=
            dense_occ_step hp4 hp21 hv554_p hv554_ge hv554_max hscr_lt64 hv554_3
              (by assumption) (by assumption)
          c0_hsteps!; exact ih553 (v554 <<< 1#64, ()) me2 hdec ⟨rfl, hp', hge', hmax', h3'⟩)
      rw [hm555]
      let v551 := BitVec.ofNat 64 c.scratch_cap - v547; let v556 := v551 - v554
      let v557 := v556 - v554; let v558 := v557 - v554; let v559 := v558 - (8 : BitVec 64)
      obtain ⟨hv556_eq, hv557_eq, hv558_eq, hv559_eq⟩ := dense_sub_chain hv551_nat hv554_3
      c0_hstraight
      refine wp_loop_inv
        (Inv := fun (v561, ()) mem' =>
          mem' = me2 ∧ 0 < v561.toNat ∧ v561.toNat ≤ v547.toNat ∧ v561.toNat ≤ 8388608)
        (μ := fun (v561, ()) _ => v547.toNat - v561.toNat)
        (fun J560 hJ560 => by
          c0_hsteps!; exact hJ560 (64#64, ()) me2 ⟨rfl, by decide, hv547_ge, by decide⟩)
        (fun J560 ⟨v561, ⟨⟩⟩ m560 ⟨hm560, hpos561, hle561, hmax561⟩ ih560 => ?_)
      rw [hm560]; c0_hstraight
      refine wp_join_group (fun () mem' => mem' = me2) (fun J562 ⟨⟩ m562 hm562 => ?_)
        (fun J562 hJ562 => by
          c0_hsplit; rotate_left; · c0_hsteps!; exact hJ562 () me2 rfl
          c0_hsplit; rotate_left; · c0_hsteps!; exact hJ562 () me2 rfl
          obtain ⟨hdec, hpos', hle', hmax'⟩ :=
            dense_ht_sz_step hpos561 (by assumption) hle561 hv547_le (by assumption)
          c0_hsteps!; exact ih560 (v561 <<< 1#64, ()) me2 hdec ⟨rfl, hpos', hle', hmax'⟩)
      rw [hm562]; c0_hstraight
      refine wp_loop_inv
        (Inv := fun (k, ()) mem' =>
          ∃ sk, FullDenseInvW c F0 F_cur sk ∧ sk.core = s4.core ∧ k.toNat ≤ v561.toNat ∧
            (∀ idx, idx < g_len.toNat →
              sk.scratch.scratch_buf[idx]? = s4.scratch.scratch_buf[idx]?) ∧
            (∀ t, t < k.toNat → sk.scratch.scratch_buf[v551.toNat + t]? = some 4294967295#32) ∧
            (FullMem c sk ⋆ R) mem')
        (μ := fun (k, ()) _ => v561.toNat - k.toNat)
        (fun J563 hJ563 => by
          c0_hsteps!
          exact hJ563 (0#64, ()) me2 ⟨s4, hd4, rfl, Nat.zero_le _, fun _ _ => rfl,
            fun _ ht => absurd ht (Nat.not_lt_zero _), hm4⟩)
        (fun J563 ⟨k, ⟨⟩⟩ mk3 ⟨sk, hdsk, hck_s4, hk_le, hpref_k, hht_k, hmk3⟩ ih563 => ?_)
      c0_hsplit
      · obtain ⟨hk_idx, hk_len, hk1_nat, hdec_k, hk1_le, hdsk', hpref_k', hht_k'⟩ :=
          dense_ht_clr_step hdsk hscr_lt31 hv551_nat hle561 hv554_3 (by assumption) hpref_k hht_k
        c0_hsteps!
        exact ih563 (k + 1#64, ()) _ hdec_k
          ⟨_, hdsk', hck_s4, hk1_le, hpref_k', hht_k', by assumption⟩
      have hsz_scr := hdsk.1.scratch_ok.scratch_buf_len
      obtain ⟨⟨hc0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ :=
        dense_ctrl_addrs hsz_scr hscr_lt31 hv559_eq hv554_3
      c0_hstep; c0_hstep
      have hmk3_sp :
          (array (t := i32) c.pScratchBuf sk.scratch.scratch_buf ⋆
            (FullMemNoScr c
              { core := sk.core, scratch := { sk.scratch with res_sz := 0#64 } } ⋆ R)) m :=
        fullMem_split_scr hm
      clear hm
      c0_hstep; c0_hstep; c0_hstep; refine arr32_store_step hmk3_sp hc0 fun m hm => ?_
      c0_h4; refine arr32_store_step hm (by simpa using hl1) fun m hm => ?_
      c0_h4; refine arr32_store_step hm (by simpa using hl2) fun m hm => ?_
      c0_h4; refine arr32_store_step hm (by simpa using hl3) fun m hm => ?_
      c0_hstep; c0_hstep; c0_hstep; refine arr32_store0_step hm (by simpa using hl4) fun m hm => ?_
      c0_hstep; c0_hstep; c0_hstep; refine arr32_store0_step hm (by simpa using hl5) fun m hm => ?_
      c0_h4; refine arr32_store_step hm (by simpa using hl6) fun m hm => ?_
      c0_h4; refine arr32_store_step hm (by simpa using hl7) fun m hm => ?_
      have hmk3_jn := fullMem_join_scr hm; clear hm hmk3_sp
      rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7] at hmk3_jn
      have hsetup := dense_ctrl_bundle (maxA := congAndArityMax) (F_cur := F_cur)
        (cv := s4.core.cur_vars) hsz_scr hscr_lt31 hpref_k hht_k (by assumption) hgl_le hv32_cap
        hp4 hp21 hv554_p hv554_max hv554_3 hpos561 hle561 hmax561 hv551_nat hv556_eq hv557_eq
        hv558_eq hv559_eq
      have hds_c := fullDenseInvW_with_scr
        (fullDenseInvW_with_antsz_ressz hdsk sk.scratch.ant_sz 0#64) hsetup.1
      refine wp_join_group (ts := [.bool])
        (fun (e3, ()) mw => ∃ s5 : FullState, FullDenseInvW c F0 F_cur s5 ∧
          s5.core.cur_vars = s2.core.cur_vars ∧ s5.core.fuel = s2.core.fuel ∧
          FullCongReprInv F_cur (2 * s5.core.cur_vars) s5.core.repr ∧
          (e3 = true → F0.Unsat) ∧ (FullMem c s5 ⋆ R) mw)
        (fun _ ⟨e3, ⟨⟩⟩ mw ⟨s5, hd5, hcv5, hfl5, hrepr5, huns5, hm5⟩ => by
          c0_hsteps!; exact hJ40 (k, e3, ()) mw ⟨s5, hd5, hcv5, hfl5, hrepr5, huns5, hm5⟩) ?_
      intro Jwkl hJwkl
      c0_hcall hWkl
      refine ⟨c, F0, F_cur, _, s4.scratch.scratch_buf, v554.toNat, v556.toNat, v557.toNat,
        v558.toNat, v551.toNat, v561.toNat, R, rfl, hds_c, by rw [hck_s4]; exact hrepr4,
        hgl_pos, hmax561, by rw [hck_s4]; exact hsetup.2.1, by rw [hck_s4]; exact hseq4,
        hsetup.2.2.1, by rw [hck_s4]; exact hsetup.2.2.2, by assumption,
        fun r5 s5 m5 hd5 hcv5 hfl5 hrepr5 hr5 huns5 hm5 => ?_⟩
      c0_hsplit
      · c0_hsteps!
        exact hJwkl (true, ()) m5 ⟨s5, hd5, by rw [hcv5, hck_s4, hcv4],
          by rw [hfl5, hck_s4, hfl4], hrepr5, fun _ => huns5 hc, hm5⟩
      · c0_hsteps!; rw [he2_f]
        exact hJwkl (false, ()) m5 ⟨s5, hd5, by rw [hcv5, hck_s4, hcv4],
          by rw [hfl5, hck_s4, hfl4], hrepr5, (fun h => by cases h), hm5⟩)

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
