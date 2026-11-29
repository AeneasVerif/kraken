/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Factor.Helpers
public import LeanQbe.T.Examples.Kissat.Proof.Factor.Wp0
public import LeanQbe.T.Examples.Kissat.Proof.Factor.WpCommit0
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation

/-!
# BVA Commit Phase 1, Phase 3, Phase 4 & Epilogue WP (`Proof.Factor.WpCommit1`)

Zero-legacy (`0` `Full*` imports, `0` placeholders, `XPost`-polymorphic) sub-phase WP proofs for
`kissat_factor_commit`:
1. `cmt_p4_epilogue_wp`: Phase 4 old-binary deletion + large-clause unwatch/garbage-marking +
   epilogue (`arena_garbage`, `num_irred`, `kissat_fill_u64`, `deg[fresh/fresh^1]`, `bva_cnt`).
2. `cmt_ok_exit_wp` & `cmt_p2_exit_wp`: Phase 3 reverse compaction + composition with Phase 4 and
   failure exit (`cmt_fail_exit_wp`).
3. `cmt_phase1_wp`: Phase 1 loop adding `[2*fv, f_i]` binary clauses.
-/

set_option autoImplicit false

local macro "fid_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

namespace LeanQbe.T.Examples.Kissat.Proof.Factor

public section

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Factor
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaHeapHelpers
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaHeapTactics
open LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics

@[local bv_c0] private theorem cmt1_bv64_one : (1 : BitVec 64).toNat = 1 := rfl
@[local bv_c0] private theorem cmt1_bv32_one : (1 : BitVec 32).toNat = 1 := rfl
@[local bv_c0] private theorem cmt1_bv32_two : (2 : BitVec 32).toNat = 2 := rfl
@[local bv_c0] private theorem cmt1_bv32_three : (3 : BitVec 32).toNat = 3 := rfl

private theorem cmt1_getElem_eq {α : Type} {xs : List α} {i j : Nat}
    {hi : i < xs.length} {hj : j < xs.length} (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

/-! ## 1. Phase 4 Deletion/Garbage-Marking & Epilogue WP -/

private theorem cmt_p4_epilogue_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hFill : ∀ a m Q X, Limits.Spec.m7FillU64Spec a m Q X →
      Γ "kissat_fill_u64" [i64, i64, i64] [] a m Q X)
    (hFactorUnwatch : ∀ a m Q X, Watch.Spec.fullFactorUnwatchSpec a m Q X →
      Γ "kissat_factor_unwatch_large" [i64, i32, i32] [] a m Q X)
    {c : FullCfg} {F0 : CNF Nat} {F_next : List (List Nat)} {s0 s_p3 : FullState}
    {R : Mem 64 → Prop} {best_k sc brow_off mn si m_v fs_i : Val i32}
    {dd0 dd1 ok1 dd2 ok2 : Bool} {cv64 garb irred nar nw nw_b : Val i64} {m3 : Mem 64}
    (hinv_p3 : FullFactorInvW c F0 F_next s_p3)
    (hcom_p3 : Step7BvaCommittedOk c s_p3 best_k.toNat)
    (hcv_eq : s_p3.core.cur_vars = s0.core.cur_vars + 1)
    (hcv64 : cv64 = BitVec.ofNat 64 s0.core.cur_vars)
    (hbk_sc : best_k.toNat < fidStepsCap c.scratch_cap)
    (hsc_eq : sc = BitVec.ofNat 32 (fidStepsCap c.scratch_cap))
    (hqn_all : ∀ q ≤ best_k.toNat,
      (s_p3.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap + q]?.getD 0#32).toNat = mn.toNat)
    (hres : s_p3.scratch.res_sz = BitVec.ofNat 64 best_k.toNat)
    (hfuel : s_p3.core.fuel = s0.core.fuel)
    (htm : s_p3.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (htr : s_p3.scratch.tarjan_reach = s0.scratch.tarjan_reach)
    (hm3 : (FullMem c s_p3 ⋆ R) m3)
    (hQ : ∀ (ok : Bool) s' m',
      FullFactorDenseInv c F0 s' → s0.core.cur_vars ≤ s'.core.cur_vars →
      (ok = true → s0.core.cur_vars < s'.core.cur_vars) →
      (ok = true → Step7BvaCommittedOk c s' best_k.toNat) →
      s'.core.fuel = s0.core.fuel →
      s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      s'.scratch.tarjan_reach = s0.scratch.tarjan_reach →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (cmtP4Expr (nar := nar) (nw := nw) (nw_b := nw_b) c.hdr best_k sc c.pArena
      c.pScratchBuf c.pWsort c.pFlags c.pWvec brow_off mn dd0 cv64 c.pRepr c.pTmp si dd1 ok1
      m_v dd2 ok2 garb irred fs_i c.pVals c.pWstk) m3 := by
  have hscr := c.hscr; have har_b := c.harena; have hmx := c.hmaxv; unfold dimacsBound at *
  have hsc_le := fidStepsCap_le_256 c.scratch_cap
  have h4sc := fidStepsCap_mul4_le c.scratch_cap
  have hsc_nat : sc.toNat = fidStepsCap c.scratch_cap := by
    rw [hsc_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbk1_32 : (best_k + 1#32).toNat = best_k.toNat + 1 := by c0_bound
  have hfv_lt : s0.core.cur_vars < c.max_vars := by have := hinv_p3.1.core_ok.cur_vars_le; omega
  have hfresh_nat : ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat = 2 * s0.core.cur_vars := by
    rw [hcv64]
    change ((BitVec.ofNat 64 s0.core.cur_vars).setWidth 32 <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hfresh1_nat : (((cv64.setWidth 32) <<< (1 : BitVec 32)) ^^^ 1#32).toNat =
      2 * s0.core.cur_vars + 1 := by
    rw [hcv64]; exact FullBvaFwdHelpers.bva_bv32_shl1_xor1 (by omega)
  let sb := s_p3.scratch.scratch_buf
  refine head_wp_add rfl rfl ?_
  refine wp_while_state (α := BitVec 32 × BitVec 64 × BitVec 32 × FullState)
    (fun x => (x.1, x.2.1, x.2.2.1, ()))
    (fun x => x.2.2.1.toNat)
    (fun (_, ga, qs, sq) mq =>
      qs.toNat ≤ best_k.toNat + 1 ∧
      FullFactorInvW c F0 F_next sq ∧ Step7BvaCommittedOk c sq best_k.toNat ∧
      sq.core.cur_vars = s_p3.core.cur_vars ∧ sq.core.fuel = s0.core.fuel ∧
      sq.scratch.scratch_buf = sb ∧ sq.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
      sq.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
      sq.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
      (FullMem c sq ⋆ R) mq)
    (fun J4 hJ4 => by
      c0_hfast
      exact hJ4 (m_v, garb, best_k + 1#32, s_p3) m3
        ⟨by rw [hbk1_32]; exact Nat.le_refl _, hinv_p3, hcom_p3, rfl, hfuel, rfl,
          hres, htm, htr, hm3⟩)
    (fun J4 (m_cur, ga, qs, sq) mq
        ⟨hqs_le, hinv_q, hcom_q, hcv_q, hfl_q, hsb_q, hrs_q, htm_q, htr_q, hmq⟩ ih4 => ?_)
  clear hm3
  c0_hfast_nogrp
  · have hqs_pos : 0 < qs.toNat := by assumption
    have hqs1 : (qs - 1).toNat = qs.toNat - 1 := s9_bv32_sub1 hqs_pos
    have hq_le : qs.toNat - 1 ≤ best_k.toNat := by omega
    have hsq_sb_l := hinv_q.1.scratch_ok.scratch_buf_len
    have hro_i : (BitVec.setWidth 64 (sc + (qs - 1))).toNat <
        sq.scratch.scratch_buf.length := by rw [fid_bv64_32, hsq_sb_l]; c0_bound
    have hfs_i : (BitVec.setWidth 64 (qs - 1)).toNat <
        sq.scratch.scratch_buf.length := by rw [fid_bv64_32, hsq_sb_l]; c0_bound
    c0_hfast_nogrp
    let ro_q := sq.scratch.scratch_buf[(BitVec.setWidth 64 (sc + (qs - 1))).toNat]'hro_i
    let fs_q := sq.scratch.scratch_buf[(BitVec.setWidth 64 (qs - 1)).toNat]'hfs_i
    have hro_q_eq : ro_q.toNat =
        (sq.scratch.scratch_buf[fidStepsCap c.scratch_cap + (qs.toNat - 1)]?.getD 0#32).toNat := by
      have hi : (BitVec.setWidth 64 (sc + (qs - 1))).toNat =
          fidStepsCap c.scratch_cap + (qs.toNat - 1) := by rw [fid_bv64_32]; c0_bound
      dsimp only [ro_q]; rw [← hi, List.getElem?_eq_getElem hro_i, Option.getD_some]
    have hfs_q_eq : fs_q.toNat =
        (sq.scratch.scratch_buf[qs.toNat - 1]?.getD 0#32).toNat := by
      have hi : (BitVec.setWidth 64 (qs - 1)).toNat = qs.toNat - 1 := by
        rw [fid_bv64_32, hqs1]
      dsimp only [fs_q]; rw [← hi, List.getElem?_eq_getElem hfs_i, Option.getD_some]
    have hq_row := hcom_q.2.2 (qs.toNat - 1) hq_le
    have hq_qn_eq : (sq.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap +
        (qs.toNat - 1)]?.getD 0#32).toNat = mn.toNat := by rw [hsb_q]; exact hqn_all _ hq_le
    refine wp_while_state (α := BitVec 32 × BitVec 64 × FullState)
      (fun x => (x.1, x.2.1, ()))
      (fun x => mn.toNat - x.1.toNat)
      (fun (mi, gai, sm) mm =>
        mi.toNat ≤ mn.toNat ∧
        FullFactorInvW c F0 F_next sm ∧ Step7BvaCommittedOk c sm best_k.toNat ∧
        sm.core.cur_vars = s_p3.core.cur_vars ∧ sm.core.fuel = s0.core.fuel ∧
        sm.scratch.scratch_buf = sb ∧ sm.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
        sm.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
        sm.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
        (FullMem c sm ⋆ R) mm)
      (fun Jm hJm => by
        c0_hfast
        exact hJm (0#32, ga, sq) mq
          ⟨Nat.zero_le _, hinv_q, hcom_q, hcv_q, hfl_q, hsb_q, hrs_q, htm_q, htr_q, hmq⟩)
      (fun Jm (mi, gai, sm) mm
          ⟨hmi_le, hinv_m, hcom_m, hcv_m, hfl_m, hsb_m, hrs_m, htm_m, htr_m, hmm⟩ ihm => ?_)
    c0_hfast_nogrp
    · have hmi_lt : mi.toNat < mn.toNat := by assumption
      have hsm_sb_l := hinv_m.1.scratch_ok.scratch_buf_len
      have hro_mi_lt : (BitVec.setWidth 64 (ro_q + mi)).toNat <
          sm.scratch.scratch_buf.length := by
        rw [fid_bv64_32, hsm_sb_l]
        have := hq_row.2.1; rw [hq_qn_eq, ← hro_q_eq] at this; c0_bound
      have hmi1 : (mi + 1#32).toNat = mi.toNat + 1 := by
        have := hq_row.2.1; rw [hq_qn_eq, ← hro_q_eq] at this; c0_bound
      c0_hfast_nogrp
      let cs := sm.scratch.scratch_buf[(BitVec.setWidth 64 (ro_q + mi)).toNat]'hro_mi_lt
      have hcs_ok : Step7RowRefOk sm cs := by
        have h1 := (hcom_m.2.2 (qs.toNat - 1) hq_le).2.2 mi.toNat
          (by rw [hsb_m, hqn_all _ hq_le]; exact hmi_lt)
        have hidx : (BitVec.setWidth 64 (ro_q + mi)).toNat =
            (sm.scratch.scratch_buf[fidStepsCap c.scratch_cap +
              (qs.toNat - 1)]?.getD 0#32).toNat + mi.toNat := by
          rw [fid_bv64_32]; have := hq_row.2.1; rw [hq_qn_eq, ← hro_q_eq] at this
          rw [hsb_m, ← hsb_q, ← hro_q_eq]; c0_bound
        have hceq : cs = sm.scratch.scratch_buf[(sm.scratch.scratch_buf[fidStepsCap c.scratch_cap +
            (qs.toNat - 1)]?.getD 0#32).toNat + mi.toNat]?.getD 0#32 := by
          dsimp only [cs]; rw [← hidx, List.getElem?_eq_getElem hro_mi_lt, Option.getD_some]
        rw [hceq]; exact h1
      refine wp_join_state1 (t := i64) (α := BitVec 64 × FullState) (fun x => x.1)
        (fun (ga', sm') mm' =>
          FullFactorInvW c F0 F_next sm' ∧ Step7BvaCommittedOk c sm' best_k.toNat ∧
          sm'.core.cur_vars = s_p3.core.cur_vars ∧ sm'.core.fuel = s0.core.fuel ∧
          sm'.scratch.scratch_buf = sb ∧ sm'.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
          sm'.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
          sm'.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
          (FullMem c sm' ⋆ R) mm')
        (fun _ (ga', sm') mm' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
          c0_hfast
          exact ihm (mi + 1#32, ga', sm') mm' (by dsimp only; rw [hmi1]; omega)
            ⟨by rw [hmi1]; omega, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
        (fun Jga hJga => ?_)
      c0_hfast_nogrp
      · have hbin : (cs &&& 0x80000000#32) ≠ 0#32 := by
          have h1 : (BitVec.setWidth 64 (sc + (qs - 1))).toNat =
              (sc.toNat + (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32 := by rw [fid_bv64_32]; c0_bound
          have h2 : (BitVec.setWidth 64 (ro_q + mi)).toNat =
              ((sq.scratch.scratch_buf[(sc.toNat + (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32]'(by
                rw [← h1]; exact hro_i)).toNat + mi.toNat) % 2 ^ 32 := by
            rw [fid_bv64_32, BitVec.toNat_add]; congr 1; congr 1; congr 1
            dsimp only [ro_q]; exact cmt1_getElem_eq h1
          have hcs_eq : cs = sm.scratch.scratch_buf[((sq.scratch.scratch_buf[(sc.toNat +
              (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32]'(by rw [← h1]; exact hro_i)).toNat +
              mi.toNat) % 2 ^ 32]'(by rw [← h2]; exact hro_mi_lt) := by
            dsimp only [cs]; exact cmt1_getElem_eq h2
          rw [hcs_eq]; exact hc
        have hq_lt : (cs &&& 0x7FFFFFFF#32).toNat < 2 * sm.core.cur_vars := by
          unfold Step7RowRefOk at hcs_ok; rwa [ite_eq_left hbin] at hcs_ok
        have hfs_lt : fs_q.toNat < 2 * c.max_vars := by
          have := hq_row.1; rw [← hfs_q_eq, hcv_q] at this
          have := hinv_p3.1.core_ok.cur_vars_le; omega
        have hq_lt_mx : (cs &&& 0x7FFFFFFF#32).toNat < 2 * c.max_vars := by
          have := hinv_m.1.core_ok.cur_vars_le; omega
        fid_call hFactorUnwatch
        refine ⟨c, sm, R, rfl, hinv_m.1, (m6_factorWatchesInv_of_w hinv_m).layout,
          hmm, fun wv1 ws1 wu1 mm1 hlen1 _ _ _ hwat1 hmm1 => ?_⟩
        let sm1 : FullState :=
          { sm with core := { sm.core with wvec := wv1, wstk := ws1, wusable := wu1 } }
        have hinv1 : FullFactorInvW c F0 F_next sm1 :=
          cmt_fullFactorInvW_unwatch hinv_m hlen1 (hwat1 F_next hinv_m.2.1.watches)
        c0_hfast_nogrp
        fid_call hFactorUnwatch
        refine ⟨c, sm1, R, rfl, hinv1.1, (m6_factorWatchesInv_of_w hinv1).layout,
          hmm1, fun wv2 ws2 wu2 mm2 hlen2 _ _ _ hwat2 hmm2 => ?_⟩
        let sm2 : FullState :=
          { sm1 with core := { sm1.core with wvec := wv2, wstk := ws2, wusable := wu2 } }
        have hinv2 : FullFactorInvW c F0 F_next sm2 :=
          cmt_fullFactorInvW_unwatch hinv1 hlen2 (hwat2 F_next hinv1.2.1.watches)
        have hfs_v : (BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat < sm2.core.flags.length := by
          rw [fid_bv64_32, bv32_lshr_1, hinv2.1.core_ok.flags_len]
          have := hinv_p3.1.core_ok.cur_vars_le; omega
        c0_hfast_nogrp
        refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun _ m' => m' = mm2)
          (fun _ fbit_fs m' hm' => ?_)
          (fun Jfb hJfb => by c0_hfast_nogrp <;> (c0_hfast; exact hJfb _ mm2 rfl))
        rw [hm']
        have hq_v : (BitVec.setWidth 64 ((cs &&& 0x7FFFFFFF#32) >>> (1 : Nat))).toNat <
            (sm2.core.flags.set (BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat
              (sm2.core.flags[(BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat]'hfs_v ||| 16 |||
                fbit_fs)).length := by
          rw [List.length_set, fid_bv64_32, bv32_lshr_1, hinv2.1.core_ok.flags_len]
          have := hinv2.1.core_ok.cur_vars_le; omega
        c0_hfast_nogrp
        refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun _ m' => m' = m)
          (fun _ fbit_q m' hm' => ?_)
          (fun Jfb2 hJfb2 => by c0_hfast_nogrp <;> (c0_hfast; exact hJfb2 _ m rfl))
        rw [hm']
        c0_hfast_nogrp
        let fl3 := (sm2.core.flags.set (BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat
          (sm2.core.flags[(BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat]'hfs_v ||| 16 |||
            fbit_fs)).set
          (BitVec.setWidth 64 ((cs &&& 0x7FFFFFFF#32) >>> (1 : Nat))).toNat
          ((sm2.core.flags.set (BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat
            (sm2.core.flags[(BitVec.setWidth 64 (fs_q >>> (1 : Nat))).toNat]'hfs_v ||| 16 |||
              fbit_fs))[(BitVec.setWidth 64 ((cs &&& 0x7FFFFFFF#32) >>>
                (1 : Nat))).toNat]'hq_v ||| 16 ||| fbit_q)
        have hfl3_l : fl3.length = c.max_vars := by
          simp only [fl3, List.length_set, hinv2.1.core_ok.flags_len]
        let sm3 : FullState := { sm2 with core := { sm2.core with flags := fl3 } }
        have hinv3 : FullFactorInvW c F0 F_next sm3 := cmt_fullFactorInvW_set_flags hinv2 hfl3_l
        refine wp_join0 (fun mm3 => ∃ nb',
            FullFactorInvW c F0 F_next { sm3 with core := { sm3.core with num_binary := nb' } } ∧
            (FullMem c { sm3 with core := { sm3.core with num_binary := nb' } } ⋆ R) mm3)
          (fun _ mm3 ⟨nb', hinv4, hmm4⟩ => by
            c0_hfast
            exact hJga (gai, _) mm3
              ⟨hinv4, hcom_m.congr rfl rfl rfl rfl rfl, hcv_m, hfl_m, hsb_m, hrs_m,
               htm_m, htr_m, hmm4⟩)
          (fun Jnb hJnb => by
            c0_hfast_nogrp
            · c0_hfast
              exact hJnb _ ⟨_, cmt_fullFactorInvW_set_num_binary hinv3 _, by assumption⟩
            · c0_hfast
              exact hJnb _ ⟨sm3.core.num_binary, hinv3, by assumption⟩)
      · have h1 : (BitVec.setWidth 64 (sc + (qs - 1))).toNat =
            (sc.toNat + (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32 := by rw [fid_bv64_32]; c0_bound
        have h2 : (BitVec.setWidth 64 (ro_q + mi)).toNat =
            ((sq.scratch.scratch_buf[(sc.toNat + (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32]'(by
              rw [← h1]; exact hro_i)).toNat + mi.toNat) % 2 ^ 32 := by
          rw [fid_bv64_32, BitVec.toNat_add]; congr 1; congr 1; congr 1
          dsimp only [ro_q]; exact cmt1_getElem_eq h1
        have hcs_eq : cs = sm.scratch.scratch_buf[((sq.scratch.scratch_buf[(sc.toNat +
            (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32]'(by rw [← h1]; exact hro_i)).toNat +
            mi.toNat) % 2 ^ 32]'(by rw [← h2]; exact hro_mi_lt) := by
          dsimp only [cs]; exact cmt1_getElem_eq h2
        have hnb : (cs &&& 0x80000000#32) = 0#32 := by rw [hcs_eq]; exact hc
        have hlar := hcs_ok
        unfold Step7RowRefOk at hlar; rw [ite_eq_right (fun h => h hnb)] at hlar
        obtain ⟨hcs_ref, hcs_bd, hcs_lits⟩ := hlar
        have hcs2_lt : (BitVec.setWidth 64 cs + 2#64).toNat < sm.core.arena.length := by
          rw [hinv_m.1.core_ok.arena_len_arr]; have := hinv_m.1.core_ok.arena_len_le
          have : cs.toNat + 2 < sm.core.arena_len := by omega
          c0_bound
        c0_hfast_nogrp
        let csz := sm.core.arena[(BitVec.setWidth 64 cs + 2#64).toNat]'hcs2_lt
        have hcsz_eq : csz.toNat = fullArenaClauseSize sm cs.toNat := by
          have h2 : (BitVec.setWidth 64 cs + 2#64).toNat = cs.toNat + 2 := by
            have := hinv_m.1.core_ok.arena_len_le; c0_bound
          unfold fullArenaClauseSize fullArenaClauseSizeCore
          apply congrArg BitVec.toNat; apply Option.some.inj
          rw [← List.getElem?_eq_getElem hcs2_lt, h2,
            List.getElem?_eq_getElem (by rw [hinv_m.1.core_ok.arena_len_arr]
                                         have := hinv_m.1.core_ok.arena_len_le; omega),
            Option.getD_some]
        refine wp_while_state1 (t := i32) (α := BitVec 32 × FullState) (fun x => x.1)
          (fun x => csz.toNat - x.1.toNat)
          (fun (k, sk) mk =>
            k.toNat ≤ csz.toNat ∧
            FullFactorInvW c F0 F_next sk ∧ Step7BvaCommittedOk c sk best_k.toNat ∧
            sk.core.cur_vars = s_p3.core.cur_vars ∧ sk.core.fuel = s0.core.fuel ∧
            sk.core.arena = sm.core.arena ∧ sk.core.arena_len = sm.core.arena_len ∧
            sk.scratch.scratch_buf = sb ∧ sk.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
            sk.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
            sk.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
            (FullMem c sk ⋆ R) mk)
          (fun Jk hJk => by
            c0_hfast
            exact hJk (0#32, sm) mm
              ⟨Nat.zero_le _, hinv_m, hcom_m, hcv_m, hfl_m, rfl, rfl,
               hsb_m, hrs_m, htm_m, htr_m, hmm⟩)
          (fun Jk (k, sk) mk
              ⟨hk_le, hinv_k, hcom_k, hcv_k, hfl_k, har_k, hal_k,
               hsb_k, hrs_k, htm_k, htr_k, hmk⟩ ihk => ?_)
        c0_hfast_nogrp
        · have hk_lt : k.toNat < csz.toNat := by
            have h3 : (BitVec.setWidth 64 cs + 2#64).toNat =
                ((sm.scratch.scratch_buf[((sq.scratch.scratch_buf[(sc.toNat +
                  (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32]'(by rw [← h1]; exact hro_i)).toNat +
                  mi.toNat) % 2 ^ 32]'(by rw [← h2]; exact hro_mi_lt)).toNat +
                  (2 : BitVec 64).toNat) % 2 ^ 64 := by
              rw [BitVec.toNat_add, fid_bv64_32, hcs_eq]; rfl
            have heq : csz = sm.core.arena[((sm.scratch.scratch_buf[((sq.scratch.scratch_buf[(
                sc.toNat + (2 ^ 32 - 1 + qs.toNat)) % 2 ^ 32]'(by rw [← h1]; exact hro_i)).toNat +
                mi.toNat) % 2 ^ 32]'(by rw [← h2]; exact hro_mi_lt)).toNat +
                (2 : BitVec 64).toNat) % 2 ^ 64]'(by rw [← h3]; exact hcs2_lt) := by
              dsimp only [csz]; exact cmt1_getElem_eq h3
            rw [heq]; exact hc
          have hidx_k : (BitVec.setWidth 64 cs + 3#64 + BitVec.setWidth 64 k).toNat <
              sk.core.arena.length := by
            rw [hinv_k.1.core_ok.arena_len_arr]
            have := hinv_k.1.core_ok.arena_len_le; c0_bound
          have hidx_k_eq : (BitVec.setWidth 64 cs + 3#64 + BitVec.setWidth 64 k).toNat =
              cs.toNat + 3 + k.toNat := by
            have := hinv_k.1.core_ok.arena_len_le; c0_bound
          have hdl_lt : (sk.core.arena[(BitVec.setWidth 64 cs + 3#64 +
              BitVec.setWidth 64 k).toNat]'hidx_k).toNat < 2 * sm.core.cur_vars := by
            have hlt_sm : cs.toNat + 3 + k.toNat < sm.core.arena.length := by
              rw [← har_k, ← hidx_k_eq]; exact hidx_k
            have hmem : (sk.core.arena[(BitVec.setWidth 64 cs + 3#64 +
                BitVec.setWidth 64 k).toNat]'hidx_k).toNat ∈ fullArenaClauseLits sm cs.toNat := by
              have h1 := fullArenaClauseLitsCore_getElem (k := sm.core) (r := cs.toNat)
                (j := k.toNat)
                (by change k.toNat < fullArenaClauseSize sm cs.toNat; rw [← hcsz_eq]; exact hk_lt)
                hlt_sm
              have h2 : sk.core.arena[(BitVec.setWidth 64 cs + 3#64 +
                  BitVec.setWidth 64 k).toNat]'hidx_k =
                  sm.core.arena[cs.toNat + 3 + k.toNat]'hlt_sm := by
                apply Option.some.inj
                rw [← List.getElem?_eq_getElem hidx_k, hidx_k_eq, har_k,
                  List.getElem?_eq_getElem]
              rw [h2]; exact List.mem_of_getElem? h1
            exact hcs_lits _ hmem
          have hdl_v : (BitVec.setWidth 64 ((sk.core.arena[(BitVec.setWidth 64 cs + 3#64 +
              BitVec.setWidth 64 k).toNat]'hidx_k) >>> (1 : Nat))).toNat <
              sk.core.flags.length := by
            rw [fid_bv64_32, bv32_lshr_1, hinv_k.1.core_ok.flags_len]
            have := hinv_m.1.core_ok.cur_vars_le; omega
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
            have := hinv_k.1.core_ok.arena_len_le; c0_bound
          c0_hfast_nogrp
          obtain ⟨fl', hfl'_l, hm_fl⟩ : ∃ fl', fl'.length = c.max_vars ∧
              (FullMem c { sk with core := { sk.core with flags := fl' } } ⋆ R) m :=
            ⟨_, by simp only [List.length_set]; exact hinv_k.1.core_ok.flags_len, hm⟩
          let sk_fl : FullState := { sk with core := { sk.core with flags := fl' } }
          have hinv_kfl : FullFactorInvW c F0 F_next sk_fl :=
            cmt_fullFactorInvW_set_flags hinv_k hfl'_l
          fid_call hFactorUnwatch
          refine ⟨c, sk_fl, R, rfl, hinv_kfl.1, (m6_factorWatchesInv_of_w hinv_kfl).layout, hm_fl,
            fun wv' ws' wu' mk' hlen' _ _ _ hwat hmk' => ?_⟩
          c0_hfast
          exact ihk (k + 1#32, _) mk' (by dsimp only; rw [hk1]; omega)
            ⟨by rw [hk1]; omega,
             cmt_fullFactorInvW_unwatch hinv_kfl hlen' (hwat F_next hinv_kfl.2.1.watches),
             hcom_k.congr rfl rfl rfl rfl rfl, hcv_k, hfl_k, har_k, hal_k,
             hsb_k, hrs_k, htm_k, htr_k, hmk'⟩
        · have hcs_ar_lt : (BitVec.setWidth 64 cs).toNat < sk.core.arena.length := by
            rw [fid_bv64_32, hinv_k.1.core_ok.arena_len_arr]
            have := hinv_k.1.core_ok.arena_len_le; omega
          have hcs_ref_k : cs.toNat ∈ fullArenaClauseRefs sk := by
            unfold fullArenaClauseRefs fullArenaClauseRefsCore
            rw [har_k, hal_k]; exact hcs_ref
          c0_hfast
          have hset_mg : sk.core.arena.set (BitVec.setWidth 64 cs).toNat
                (sk.core.arena[(BitVec.setWidth 64 cs).toNat]'hcs_ar_lt ||| 524288) =
              sk.core.arena.set cs.toNat (fullArenaHdr sk cs.toNat ||| 0x00080000#32) := by
            have hlt2 : cs.toNat < sk.core.arena.length := by rwa [fid_bv64_32] at hcs_ar_lt
            have hget : sk.core.arena[(BitVec.setWidth 64 cs).toNat]'hcs_ar_lt =
                fullArenaHdr sk cs.toNat := by
              unfold fullArenaHdr fullArenaHdrCore
              rw [List.getElem?_eq_getElem hlt2, Option.getD_some]
              exact cmt1_getElem_eq (fid_bv64_32 cs)
            rw [hget, fid_bv64_32]; rfl
          dsimp only [cs, ro_q] at hset_mg; dsimp only at hm; rw [hset_mg] at hm
          exact hJga (gai + 3#64 + BitVec.setWidth 64 csz, _) m
            ⟨(cmt_fullFactorInvW_markGarb hinv_k hcs_ref_k).1,
             Step7BvaCommittedOk.of_markGarb hinv_k hcs_ref_k hcom_k,
             hcv_k, hfl_k, hsb_k, hrs_k, htm_k, htr_k, hm⟩
    · c0_hfast
      exact ih4 (mi, gai, qs - 1, sm) mm (by dsimp only; rw [hqs1]; omega)
        ⟨by rw [hqs1]; omega, hinv_m, hcom_m, hcv_m, hfl_m, hsb_m, hrs_m, htm_m, htr_m, hmm⟩
  -- Epilogue
  refine wp_join0 (fun m1 => ∃ ag1,
      let s1 := { sq with core := { sq.core with arena_garbage := ag1 } }
      FullFactorInvW c F0 F_next s1 ∧ Step7BvaCommittedOk c s1 best_k.toNat ∧ (FullMem c s1 ⋆ R) m1)
    (fun _ m1 ⟨ag1, hinv1, hcom1, hm1⟩ => ?_)
    (fun J1 hJ1 => by
      c0_hfast_nogrp
      · c0_hfast
        exact hJ1 m ⟨sq.core.arena_garbage + ga, cmt_fullFactorInvW_set_garb hinv_q _,
          hcom_q.congr rfl rfl rfl rfl rfl, hm⟩
      · c0_hfast; exact hJ1 mq ⟨sq.core.arena_garbage, hinv_q, hcom_q, hmq⟩)
  let s1 : FullState := { sq with core := { sq.core with arena_garbage := ag1 } }
  refine wp_join0 (fun m2 => ∃ ni2,
      let s2 := { s1 with core := { s1.core with num_irred := ni2 } }
      FullFactorInvW c F0 F_next s2 ∧ Step7BvaCommittedOk c s2 best_k.toNat ∧ (FullMem c s2 ⋆ R) m2)
    (fun _ m2 ⟨ni2, hinv2, hcom2, hm2⟩ => ?_)
    (fun J2 hJ2 => by
      c0_hfast_nogrp
      · c0_hfast
        exact hJ2 m ⟨s1.core.num_irred + irred, cmt_fullFactorInvW_set_irred hinv1 _,
          hcom1.congr rfl rfl rfl rfl rfl, hm⟩
      · c0_hfast; exact hJ2 m1 ⟨s1.core.num_irred, hinv1, hcom1, hm1⟩)
  let s2 : FullState := { s1 with core := { s1.core with num_irred := ni2 } }
  refine wp_join0 (fun m3 => ∃ ws3,
      let s3 := { s2 with scratch := { s2.scratch with wsort := ws3 } }
      FullFactorInvW c F0 F_next s3 ∧ Step7BvaCommittedOk c s3 best_k.toNat ∧ (FullMem c s3 ⋆ R) m3)
    (fun _ m3 ⟨ws3, hinv3, hcom3, hm3⟩ => ?_)
    (fun J3 hJ3 => by
      c0_hfast_nogrp
      · fid_call hFill
        refine cmt_fill_wsort_spec hinv2.1 hm2 fun ws3 m3 hws3 hm3 => ?_
        c0_hfast
        exact hJ3 m3 ⟨ws3, cmt_fullFactorInvW_set_wsort hinv2 hws3,
          hcom2.congr rfl rfl rfl rfl rfl, hm3⟩
      · c0_hfast; exact hJ3 m2 ⟨s2.scratch.wsort, hinv2, hcom2, hm2⟩)
  let s3 : FullState := { s2 with scratch := { s2.scratch with wsort := ws3 } }
  have hfr0_rp : (BitVec.setWidth 64 ((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat <
      s3.core.repr.length := by
    rw [fid_bv64_32, hfresh_nat, hinv3.1.core_ok.repr_len]; omega
  have hfr1_rp : (BitVec.setWidth 64 (((cv64.setWidth 32) <<< (1 : BitVec 32)) ^^^ 1#32)).toNat <
      (s3.core.repr.set (BitVec.setWidth 64 ((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat
        (best_k + 1#32)).length := by
    rw [List.length_set, fid_bv64_32, hfresh1_nat, hinv3.1.core_ok.repr_len]; omega
  c0_hfast
  refine hQ true _ m ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm
  · exact (cmt_fullFactorInvW_set_bva_cnt
      (fullFactorInvW_set_repr hinv3 (by simp [hinv3.1.core_ok.repr_len])) _).toFactorDense
  · dsimp only [s3, s2, s1]; omega
  · intro _; dsimp only [s3, s2, s1]; omega
  · intro _; exact hcom3.congr rfl rfl rfl rfl rfl
  · exact hfl_q
  · exact htm_q
  · exact htr_q

/-! ## 2. Phase 3 Reverse Compaction & Combined Exit WP -/

private theorem cmt_ok_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hFill : ∀ a m Q X, Limits.Spec.m7FillU64Spec a m Q X →
      Γ "kissat_fill_u64" [i64, i64, i64] [] a m Q X)
    (hFactorUnwatch : ∀ a m Q X, Watch.Spec.fullFactorUnwatchSpec a m Q X →
      Γ "kissat_factor_unwatch_large" [i64, i32, i32] [] a m Q X)
    {c : FullCfg} {F0 : CNF Nat} {F_cur F_next : List (List Nat)} {s0 s : FullState}
    {R : Mem 64 → Prop} {best_k sc brow_off mn si m_v : Val i32}
    {dd0 dd1 ok1 dd2 ok2 : Bool} {cv64 garb irred nar nw nw_b : Val i64} {bump : Nat}
    {mp : Mem 64}
    (hl0 : s0.LengthsOk c) (hw0 : FullFactorWitnessInv c F0 F_cur s0.core)
    (hinv : FullFactorInvW c F0 F_next s) (hext : CommitArenaExt s0 s)
    (hcv_eq : s.core.cur_vars = s0.core.cur_vars + 1)
    (hcv64 : cv64 = BitVec.ofNat 64 s0.core.cur_vars)
    (hbk1 : 1 ≤ best_k.toNat) (hbk_sc : best_k.toNat < fidStepsCap c.scratch_cap)
    (hsc_eq : sc = BitVec.ofNat 32 (fidStepsCap c.scratch_cap))
    (hmn_eq : mn.toNat = (s0.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap +
      best_k.toNat]?.getD 0#32).toNat)
    (hmat : Step7BvaMatrixInv c F_cur s0 (best_k.toNat + 1) bump)
    (hsb_eq : s.scratch.scratch_buf = s0.scratch.scratch_buf)
    (hres : s.scratch.res_sz = BitVec.ofNat 64 best_k.toNat)
    (hfuel : s.core.fuel = s0.core.fuel)
    (htm : s.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (htr : s.scratch.tarjan_reach = s0.scratch.tarjan_reach)
    (hmp : (FullMem c s ⋆ R) mp)
    (hQ : ∀ (ok : Bool) s' m',
      FullFactorDenseInv c F0 s' → s0.core.cur_vars ≤ s'.core.cur_vars →
      (ok = true → s0.core.cur_vars < s'.core.cur_vars) →
      (ok = true → Step7BvaCommittedOk c s' best_k.toNat) →
      s'.core.fuel = s0.core.fuel →
      s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      s'.scratch.tarjan_reach = s0.scratch.tarjan_reach →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (cmtThen (cmtP2ExitExpr (nar := nar) (nw := nw) (nw_b := nw_b) c.hdr best_k sc
      c.pArena c.pScratchBuf c.pWsort c.pFlags c.pWvec brow_off mn dd0 cv64 c.pRepr c.pTmp si
      dd1 ok1 m_v dd2 ok2 garb irred c.pVals c.pWstk)) mp := by
  have hscr := c.hscr; have hsc_le := fidStepsCap_le_256 c.scratch_cap
  have h4sc := fidStepsCap_mul4_le c.scratch_cap; unfold dimacsBound at *
  have hsc_nat : sc.toNat = fidStepsCap c.scratch_cap := by
    rw [hsc_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun x => x.1)
    (fun x => x.1.toNat)
    (fun (fs_i, sb) m3 =>
      fs_i.toNat ≤ best_k.toNat ∧
      Step7BvaCompactInv c s0 s best_k.toNat mn.toNat fs_i.toNat sb ∧
      (FullMem c { s with scratch := { s.scratch with scratch_buf := sb } } ⋆ R) m3)
    (fun J3 hJ3 => by
      c0_hfast
      have hc0 := step7BvaCompactInv_init hl0 hinv.1 hw0 hext (by omega) hbk_sc hmat
      dsimp only at hc0; rw [← hmn_eq] at hc0
      exact hJ3 (best_k, s0.scratch.scratch_buf) mp ⟨Nat.le_refl _, hc0, by rwa [← hsb_eq]⟩)
    (fun J3 (fs_i, sb) m3 ⟨hfs_le, hcomp, hm3⟩ ih3 => ?_)
  clear hmp
  c0_hfast_nogrp
  · have hfs_pos : 0 < fs_i.toNat := by assumption
    have hsb_l := hcomp.1
    have hfs_sub : (fs_i - 1#32).toNat = fs_i.toNat - 1 := s9_bv32_sub1 hfs_pos
    have hro_idx : (BitVec.setWidth 64 (sc + (fs_i - 1))).toNat < sb.length := by
      rw [fid_bv64_32, hsb_l]; c0_bound
    have hpo_idx : (BitVec.setWidth 64 (3 * sc + fs_i)).toNat < sb.length := by
      rw [fid_bv64_32, hsb_l]; c0_bound
    let ro_prev := sb[(BitVec.setWidth 64 (sc + (fs_i - 1))).toNat]'hro_idx
    let po_s := sb[(BitVec.setWidth 64 (3 * sc + fs_i)).toNat]'hpo_idx
    have hro_nat : ro_prev.toNat =
        (s0.scratch.scratch_buf[fidStepsCap c.scratch_cap +
          (fs_i.toNat - 1)]?.getD 0#32).toNat := by
      have hi : (BitVec.setWidth 64 (sc + (fs_i - 1))).toNat =
          fidStepsCap c.scratch_cap + (fs_i.toNat - 1) := by rw [fid_bv64_32]; c0_bound
      dsimp only [ro_prev]; apply congrArg BitVec.toNat; apply Option.some.inj
      rw [← List.getElem?_eq_getElem hro_idx, hi, hcomp.2.2.1 (fs_i.toNat - 1) (by omega),
        List.getElem?_eq_getElem (by rw [hl0.scratch_ok.scratch_buf_len]; omega), Option.getD_some]
    have hpo_nat : po_s.toNat =
        (s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap + fs_i.toNat]?.getD 0#32).toNat := by
      have hi : (BitVec.setWidth 64 (3 * sc + fs_i)).toNat =
          3 * fidStepsCap c.scratch_cap + fs_i.toNat := by rw [fid_bv64_32]; c0_bound
      dsimp only [po_s]; apply congrArg BitVec.toNat; apply Option.some.inj
      rw [← List.getElem?_eq_getElem hpo_idx, hi, hcomp.2.2.2.1 fs_i.toNat hfs_le,
        List.getElem?_eq_getElem (by rw [hl0.scratch_ok.scratch_buf_len]; omega), Option.getD_some]
    c0_hfast_nogrp
    refine wp_join_state1 (t := i32) (α := BitVec 32) id
      (fun po_prev mp0 => mp0 = m3 ∧
        (1 < fs_i.toNat → po_prev.toNat =
          (s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap +
            (fs_i.toNat - 1)]?.getD 0#32).toNat))
      (fun _ po_prev mp0 ⟨hmp0, hpop_nat⟩ => ?_)
      (fun Jpop hJpop => by
        c0_hfast_nogrp
        · have hfs1 : 1 < fs_i.toNat := by assumption
          have hpop_idx : (BitVec.setWidth 64 (3 * sc + (fs_i - 1))).toNat < sb.length := by
            rw [fid_bv64_32, hsb_l]; c0_bound
          c0_hfast
          refine hJpop _ m3 ⟨rfl, fun _ => ?_⟩
          have hi : (BitVec.setWidth 64 (3 * sc + (fs_i - 1))).toNat =
              3 * fidStepsCap c.scratch_cap + (fs_i.toNat - 1) := by rw [fid_bv64_32]; c0_bound
          dsimp only; apply congrArg BitVec.toNat; apply Option.some.inj
          rw [← List.getElem?_eq_getElem hpop_idx, hi, hcomp.2.2.2.1 (fs_i.toNat - 1) (by omega),
            List.getElem?_eq_getElem (by rw [hl0.scratch_ok.scratch_buf_len]; omega),
            Option.getD_some]
        · have hfs1 : ¬ (1 < fs_i.toNat) := by assumption
          c0_hfast; exact hJpop 0#32 m3 ⟨rfl, fun h => absurd h hfs1⟩)
    rw [hmp0]
    have hmn_le_s : mn.toNat ≤
        (s0.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap + fs_i.toNat]?.getD 0#32).toNat := by
      by_cases hfb : fs_i.toNat = best_k.toNat
      · rw [hmn_eq, hfb]; exact Nat.le_refl _
      · rw [hmn_eq]; exact (hmat.2.2 fs_i.toNat best_k.toNat (by omega) (by omega)).1
    have hmn_le_p : mn.toNat ≤
        (s0.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap +
          (fs_i.toNat - 1)]?.getD 0#32).toNat := by
      rw [hmn_eq]; exact (hmat.2.2 (fs_i.toNat - 1) best_k.toNat (by omega) (by omega)).1
    have hrow_s := hmat.1.2.2.2.2.2 fs_i.toNat (by omega)
    have hrow_p := hmat.1.2.2.2.2.2 (fs_i.toNat - 1) (by omega)
    refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun x => x.1)
      (fun x => mn.toNat - x.1.toNat)
      (fun (fi, sbi) mfi =>
        fi.toNat ≤ mn.toNat ∧
        Step7BvaCompactInv c s0 s best_k.toNat mn.toNat fs_i.toNat sbi ∧
        (FullMem c { s with scratch := { s.scratch with scratch_buf := sbi } } ⋆ R) mfi)
      (fun Jfi hJfi => by c0_hfast; exact hJfi (0#32, sb) m3 ⟨Nat.zero_le _, hcomp, hm3⟩)
      (fun Jfi (fi, sbi) mfi ⟨hfi_le, hci, hmfi⟩ ihfi => ?_)
    have hsbi_l := hci.1
    c0_hfast_nogrp
    · have hfi_lt : fi.toNat < mn.toNat := by assumption
      have hpo_fi_lt : (BitVec.setWidth 64 (po_s + fi)).toNat < sbi.length := by
        rw [fid_bv64_32, hsbi_l]
        have := (hrow_s.2.2.2.2.1 hfs_pos).2; have := hmat.1.2.2.2.2.1; c0_bound
      c0_hfast_nogrp
      let fj := sbi[(BitVec.setWidth 64 (po_s + fi)).toNat]'hpo_fi_lt
      have hfj_lt : fj.toNat <
          (s0.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap +
            (fs_i.toNat - 1)]?.getD 0#32).toNat := by
        have hi : (BitVec.setWidth 64 (po_s + fi)).toNat =
            (s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap + fs_i.toNat]?.getD 0#32).toNat +
              fi.toNat := by
          rw [fid_bv64_32, ← hpo_nat]; have := (hrow_s.2.2.2.2.1 hfs_pos).2
          have := hmat.1.2.2.2.2.1; c0_bound
        have h1 := (hci.2.2.2.2.2 fs_i.toNat hfs_le).2 hfs_pos fi.toNat (by omega)
        have h2 : fj = sbi[(s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap +
            fs_i.toNat]?.getD 0#32).toNat + fi.toNat]?.getD 0#32 := by
          dsimp only [fj]; rw [← hi, List.getElem?_eq_getElem hpo_fi_lt, Option.getD_some]
        rw [h2]; exact h1
      refine wp_join0 (fun mfj => ∃ sbi1,
          Step7BvaCompactInv c s0 s best_k.toNat mn.toNat fs_i.toNat sbi1 ∧
          (FullMem c { s with scratch := { s.scratch with scratch_buf := sbi1 } } ⋆ R) mfj)
        (fun _ mfj ⟨sbi1, hci1, hmfj⟩ => by
          have hsbi1_l := hci1.1
          have hro_fi : (BitVec.setWidth 64 (ro_prev + fi)).toNat < sbi1.length := by
            rw [fid_bv64_32, hsbi1_l]; have := hrow_p.2.2.2.1; have := hmat.1.2.2.2.2.1; c0_bound
          have hro_fj : (BitVec.setWidth 64 (ro_prev + fj)).toNat < sbi1.length := by
            rw [fid_bv64_32, hsbi1_l]; have := hrow_p.2.2.2.1; have := hmat.1.2.2.2.2.1; c0_bound
          have hfi1 : (fi + 1#32).toNat = fi.toNat + 1 := by
            have := hrow_p.2.2.2.1; have := hmat.1.2.2.2.2.1; c0_bound
          c0_hfast
          have hset_eq : sbi1.set (BitVec.setWidth 64 (ro_prev + fi)).toNat
                (sbi1[(BitVec.setWidth 64 (ro_prev + fj)).toNat]'hro_fj) =
              sbi1.set ((s0.scratch.scratch_buf[fidStepsCap c.scratch_cap +
                (fs_i.toNat - 1)]?.getD 0#32).toNat + fi.toNat)
                (sbi1[(s0.scratch.scratch_buf[fidStepsCap c.scratch_cap +
                  (fs_i.toNat - 1)]?.getD 0#32).toNat + fj.toNat]?.getD 0#32) := by
            have h1 : (BitVec.setWidth 64 (ro_prev + fi)).toNat =
                (s0.scratch.scratch_buf[fidStepsCap c.scratch_cap +
                  (fs_i.toNat - 1)]?.getD 0#32).toNat + fi.toNat := by
              rw [fid_bv64_32, ← hro_nat]; have := hrow_p.2.2.2.1
              have := hmat.1.2.2.2.2.1; c0_bound
            have h2 : (BitVec.setWidth 64 (ro_prev + fj)).toNat =
                (s0.scratch.scratch_buf[fidStepsCap c.scratch_cap +
                  (fs_i.toNat - 1)]?.getD 0#32).toNat + fj.toNat := by
              rw [fid_bv64_32, ← hro_nat]; have := hrow_p.2.2.2.1
              have := hmat.1.2.2.2.2.1; c0_bound
            rw [← h1, ← h2, List.getElem?_eq_getElem hro_fj, Option.getD_some]
          dsimp only [ro_prev, po_s, fj] at hset_eq; dsimp only at hm; rw [hset_eq] at hm
          exact ihfi (fi + 1#32, _) m (by dsimp only; rw [hfi1]; omega)
            ⟨by rw [hfi1]; omega,
             step7BvaCompactInv_set_row hmat hci1 (by omega) (by omega) hfj_lt, hm⟩)
        (fun Jp hJp => by
          c0_hfast_nogrp
          · have hfs1 : 1 < fs_i.toNat := by assumption
            have hpp := hpop_nat hfs1
            have hpop_fi : (BitVec.setWidth 64 (po_prev + fi)).toNat < sbi.length := by
              rw [fid_bv64_32, hsbi_l]; have := (hrow_p.2.2.2.2.1 (by omega)).2
              have := hmat.1.2.2.2.2.1; c0_bound
            have hpop_fj : (BitVec.setWidth 64 (po_prev + fj)).toNat < sbi.length := by
              rw [fid_bv64_32, hsbi_l]; have := (hrow_p.2.2.2.2.1 (by omega)).2
              have := hmat.1.2.2.2.2.1; c0_bound
            c0_hfast
            have hset_eq : sbi.set (BitVec.setWidth 64 (po_prev + fi)).toNat
                  (sbi[(BitVec.setWidth 64 (po_prev + fj)).toNat]'hpop_fj) =
                sbi.set ((s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap +
                  (fs_i.toNat - 1)]?.getD 0#32).toNat + fi.toNat)
                  (sbi[(s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap +
                    (fs_i.toNat - 1)]?.getD 0#32).toNat + fj.toNat]?.getD 0#32) := by
              have h1 : (BitVec.setWidth 64 (po_prev + fi)).toNat =
                  (s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap +
                    (fs_i.toNat - 1)]?.getD 0#32).toNat + fi.toNat := by
                rw [fid_bv64_32, ← hpp]; have := (hrow_p.2.2.2.2.1 (by omega)).2
                have := hmat.1.2.2.2.2.1; c0_bound
              have h2 : (BitVec.setWidth 64 (po_prev + fj)).toNat =
                  (s0.scratch.scratch_buf[3 * fidStepsCap c.scratch_cap +
                    (fs_i.toNat - 1)]?.getD 0#32).toNat + fj.toNat := by
                rw [fid_bv64_32, ← hpp]; have := (hrow_p.2.2.2.2.1 (by omega)).2
                have := hmat.1.2.2.2.2.1; c0_bound
              rw [← h1, ← h2, List.getElem?_eq_getElem hpop_fj, Option.getD_some]
            dsimp only [po_s, fj] at hset_eq; dsimp only [id] at hm; rw [hset_eq] at hm
            exact hJp m ⟨_, step7BvaCompactInv_set_par hmat hci (by omega) (by omega)
              (by omega) hfj_lt, hm⟩
          · c0_hfast; exact hJp mfi ⟨sbi, hci, hmfi⟩)
    · have hlen_idx : (BitVec.setWidth 64 (2 * sc + (fs_i - 1))).toNat < sbi.length := by
        rw [fid_bv64_32, hsbi_l]; c0_bound
      c0_hfast
      have hset_eq : sbi.set (BitVec.setWidth 64 (2 * sc + (fs_i - 1))).toNat mn =
          sbi.set (2 * fidStepsCap c.scratch_cap + (fs_i.toNat - 1))
            (BitVec.ofNat 32 mn.toNat) := by
        have h1 : (BitVec.setWidth 64 (2 * sc + (fs_i - 1))).toNat =
            2 * fidStepsCap c.scratch_cap + (fs_i.toNat - 1) := by rw [fid_bv64_32]; c0_bound
        have h2 : BitVec.ofNat 32 mn.toNat = mn := BitVec.eq_of_toNat_eq (by simp)
        rw [h1, h2]
      dsimp only at hm; rw [hset_eq] at hm
      exact ih3 (fs_i - 1#32, _) m (by dsimp only; rw [hfs_sub]; omega)
        ⟨by rw [hfs_sub]; omega,
         by rw [hfs_sub]; exact step7BvaCompactInv_set_len hmat hci hfs_pos hfs_le, hm⟩
  have hfs_zero : fs_i.toNat = 0 := by
    have : ¬ (0 < fs_i.toNat) := by assumption
    omega
  rw [hfs_zero] at hcomp
  let s_p3 : FullState := { s with scratch := { s.scratch with scratch_buf := sb } }
  have hinv_p3 : FullFactorInvW c F0 F_next s_p3 := cmt_fullFactorInvW_set_sb hinv hcomp.1
  have hcom_p3 : Step7BvaCommittedOk c s_p3 best_k.toNat :=
    step7BvaCompactInv_done hmat hcomp (by omega) hmn_eq hres
  have hqn_all : ∀ q ≤ best_k.toNat,
      (s_p3.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap + q]?.getD 0#32).toNat =
        mn.toNat := fun q hq => by
    dsimp only [s_p3]
    rw [hcomp.2.2.2.2.1 q hq, ite_eq_left (Nat.zero_le _), Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt mn.isLt]
  exact cmt_p4_epilogue_wp (brow_off := brow_off) (si := si) (dd0 := dd0) (dd1 := dd1)
    (ok1 := ok1) (dd2 := dd2) (ok2 := ok2) (m_v := m_v) (garb := garb) (irred := irred)
    (fs_i := fs_i) (nar := nar) (nw := nw) (nw_b := nw_b) hFill hFactorUnwatch hinv_p3
    hcom_p3 hcv_eq hcv64 hbk_sc hsc_eq hqn_all hres hfuel htm htr hm3 hQ

theorem cmt_p2_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hFill : ∀ a m Q X, Limits.Spec.m7FillU64Spec a m Q X →
      Γ "kissat_fill_u64" [i64, i64, i64] [] a m Q X)
    (hFactorUnwatch : ∀ a m Q X, Watch.Spec.fullFactorUnwatchSpec a m Q X →
      Γ "kissat_factor_unwatch_large" [i64, i32, i32] [] a m Q X)
    {c : FullCfg} {F0 : CNF Nat} {F_cur F_next : List (List Nat)} {s0 s : FullState}
    {R : Mem 64 → Prop} {best_k sc brow_off mn si m_v : Val i32}
    {dd0 dd1 ok1 dd2 ok2 : Bool} {cv64 garb irred nar nw nw_b : Val i64} {bump : Nat}
    {mp : Mem 64}
    (hl0 : s0.LengthsOk c) (hw0 : FullFactorWitnessInv c F0 F_cur s0.core)
    (hinv : FullFactorInvW c F0 F_next s) (hext : CommitArenaExt s0 s)
    (hcv_eq : s.core.cur_vars = s0.core.cur_vars + 1)
    (hcv64 : cv64 = BitVec.ofNat 64 s0.core.cur_vars)
    (hbk1 : 1 ≤ best_k.toNat) (hbk_sc : best_k.toNat < fidStepsCap c.scratch_cap)
    (hsc_eq : sc = BitVec.ofNat 32 (fidStepsCap c.scratch_cap))
    (hmn_eq : mn.toNat = (s0.scratch.scratch_buf[2 * fidStepsCap c.scratch_cap +
      best_k.toNat]?.getD 0#32).toNat)
    (hmat : Step7BvaMatrixInv c F_cur s0 (best_k.toNat + 1) bump)
    (hsb_eq : s.scratch.scratch_buf = s0.scratch.scratch_buf)
    (hres : s.scratch.res_sz = BitVec.ofNat 64 best_k.toNat)
    (hfuel : s.core.fuel = s0.core.fuel)
    (htm : s.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (htr : s.scratch.tarjan_reach = s0.scratch.tarjan_reach)
    (hmp : (FullMem c s ⋆ R) mp)
    (hQ : ∀ (ok : Bool) s' m',
      FullFactorDenseInv c F0 s' → s0.core.cur_vars ≤ s'.core.cur_vars →
      (ok = true → s0.core.cur_vars < s'.core.cur_vars) →
      (ok = true → Step7BvaCommittedOk c s' best_k.toNat) →
      s'.core.fuel = s0.core.fuel →
      s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      s'.scratch.tarjan_reach = s0.scratch.tarjan_reach →
      (FullMem c s' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (cmtP2ExitExpr (nar := nar) (nw := nw) (nw_b := nw_b) c.hdr best_k sc c.pArena
      c.pScratchBuf c.pWsort c.pFlags c.pWvec brow_off mn dd0 cv64 c.pRepr c.pTmp si dd1 ok1
      m_v dd2 ok2 garb irred c.pVals c.pWstk) mp := by
  rw [cmt_p2_exit_eq_ite (pVals := c.pVals) (pWstk := c.pWstk)]
  c0_hfast_nogrp
  · exact cmt_ok_exit_wp (nar := nar) (nw := nw) (nw_b := nw_b) hFill hFactorUnwatch hl0
      hw0 hinv hext hcv_eq hcv64 hbk1 hbk_sc hsc_eq hmn_eq hmat hsb_eq hres hfuel htm htr
      hmp hQ
  · exact cmt_fail_exit_wp (nar := nar) (nw := nw) (nw_b := nw_b) hFill hinv (by omega) hfuel
      htm htr hmp hQ

/-! ## 3. Shared Inline Binary Clause Addition Helpers & Phase 1 WP (`[2*fv, f_i]`) -/

theorem cmt_unsat_of_bin_conflict {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) {l0 l1 : Nat}
    (h0lt : l0 < 2 * s.core.cur_vars) (h1lt : l1 < 2 * s.core.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, l1]))
    (hf0 : s.core.vals[l0]?.getD 0#8 = 0xFF#8) (hf1 : s.core.vals[l1]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).Unsat := by
  have hcl0 : s.core.stripWatches.cur_level = 0 := h.2.2.2.2.2.1
  refine unsat_of_entails_nil (entails_of_mem_or_false hent fun l hl => ?_)
  right; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · obtain ⟨i, hi, hieq⟩ := (h.2.1.base.vals_false_iff l h0lt).mp hf0
    have hlv := h.2.1.base.lvl_le i hi
    have hlz : (s.core.stripWatches.lvl[(s.core.stripWatches.trl[i]?.getD 0#32).toNat /
        2]?.getD 0#32).toNat = 0 := by rw [hcl0] at hlv; omega
    have hs := h.2.1.base.level0_sound i hi hlz
    rwa [hieq] at hs
  · obtain ⟨i, hi, hieq⟩ := (h.2.1.base.vals_false_iff l h1lt).mp hf1
    have hlv := h.2.1.base.lvl_le i hi
    have hlz : (s.core.stripWatches.lvl[(s.core.stripWatches.trl[i]?.getD 0#32).toNat /
        2]?.getD 0#32).toNat = 0 := by rw [hcl0] at hlv; omega
    have hs := h.2.1.base.level0_sound i hi hlz
    rwa [hieq] at hs

theorem cmt_unit_entails_of_false {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) {l0 l1 : Nat}
    (h0lt : l0 < 2 * s.core.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0, l1]))
    (hf0 : s.core.vals[l0]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l1]) := by
  have hcl0 : s.core.stripWatches.cur_level = 0 := h.2.2.2.2.2.1
  obtain ⟨i, hi, hieq⟩ := (h.2.1.base.vals_false_iff l0 h0lt).mp hf0
  have hlv := h.2.1.base.lvl_le i hi
  have hlz : (s.core.stripWatches.lvl[(s.core.stripWatches.trl[i]?.getD 0#32).toNat /
      2]?.getD 0#32).toNat = 0 := by rw [hcl0] at hlv; omega
  have hs := h.2.1.base.level0_sound i hi hlz
  rw [hieq] at hs
  rw [CNF.entails_clause_def] at hent hs ⊢
  intro α hα
  have h1 := hs α hα
  rw [show l0 ^^^ 1 = litNeg l0 from rfl, sat_cnfClause_litNeg_iff] at h1
  obtain ⟨x, hx, hxs⟩ := (clause_sat_cnfClause_iff α [l0, l1]).mp (hent α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact absurd ((sat_cnfClause_singleton α x).mpr hxs) h1
  · exact (sat_cnfClause_singleton α x).mpr hxs

theorem cmt_entails_self_bin {F_cur : List (List Nat)} {l : Nat}
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, l])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l]) := by
  rw [CNF.entails_clause_def] at hent ⊢
  intro α hα
  obtain ⟨x, hx, hev⟩ := (clause_sat_cnfClause_iff α [l, l]).mp (hent α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact (sat_cnfClause_singleton α x).mpr hev

theorem cmt_fullFactorInvW_assignLevel0 {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s)
    {lit : BitVec 32} (hlt : lit.toNat < 2 * s.core.cur_vars)
    (hun : s.core.vals[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (flags' : List (BitVec 32)) (hfl : flags'.length = c.max_vars)
    (phases' : List (BitVec 8)) (hph : phases'.length = c.max_vars)
    (unass' unfl' : BitVec 64) (hte : s.core.trail_end + 1 ≤ s.core.cur_vars) :
    FullFactorInvW c F0 F_cur
      { s with
        core :=
          { s.core with
            vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', lvl := s.core.lvl.set (lit.toNat / 2) 0#32
            rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
            trl := s.core.trl.set s.core.trail_end lit
            trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
            trail_end := s.core.trail_end + 1
            unassigned := unass', unflushed := unfl' }
        scratch := { s.scratch with phases := phases' } } := by
  have h1 := fullFactorInvW_assignLevel0 h hlt hun hent flags' hfl unass' unfl' hte
  exact ⟨⟨h1.1.core_ok, { h1.1.scratch_ok with phases_len := hph }⟩,
    fullFactorWitnessInv_with_core_aux h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
    h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩

theorem cmt_v8_ne1 {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (_h : FullFactorInvW c F0 F_cur s) {l i : Nat} (_hlt : l < 2 * s.core.cur_vars)
    (hvl : i < s.core.vals.length) (heq : l = i)
    (hgt : BitVec.slt 0#32 (BitVec.signExtend 32 (s.core.vals[i]'hvl)) = false) :
    s.core.vals[l]?.getD 0#8 ≠ 1#8 := by
  subst heq; rw [List.getElem?_eq_getElem hvl, Option.getD_some]
  intro heq2; rw [heq2] at hgt; exact absurd hgt (by decide)

theorem cmt_v8_eq_ff {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) {l i : Nat} (hlt : l < 2 * s.core.cur_vars)
    (hvl : i < s.core.vals.length) (heq : l = i)
    (hne1 : s.core.vals[l]?.getD 0#8 ≠ 1#8)
    (hltz : BitVec.slt (BitVec.signExtend 32 (s.core.vals[i]'hvl)) 0#32 = true) :
    s.core.vals[l]?.getD 0#8 = 0xFF#8 := by
  subst heq
  have hdom := h.2.1.base.vals_domain l hlt
  change s.core.vals[l]?.getD 0#8 = 0#8 ∨ s.core.vals[l]?.getD 0#8 = 1#8 ∨
    s.core.vals[l]?.getD 0#8 = 0xFF#8 at hdom
  rcases hdom with h0 | h1 | h2
  · exfalso; rw [List.getElem?_eq_getElem hvl, Option.getD_some] at h0
    rw [h0] at hltz; exact absurd hltz (by decide)
  · exact absurd h1 hne1
  · exact h2

theorem cmt_v8_eq_z {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) {l i : Nat} (hlt : l < 2 * s.core.cur_vars)
    (hvl : i < s.core.vals.length) (heq : l = i)
    (hne1 : s.core.vals[l]?.getD 0#8 ≠ 1#8)
    (hnlt : BitVec.slt (BitVec.signExtend 32 (s.core.vals[i]'hvl)) 0#32 = false) :
    s.core.vals[l]?.getD 0#8 = 0#8 := by
  subst heq
  have hdom := h.2.1.base.vals_domain l hlt
  change s.core.vals[l]?.getD 0#8 = 0#8 ∨ s.core.vals[l]?.getD 0#8 = 1#8 ∨
    s.core.vals[l]?.getD 0#8 = 0xFF#8 at hdom
  rcases hdom with h0 | h1 | h2
  · exact h0
  · exact absurd h1 hne1
  · exfalso; rw [List.getElem?_eq_getElem hvl, Option.getD_some] at h2
    rw [h2] at hnlt; exact absurd hnlt (by decide)

theorem cmt_bin_dup_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {mc : Mem 64}
    {foff fend : Val i64} {lb : Val i32} {Jdup : Cont [i64, .bool]}
    (hm : (FullMem c s ⋆ R) mc)
    (hle : foff.toNat ≤ fend.toNat) (hbd : fend.toNat ≤ s.core.wstk.length)
    (hJ : ∀ (fp : BitVec 64) (dup : Bool), Jdup (fp, dup, ()) mc) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                  args := (Arg.var p.fst, Arg.var fend, ()) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c.pWstk, Arg.var p_2.fst, ()) }
                      fun p_3 =>
                      Expr.load i32 (Arg.var p_3.fst) fun ld =>
                        Expr.group (sig := [[]])
                          (fun _ =>
                            Blocks.cons
                              (fun _ =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p.fst, Arg.imm 1, ()) }
                                  fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                              Blocks.nil)
                          fun Js =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld, Arg.imm 2147483648, ()) }
                            fun p_4 =>
                            Expr.let_
                              { sig := [i32, i32],
                                code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                                args := (Arg.var p_4.fst, Arg.imm 0, ()) }
                              fun p_5 =>
                              Expr.jnz (Arg.var p_5.fst)
                                (Expr.let_
                                  { sig := [i32, i32], code := OpCode.and i32,
                                    args := (Arg.var ld, Arg.imm 2147483647, ()) }
                                  fun p_6 =>
                                  Expr.let_
                                    { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
                                      args := (Arg.var p_6.fst, Arg.var lb, ()) }
                                    fun p_7 =>
                                    Expr.jnz (Arg.var p_7.fst)
                                      (Expr.jump Jdup (Arg.var p.fst, Arg.imm true, ()))
                                      (Expr.jump Js.fst ()))
                                (Expr.jump Js.fst ()))
                  (Expr.jump Jdup (Arg.var p.fst, Arg.imm false, ())))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var foff, ()))
      mc := by
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun fp => fend.toNat - fp.toNat)
    (fun fp m' => foff.toNat ≤ fp.toNat ∧ fp.toNat ≤ fend.toNat ∧ m' = mc)
    (fun Jlp hJlp => by c0_hfast; exact hJlp foff mc ⟨Nat.le_refl _, hle, rfl⟩)
    (fun Jlp fp m' ⟨hfp_ge, hfp_le, hm'⟩ ihlp => by
      rw [hm']
      c0_hfast_nogrp
      · have hfp_lt : fp.toNat < fend.toNat := by assumption
        have hfp_ws : fp.toNat < s.core.wstk.length := by omega
        c0_hfast_nogrp
        refine wp_join0 (fun m'' => m'' = mc)
          (fun _ m'' hm'' => by
            rw [hm'']
            have hfp1 : (fp + 1#64).toNat = fp.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt]; omega
            c0_hfast
            exact ihlp (fp + 1#64) mc (by rw [hfp1]; omega)
              ⟨by rw [hfp1]; omega, by rw [hfp1]; omega, rfl⟩)
          (fun Jnx hJnx => by
            c0_hfast_nogrp <;> (c0_hfast; first | exact hJ fp true | exact hJnx mc rfl))
      · c0_hfast; exact hJ fp false)

@[expose] def cmtBinPostExpr (h64 pFlags : Val i64) (wp1 wp2 : Bool)
    (fresh_v lb : Val i32) (fl_fresh_bit : BitVec 32) (Jbr : Cont [i64]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 760, ())) fun p =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.jump Jbr (Arg.imm 2, ())))
      Blocks.nil)
    fun Js_1 =>
    Expr.jnz (Arg.var wp1)
      (Expr.jnz (Arg.var wp2)
        (Expr.let_ (Op.mk (.or i32) (Arg.imm 512, Arg.imm 128, ())) fun p =>
         Expr.let_ (Op.mk (.or i32) (Arg.var p.fst, Arg.imm 256, ())) fun p =>
         Expr.let_ (Op.mk (.or i32) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
         Expr.let_ (Op.mk (.or i32) (Arg.var p.fst, Arg.imm 16, ())) fun p =>
         Expr.let_ (Op.mk (.lshr i32) (Arg.var fresh_v, Arg.imm 1, ())) fun p_6 =>
         Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_6.fst, ())) fun p_7 =>
         Expr.let_ (Op.mk (.mul i64) (Arg.var p_7.fst, Arg.imm 4, ())) fun p_8 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var pFlags, Arg.var p_8.fst, ())) fun p_9 =>
         Expr.let_ (Op.mk (.lshr i32) (Arg.var fresh_v, Arg.imm 1, ())) fun p_10 =>
         Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_10.fst, ())) fun p_11 =>
         Expr.let_ (Op.mk (.mul i64) (Arg.var p_11.fst, Arg.imm 4, ())) fun p_12 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var pFlags, Arg.var p_12.fst, ())) fun p_13 =>
         Expr.load i32 (Arg.var p_13.fst) fun ld =>
         Expr.let_ (Op.mk (.or i32) (Arg.var ld, Arg.var p.fst, ())) fun p_14 =>
         Expr.let_ (Op.mk (.or i32) (Arg.var p_14.fst, Arg.imm fl_fresh_bit, ())) fun p_15 =>
         Expr.store (Arg.var p_15.fst) (Arg.var p_9.fst)
           (Expr.let_ (Op.mk (.lshr i32) (Arg.var lb, Arg.imm 1, ())) fun p_16 =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_16.fst, ())) fun p_17 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p_17.fst, Arg.imm 4, ())) fun p_18 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pFlags, Arg.var p_18.fst, ())) fun p_19 =>
            Expr.let_ (Op.mk (.lshr i32) (Arg.var lb, Arg.imm 1, ())) fun p_20 =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_20.fst, ())) fun p_21 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p_21.fst, Arg.imm 4, ())) fun p_22 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pFlags, Arg.var p_22.fst, ())) fun p_23 =>
            Expr.load i32 (Arg.var p_23.fst) fun ld_1 =>
            Expr.let_ (Op.mk (.or i32) (Arg.var ld_1, Arg.var p.fst, ())) fun p_o =>
            Expr.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun (p_24 : Tup Val [i32]) =>
                Expr.let_ (Op.mk (.or i32) (Arg.var p_o.fst, Arg.var p_24.fst, ())) fun p_f =>
                Expr.store (Arg.var p_f.fst) (Arg.var p_19.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 504, ())) fun pn =>
                   Expr.load i64 (Arg.var pn.fst) fun ld_2 =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var ld_2, Arg.imm 1, ())) fun pn1 =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 504, ())) fun pn2 =>
                   Expr.store (Arg.var pn1.fst) (Arg.var pn2.fst)
                     (Expr.jump Jbr (Arg.imm 1, ())))) Blocks.nil)
              fun Js_2 =>
              Expr.let_ (Op.mk (.and i32) (Arg.var lb, Arg.imm 1, ())) fun p_21 =>
              Expr.let_ (Op.mk (.cmp .ne i32) (Arg.var p_21.fst, Arg.imm 0, ())) fun p_22 =>
              Expr.jnz (Arg.var p_22.fst)
                (Expr.jump Js_2.fst (Arg.imm 64, ()))
                (Expr.jump Js_2.fst (Arg.imm 32, ()))))
        (Expr.jump Js_1.fst ()))
      (Expr.jump Js_1.fst ())

theorem cmt_bin_post_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {c : FullCfg} {F0 : CNF Nat} {F_next : List (List Nat)} {sw2 : FullState}
    {R : Mem 64 → Prop} {mw2 : Mem 64} {wp1 wp2 : Bool}
    {fresh_v lb : Val i32} {fl_fresh_bit : BitVec 32} {Jbr : Cont [i64]}
    (hinv : FullFactorInvW c F0 F_next sw2) (hmw2 : (FullMem c sw2 ⋆ R) mw2)
    (hfr_lt : (fresh_v >>> (1 : Nat)).toNat < sw2.core.flags.length)
    (hlb_lt : (lb >>> (1 : Nat)).toNat < sw2.core.flags.length)
    (hOom : ∀ m', FullFactorInvW c F0 F_next { sw2 with core := { sw2.core with oom := 1#64 } } →
      (FullMem c { sw2 with core := { sw2.core with oom := 1#64 } } ⋆ R) m' →
      Jbr (2#64, ()) m')
    (hOk : ∀ (s' : FullState) m', FullFactorInvW c F0 F_next s' →
      s'.core.cur_vars = sw2.core.cur_vars →
      s'.core.arena = sw2.core.arena → s'.core.arena_len = sw2.core.arena_len →
      s'.scratch.scratch_buf = sw2.scratch.scratch_buf →
      s'.scratch.res_sz = sw2.scratch.res_sz → s'.core.fuel = sw2.core.fuel →
      s'.scratch.tarjan_mark = sw2.scratch.tarjan_mark →
      s'.scratch.tarjan_reach = sw2.scratch.tarjan_reach →
      (FullMem c s' ⋆ R) m' → Jbr (1#64, ()) m') :
    wp Γ Q X (cmtBinPostExpr c.hdr c.pFlags wp1 wp2 fresh_v lb fl_fresh_bit Jbr) mw2 := by
  unfold cmtBinPostExpr
  refine wp_join0 (fun m'' => m'' = mw2 ∧ (wp1 = false ∨ wp2 = false)) ?_ ?_
  rotate_left 1
  · intro Jact hJact
    c0_hfast_nogrp
    · have hfr_f : (BitVec.setWidth 64 (fresh_v >>> (1 : Nat))).toNat < sw2.core.flags.length := by
        rw [fid_bv64_32]; exact hfr_lt
      have hlb_f : (BitVec.setWidth 64 (lb >>> (1 : Nat))).toNat <
          (sw2.core.flags.set (BitVec.setWidth 64 (fresh_v >>> (1 : Nat))).toNat
            (sw2.core.flags[(BitVec.setWidth 64 (fresh_v >>> (1 : Nat))).toNat]'hfr_f |||
              512 ||| 128 ||| 256 ||| 8 ||| 16 ||| fl_fresh_bit)).length := by
        rw [List.length_set, fid_bv64_32]; exact hlb_lt
      c0_hfast_nogrp
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
        (fun _ m'' => ∃ fl_1 : List (BitVec 32), fl_1.length = c.max_vars ∧
          (FullMem c { sw2 with core := { sw2.core with flags := fl_1 } } ⋆ R) m'')
        (fun _ fbit m'' ⟨fl_1, hfl_1, hm''⟩ => ?_)
        (fun Jfb hJfb => by
          c0_hfast_nogrp <;>
            (c0_hfast; exact hJfb _ _
              ⟨_, by simp only [List.length_set, hinv.1.core_ok.flags_len], hm⟩))
      have hlb_f' : (BitVec.setWidth 64 (lb >>> (1 : Nat))).toNat < fl_1.length := by
        rw [hfl_1, fid_bv64_32, ← hinv.1.core_ok.flags_len]; exact hlb_lt
      c0_hfast
      refine hOk _ m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm
      · exact cmt_fullFactorInvW_set_num_binary
          (cmt_fullFactorInvW_set_flags hinv (by simp only [List.length_set, hfl_1]))
          (sw2.core.num_binary + 1#64)
      all_goals rfl
    · exact hJact mw2 ⟨rfl, Or.inr (by cases wp2 <;> first | contradiction | rfl)⟩
    · exact hJact mw2 ⟨rfl, Or.inl (by cases wp1 <;> first | contradiction | rfl)⟩
  · rintro _ m'' ⟨hm'', _⟩
    rw [hm'']
    c0_hfast
    exact hOom m (fullFactorInvW_set_oom hinv 1#64) hm

@[expose] def cmtBinPushPostExpr (h64 pFlags : Val i64) (dd_a : Bool)
    (litA litB fresh_v lb : Val i32) (fl_fresh_bit : BitVec 32) (J4b : Cont [.bool, i64]) :
    Expr Val Cont [.bool] :=
  Expr.let_ (Op.mk (.and i32) (Arg.var litB, Arg.imm 2147483647#32, ())) fun b0m =>
  Expr.let_ (Op.mk (.or i32) (Arg.var b0m.fst, Arg.imm 2147483648#32, ())) fun b0 =>
  Expr.let_ (Op.mk (.and i32) (Arg.var litA, Arg.imm 2147483647#32, ())) fun b1m =>
  Expr.let_ (Op.mk (.or i32) (Arg.var b1m.fst, Arg.imm 2147483648#32, ())) fun b1 =>
  Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 56, ())) fun pw1p =>
  Expr.load i64 (Arg.var pw1p.fst) fun pw_b1 =>
  Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
    (Arg.var h64, Arg.var litA, Arg.var b0.fst, Arg.imm 0#32, Arg.imm 1#32, ()) fun wp1 =>
  Expr.group (sig := [[.bool]])
    (fun _ => Blocks.cons (fun (d1 : Tup Val [.bool]) =>
      Expr.group (sig := [[.bool, .bool]])
        (fun _ => Blocks.cons (fun (dw2 : Tup Val [.bool, .bool]) =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun (br_b : Tup Val [i64]) =>
              Expr.jump J4b (Arg.var dw2.fst, Arg.var br_b.fst, ())) Blocks.nil)
            (fun Jbr => cmtBinPostExpr h64 pFlags wp1.fst dw2.snd.fst fresh_v lb fl_fresh_bit
              Jbr.fst)) Blocks.nil)
        (fun Jwp2 =>
          Expr.jnz (Arg.var wp1.fst)
            (Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 56, ())) fun pw2p =>
             Expr.load i64 (Arg.var pw2p.fst) fun pw_b2 =>
             Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
               (Arg.var h64, Arg.var litB, Arg.var b1.fst, Arg.imm 0#32, Arg.imm 1#32, ())
               fun wp2 =>
             Expr.group (sig := [[.bool]])
               (fun _ => Blocks.cons (fun (d2 : Tup Val [.bool]) =>
                 Expr.jump Jwp2.fst (Arg.var d2.fst, Arg.var wp2.fst, ())) Blocks.nil)
               (fun Jd2 =>
                 Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 56, ())) fun pw2c =>
                 Expr.load i64 (Arg.var pw2c.fst) fun wl2 =>
                 Expr.let_ (Op.mk (.cmp .ult i64) (Arg.var wl2, Arg.var pw_b2, ())) fun cmp2 =>
                 Expr.jnz (Arg.var cmp2.fst)
                   (Expr.jump Jd2.fst (Arg.imm true, ()))
                   (Expr.jump Jd2.fst (Arg.var d1.fst, ()))))
            (Expr.jump Jwp2.fst (Arg.var d1.fst, Arg.imm false, ())))) Blocks.nil)
    (fun Jd1 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var h64, Arg.imm 56, ())) fun pw1c =>
      Expr.load i64 (Arg.var pw1c.fst) fun wl1 =>
      Expr.let_ (Op.mk (.cmp .ult i64) (Arg.var wl1, Arg.var pw_b1, ())) fun cmp1 =>
      Expr.jnz (Arg.var cmp1.fst)
        (Expr.jump Jd1.fst (Arg.imm true, ()))
        (Expr.jump Jd1.fst (Arg.var dd_a, ())))

theorem cmt_bin_push_post_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hWatchPush : ∀ a m Q X, fullWatchPushSpec a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X)
    {c : FullCfg} {F0 : CNF Nat} {F_next : List (List Nat)} {sc1 : FullState}
    {R : Mem 64 → Prop} {mc1 : Mem 64} {dd_a : Bool} {litA litB fresh_v lb : Val i32}
    {fl_fresh_bit : BitVec 32} {J4b : Cont [.bool, i64]}
    (hinv1 : FullFactorInvW c F0 F_next sc1) (hmc1 : (FullMem c sc1 ⋆ R) mc1)
    (hlA_lt : litA.toNat < 2 * sc1.core.cur_vars)
    (hlB_lt : litB.toNat < 2 * sc1.core.cur_vars)
    (hentAB : (cnfOfClauses F_next).EntailsClause (cnfClause [litA.toNat, litB.toNat]))
    (hfr_lt : (fresh_v >>> (1 : Nat)).toNat < sc1.core.flags.length)
    (hlb_lt : (lb >>> (1 : Nat)).toNat < sc1.core.flags.length)
    (hJ4b : ∀ dd_b br_b sw3 m3, FullFactorInvW c F0 F_next sw3 →
      sw3.core.cur_vars = sc1.core.cur_vars →
      sw3.core.arena = sc1.core.arena → sw3.core.arena_len = sc1.core.arena_len →
      sw3.scratch.scratch_buf = sc1.scratch.scratch_buf →
      sw3.scratch.res_sz = sc1.scratch.res_sz → sw3.core.fuel = sc1.core.fuel →
      sw3.scratch.tarjan_mark = sc1.scratch.tarjan_mark →
      sw3.scratch.tarjan_reach = sc1.scratch.tarjan_reach →
      (FullMem c sw3 ⋆ R) m3 → J4b (dd_b, br_b, ()) m3) :
    wp Γ Q X (cmtBinPushPostExpr c.hdr c.pFlags dd_a litA litB fresh_v lb fl_fresh_bit J4b)
      mc1 := by
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hinv1.1.core_ok.cur_vars_le
  let b0 : BitVec 32 := (litB &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  let b1 : BitVec 32 := (litA &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  have hb0_mask : (b0 &&& 0x7FFFFFFF#32) = litB := by
    dsimp only [b0]
    rw [BitVec.and_or_distrib_right,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero,
      BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl]
    exact FullBvaFwdTactics.bv32_and_mask_eq (by omega)
  have hb1_mask : (b1 &&& 0x7FFFFFFF#32) = litA := by
    dsimp only [b1]
    rw [BitVec.and_or_distrib_right,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero,
      BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl]
    exact FullBvaFwdTactics.bv32_and_mask_eq (by omega)
  have hb0_flag : (b0 &&& 0x80000000#32) ≠ 0#32 := by
    dsimp only [b0]; rw [BitVec.and_or_distrib_right]
    intro heq; have h1 := congrArg (·[31]'(by decide)) heq; revert h1; simp [BitVec.getElem_or]
  have hb1_flag : (b1 &&& 0x80000000#32) ≠ 0#32 := by
    dsimp only [b1]; rw [BitVec.and_or_distrib_right]
    intro heq; have h1 := congrArg (·[31]'(by decide)) heq; revert h1; simp [BitVec.getElem_or]
  have hb0_ne : b0 ≠ 0xFFFFFFFF#32 := by
    intro h; have := congrArg (fun v : BitVec 32 => (v &&& 0x7FFFFFFF#32).toNat) h
    rw [hb0_mask, show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32).toNat = 0x7FFFFFFF from rfl]
      at this
    omega
  have hb1_ne : b1 ≠ 0xFFFFFFFF#32 := by
    intro h; have := congrArg (fun v : BitVec 32 => (v &&& 0x7FFFFFFF#32).toNat) h
    rw [hb1_mask, show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32).toNat = 0x7FFFFFFF from rfl]
      at this
    omega
  have hlay1 := (m6_factorWatchesInv_of_w hinv1).layout
  unfold cmtBinPushPostExpr
  c0_hfast_nogrp
  fid_call hWatchPush
  refine ⟨c, sc1, R, rfl, hinv1.1, hlay1, (fun _ => hb0_ne), (fun h => absurd h (by decide)),
    hmc1, fun wp1 wv1 ws1 wl1 wu1 wso1 mw1 hlen1 hlay1' hoth1 hok_t1 hok_f1 hmw1 => ?_⟩
  let sw1 : FullState :=
    { sc1 with
      core := { sc1.core with wvec := wv1, wstk := ws1, wlen := wl1, wusable := wu1 }
      scratch := { sc1.scratch with wsort := wso1 } }
  have hinv_w1 : FullFactorInvW c F0 F_next sw1 :=
    m6_fullFactorInvW_of_watchPush_bin hinv1 hlen1 hlay1'
      (fun _ => ⟨hb0_flag, hb0_ne, by rw [hb0_mask]; exact hlB_lt, by rw [hb0_mask]; exact hentAB⟩)
      (by dsimp only [Arg.val] at hoth1; exact hoth1)
      (fun ht => by
        dsimp only [Arg.val] at hok_t1; have h := hok_t1 ht
        exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      (fun hf hl => by dsimp only [Arg.val] at hok_f1; exact (hok_f1 hf).1 hl)
  refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x) (fun _ m'' => m'' = mw1)
    (fun _ dd_1 m'' hm'' => ?_)
    (fun Jd1 hJd1 => by c0_hfast_nogrp <;> (c0_hfast; exact hJd1 _ mw1 rfl))
  rw [hm'']
  refine wp_join_state (α := Bool × Bool × FullState) (fun x => (x.1, x.2.1, ()))
    (fun (_, _, sw2) mw2 => FullFactorInvW c F0 F_next sw2 ∧
      sw2.core.cur_vars = sc1.core.cur_vars ∧ sw2.core.arena = sc1.core.arena ∧
      sw2.core.arena_len = sc1.core.arena_len ∧
      sw2.scratch.scratch_buf = sc1.scratch.scratch_buf ∧
      sw2.scratch.res_sz = sc1.scratch.res_sz ∧ sw2.core.fuel = sc1.core.fuel ∧
      sw2.scratch.tarjan_mark = sc1.scratch.tarjan_mark ∧
      sw2.scratch.tarjan_reach = sc1.scratch.tarjan_reach ∧ (FullMem c sw2 ⋆ R) mw2)
    (fun _ (dd_2, wp2, sw2) mw2
        ⟨hinv_w2, hcv_w2, har_w2, hal_w2, hsb_w2, hrs_w2, hfl_w2, htm_w2, htr_w2, hmw2⟩ => ?_)
    (fun Jwp2 hJwp2 => ?_)
  · refine wp_join_state1 (t := i64) (α := BitVec 64 × FullState) (fun x => x.1)
      (fun (_, sw3) mw3 => FullFactorInvW c F0 F_next sw3 ∧
        sw3.core.cur_vars = sc1.core.cur_vars ∧ sw3.core.arena = sc1.core.arena ∧
        sw3.core.arena_len = sc1.core.arena_len ∧
        sw3.scratch.scratch_buf = sc1.scratch.scratch_buf ∧
        sw3.scratch.res_sz = sc1.scratch.res_sz ∧ sw3.core.fuel = sc1.core.fuel ∧
        sw3.scratch.tarjan_mark = sc1.scratch.tarjan_mark ∧
        sw3.scratch.tarjan_reach = sc1.scratch.tarjan_reach ∧ (FullMem c sw3 ⋆ R) mw3)
      (fun _ (br_b, sw3) mw3 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
        c0_hfast; exact hJ4b dd_2 br_b sw3 mw3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
      (fun Jbr hJbr => ?_)
    dsimp only
    exact cmt_bin_post_wp (fresh_v := fresh_v) (lb := lb) (fl_fresh_bit := fl_fresh_bit)
      hinv_w2 hmw2
      (by rw [hinv_w2.1.core_ok.flags_len, ← hinv1.1.core_ok.flags_len]; exact hfr_lt)
      (by rw [hinv_w2.1.core_ok.flags_len, ← hinv1.1.core_ok.flags_len]; exact hlb_lt)
      (fun m' hi hm' => hJbr (2#64, _) m'
        ⟨hi, hcv_w2, har_w2, hal_w2, hsb_w2, hrs_w2, hfl_w2, htm_w2, htr_w2, hm'⟩)
      (fun s' m' hi h1 h2 h3 h4 h5 h6 h7 h8 hm' => hJbr (1#64, _) m'
        ⟨hi, h1.trans hcv_w2, h2.trans har_w2, h3.trans hal_w2, h4.trans hsb_w2,
         h5.trans hrs_w2, h6.trans hfl_w2, h7.trans htm_w2, h8.trans htr_w2, hm'⟩)
  · c0_hfast_nogrp
    · have hlay_w1 := (m6_factorWatchesInv_of_w hinv_w1).layout
      c0_hfast_nogrp
      fid_call hWatchPush
      refine ⟨c, sw1, R, rfl, hinv_w1.1, hlay_w1, (fun _ => hb1_ne),
        (fun h => absurd h (by decide)),
        hmw1, fun wp2 wv2 ws2 wl2 wu2 wso2 mw2 hlen2 hlay2 hoth2 hok_t2 hok_f2 hmw2 => ?_⟩
      let sw2 : FullState :=
        { sw1 with
          core := { sw1.core with wvec := wv2, wstk := ws2, wlen := wl2, wusable := wu2 }
          scratch := { sw1.scratch with wsort := wso2 } }
      have hinv_w2 : FullFactorInvW c F0 F_next sw2 :=
        m6_fullFactorInvW_of_watchPush_bin hinv_w1 hlen2 hlay2
          (fun ht => ⟨hb1_flag, hb1_ne, by rw [hb1_mask]; exact hlA_lt,
            by rw [hb1_mask]; exact clause_entails_of_perm (List.Perm.swap _ _ []) hentAB⟩)
          (by dsimp only [Arg.val] at hoth2; exact hoth2)
          (fun ht => by
            dsimp only [Arg.val] at hok_t2; have h := hok_t2 ht
            exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
          (fun hf hl => by dsimp only [Arg.val] at hok_f2; exact (hok_f2 hf).1 hl)
      refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x) (fun _ m'' => m'' = mw2)
        (fun _ dd_2 m'' hm'' => by
          rw [hm'']; c0_hfast
          exact hJwp2 (dd_2, wp2, sw2) mw2 ⟨hinv_w2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmw2⟩)
        (fun Jd2 hJd2 => by c0_hfast_nogrp <;> (c0_hfast; exact hJd2 _ mw2 rfl))
    · c0_hfast
      exact hJwp2 (dd_1, false, sw1) mw1 ⟨hinv_w1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmw1⟩

theorem cmt_phase1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAssignLvl : ∀ a m Q X, fullAssignLvlSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hWatchPush : ∀ a m Q X, fullWatchPushSpec a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X)
    {c : FullCfg} {F0 : CNF Nat} {F_cur F_next : List (List Nat)} {s0 s : FullState}
    {R : Mem 64 → Prop} {best_k sc brow_off mn : Val i32} {dd0 : Bool}
    {cv64 nar nw nw_b : Val i64} {J_p1 : Cont [i32, .bool, .bool]} {bump : Nat} {mp : Mem 64}
    (hl0 : s0.LengthsOk c) (hinv : FullFactorInvW c F0 F_next s)
    (hcv_eq : s.core.cur_vars = s0.core.cur_vars + 1)
    (hcv64 : cv64 = BitVec.ofNat 64 s0.core.cur_vars)
    (hbk1 : 1 ≤ best_k.toNat) (hbk_sc : best_k.toNat < fidStepsCap c.scratch_cap)
    (hmat : Step7BvaMatrixInv c F_cur s0 (best_k.toNat + 1) bump)
    (hent_pos : ∀ t ≤ best_k.toNat,
      (cnfOfClauses F_next).EntailsClause
        (cnfClause [2 * s0.core.cur_vars, (s0.scratch.scratch_buf[t]?.getD 0#32).toNat]))
    (har_eq : s.core.arena = s0.core.arena) (hal_eq : s.core.arena_len = s0.core.arena_len)
    (hsb_eq : s.scratch.scratch_buf = s0.scratch.scratch_buf)
    (hres : s.scratch.res_sz = BitVec.ofNat 64 best_k.toNat)
    (hfuel : s.core.fuel = s0.core.fuel)
    (htm : s.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (htr : s.scratch.tarjan_reach = s0.scratch.tarjan_reach)
    (hmp : (FullMem c s ⋆ R) mp)
    (hExit : ∀ (si' : BitVec 32) (dd' ok' : Bool) (s' : FullState) (m' : Mem 64),
      FullFactorInvW c F0 F_next s' →
      s'.core.cur_vars = s0.core.cur_vars + 1 →
      s'.core.arena = s0.core.arena → s'.core.arena_len = s0.core.arena_len →
      s'.scratch.scratch_buf = s0.scratch.scratch_buf →
      s'.scratch.res_sz = BitVec.ofNat 64 best_k.toNat →
      s'.core.fuel = s0.core.fuel →
      s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      s'.scratch.tarjan_reach = s0.scratch.tarjan_reach →
      (FullMem c s' ⋆ R) m' → J_p1 (si', dd', ok', ()) m') :
    wp Γ Q X (cmtP1GrpExpr (nar := nar) (nw := nw) (nw_b := nw_b) c.hdr best_k sc c.pArena
      c.pScratchBuf c.pWsort c.pFlags c.pWvec brow_off mn dd0 cv64 c.pRepr c.pTmp
      c.pVals c.pWstk |> cmtGrpK3 J_p1) mp := by
  have hscr := c.hscr; have hmx := c.hmaxv; unfold dimacsBound at *
  have hsc_le := fidStepsCap_le_256 c.scratch_cap
  have h4sc := fidStepsCap_mul4_le c.scratch_cap
  have hfv_lt : s0.core.cur_vars < c.max_vars := by have := hinv.1.core_ok.cur_vars_le; omega
  have hdm_nat : (best_k + 1#32).toNat = best_k.toNat + 1 := by c0_bound
  have hfresh_nat : ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat = 2 * s0.core.cur_vars := by
    rw [hcv64]
    change ((BitVec.ofNat 64 s0.core.cur_vars).setWidth 32 <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine wp_while_state (α := BitVec 32 × Bool × FullState) (fun x => (x.1, x.2.1, ()))
    (fun x => best_k.toNat + 1 - x.1.toNat)
    (fun (si, dd, sc1) mc1 =>
      si.toNat ≤ best_k.toNat + 1 ∧ FullFactorInvW c F0 F_next sc1 ∧
      sc1.core.cur_vars = s0.core.cur_vars + 1 ∧
      sc1.core.arena = s0.core.arena ∧ sc1.core.arena_len = s0.core.arena_len ∧
      sc1.scratch.scratch_buf = s0.scratch.scratch_buf ∧
      sc1.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧ sc1.core.fuel = s0.core.fuel ∧
      sc1.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
      sc1.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧ (FullMem c sc1 ⋆ R) mc1)
    (fun J1 hJ1 => by
      c0_hfast
      exact hJ1 (0#32, dd0, s) mp
        ⟨Nat.zero_le _, hinv, hcv_eq, har_eq, hal_eq, hsb_eq, hres, hfuel, htm, htr, hmp⟩)
    (fun J1 (si, dd, sc1) mc1
        ⟨hsi_le, hinv1, hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hmc1⟩ ih1 => ?_)
  clear hmp
  c0_hfast_nogrp
  rotate_left 1
  · c0_hfast
    exact hExit si dd true sc1 mc1 hinv1 hcv1 har1 hal1 hsb1 hrs1 hfl1 htm1 htr1 hmc1
  have hsi_lt : si.toNat < best_k.toNat + 1 := by
    have : si.toNat < (best_k + 1#32).toNat := by assumption
    rwa [hdm_nat] at this
  have ht_eq : (best_k + 1 - 1 - si).toNat = best_k.toNat - si.toNat := by c0_bound
  have ht_sb : (BitVec.setWidth 64 (best_k + 1 - 1 - si)).toNat <
      sc1.scratch.scratch_buf.length := by
    rw [fid_bv64_32, ht_eq, hinv1.1.scratch_ok.scratch_buf_len]; omega
  c0_hfast_nogrp
  let fs := sc1.scratch.scratch_buf[(BitVec.setWidth 64 (best_k + 1 - 1 - si)).toNat]'ht_sb
  have hfs_eq : fs.toNat = (s0.scratch.scratch_buf[best_k.toNat - si.toNat]?.getD 0#32).toNat := by
    dsimp only [fs]; apply congrArg BitVec.toNat; apply Option.some.inj
    rw [← List.getElem?_eq_getElem ht_sb, fid_bv64_32, ht_eq, hsb1,
      List.getElem?_eq_getElem (by rw [hl0.scratch_ok.scratch_buf_len]; omega), Option.getD_some]
  have hfs_lt : fs.toNat < 2 * s0.core.cur_vars := by
    rw [hfs_eq]; exact (hmat.1.2.2.2.2.2 (best_k.toNat - si.toNat) (by omega)).1
  have hfr_wv : ((BitVec.setWidth 64 ((cv64.setWidth 32) <<< (1 : BitVec 32)) <<< (1 : Nat)) +
      1#64).toNat < sc1.core.wvec.length := by
    rw [hinv1.1.core_ok.wvec_len, BitVec.toNat_add, BitVec.toNat_shiftLeft, fid_bv64_32,
      hfresh_nat, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hfs_wv : ((BitVec.setWidth 64 fs <<< (1 : Nat)) + 1#64).toNat < sc1.core.wvec.length := by
    rw [hinv1.1.core_ok.wvec_len, BitVec.toNat_add, BitVec.toNat_shiftLeft, fid_bv64_32,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  -- Pure read-only `if (!defrag_dirty)` check
  refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m' = mc1)
    (fun _ dd_a m' hm' => ?_)
    (fun Jdd hJdd => by
      c0_hfast_nogrp
      · c0_hfast; exact hJdd dd mc1 rfl
      · c0_hfast_nogrp
        refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => m' = mc1)
          (fun _ na m' hm' => by
            rw [hm']
            refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => m' = mc1)
              (fun _ nb m' hm' => by
                rw [hm']
                refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m' = mc1)
                  (fun _ ddi m' hm' => by rw [hm']; c0_hfast; exact hJdd ddi mc1 rfl)
                  (fun Jdi hJdi => by
                    c0_hfast_nogrp
                    · c0_hfast; exact hJdi true mc1 rfl
                    · c0_hfast; exact hJdi true mc1 rfl
                    · c0_hfast; exact hJdi true mc1 rfl
                    · c0_hfast; exact hJdi true mc1 rfl
                    · refine wp_join0 (fun m' => m' = mc1)
                        (fun _ m' hm' => by
                          rw [hm']; c0_hfast_nogrp <;> (c0_hfast; exact hJdi _ mc1 rfl))
                        (fun Jef hJef => by
                          c0_hfast_nogrp
                          · c0_hfast; exact hJef mc1 rfl
                          · c0_hfast; exact hJef mc1 rfl
                          · c0_hfast; exact hJdi dd mc1 rfl)))
              (fun Jnb hJnb => by
                c0_hfast_nogrp <;> (c0_hfast; exact hJnb _ mc1 rfl)))
          (fun Jna hJna => by
            c0_hfast_nogrp <;> (c0_hfast; exact hJna _ mc1 rfl)))
  rw [hm']
  have hfr_vl : (BitVec.setWidth 64 ((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat <
      sc1.core.vals.length := by
    rw [fid_bv64_32, hfresh_nat, hinv1.1.core_ok.vals_len]; omega
  have hfs_vl : (BitVec.setWidth 64 fs).toNat < sc1.core.vals.length := by
    rw [fid_bv64_32, hinv1.1.core_ok.vals_len]; omega
  have hfr_lt_cv : ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat < 2 * sc1.core.cur_vars := by
    rw [hfresh_nat]; omega
  have hfs_lt_cv : fs.toNat < 2 * sc1.core.cur_vars := by omega
  refine wp_join_state (α := Bool × BitVec 64 × FullState) (fun x => (x.1, x.2.1, ()))
    (fun (_, _, sc2) m2 =>
      FullFactorInvW c F0 F_next sc2 ∧
      sc2.core.cur_vars = s0.core.cur_vars + 1 ∧
      sc2.core.arena = s0.core.arena ∧ sc2.core.arena_len = s0.core.arena_len ∧
      sc2.scratch.scratch_buf = s0.scratch.scratch_buf ∧
      sc2.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
      sc2.core.fuel = s0.core.fuel ∧
      sc2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
      sc2.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
      (FullMem c sc2 ⋆ R) m2)
    (fun _ (dd_b, br, sc2) m2 ⟨hinv2, hcv2, har2, hal2, hsb2, hrs2, hfl2, htm2, htr2, hm2⟩ => by
      c0_hfast_nogrp
      · c0_hfast
        exact hExit si dd_b false sc2 m2 hinv2 hcv2 har2 hal2 hsb2 hrs2 hfl2 htm2 htr2 hm2
      · c0_hfast
        exact hExit si dd_b false sc2 m2 hinv2 hcv2 har2 hal2 hsb2 hrs2 hfl2 htm2 htr2 hm2
      · c0_hfast
        exact hExit si dd_b false sc2 m2 hinv2 hcv2 har2 hal2 hsb2 hrs2 hfl2 htm2 htr2 hm2
      · refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun _ m' => m' = m2)
          (fun _ fbit m' hm' => ?_)
          (fun Jfb hJfb => by c0_hfast_nogrp <;> (c0_hfast; exact hJfb _ m2 rfl))
        rw [hm']
        have hfs_v : (BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat < sc2.core.flags.length := by
          rw [fid_bv64_32, bv32_lshr_1, hinv2.1.core_ok.flags_len]; omega
        have hfr_v : (BitVec.setWidth 64
            (((cv64.setWidth 32) <<< (1 : BitVec 32)) >>> (1 : Nat))).toNat <
            (sc2.core.flags.set (BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat
              (sc2.core.flags[(BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat]'hfs_v ||| 8 |||
                16 ||| fbit)).length := by
          rw [List.length_set, fid_bv64_32, bv32_lshr_1, hfresh_nat, hinv2.1.core_ok.flags_len]
          omega
        let fl3 := (sc2.core.flags.set (BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat
          (sc2.core.flags[(BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat]'hfs_v ||| 8 |||
            16 ||| fbit)).set
          (BitVec.setWidth 64 (((cv64.setWidth 32) <<< (1 : BitVec 32)) >>> (1 : Nat))).toNat
          ((sc2.core.flags.set (BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat
            (sc2.core.flags[(BitVec.setWidth 64 (fs >>> (1 : Nat))).toNat]'hfs_v ||| 8 |||
              16 ||| fbit))[(BitVec.setWidth 64
                (((cv64.setWidth 32) <<< (1 : BitVec 32)) >>> (1 : Nat))).toNat]'hfr_v |||
            8 ||| 16 ||| 32)
        have hfl3_l : fl3.length = c.max_vars := by
          simp only [fl3, List.length_set, hinv2.1.core_ok.flags_len]
        let sc3 : FullState := { sc2 with core := { sc2.core with flags := fl3 } }
        have hinv3 : FullFactorInvW c F0 F_next sc3 := cmt_fullFactorInvW_set_flags hinv2 hfl3_l
        have hsi1 : (si + 1#32).toNat = si.toNat + 1 := by c0_bound
        c0_hfast
        exact ih1 (si + 1#32, dd_b, sc3) m (by dsimp only; rw [hsi1]; omega)
          ⟨by rw [hsi1]; omega, hinv3, hcv2, har2, hal2, hsb2, hrs2, hfl2, htm2, htr2, hm⟩)
    (fun Js hJs => by
      c0_hfast_nogrp
      · c0_hfast
        exact hJs (dd_a, 0#64, sc1) mc1
          ⟨hinv1, hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hmc1⟩
      · c0_hfast
        exact hJs (dd_a, 0#64, sc1) mc1
          ⟨hinv1, hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hmc1⟩
      · c0_hfast
        exact hJs (dd_a, 0#64, sc1) mc1
          ⟨hinv1, hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hmc1⟩
      · have hfr_vl' : ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat < sc1.core.vals.length := by
          rw [← fid_bv64_32 ((cv64.setWidth 32) <<< (1 : BitVec 32))]; exact hfr_vl
        have hfs_vl' : fs.toNat < sc1.core.vals.length := by
          rw [← fid_bv64_32 fs]; exact hfs_vl
        have hfr_idx_eq : ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat =
            2 * (cv64.toNat % 2 ^ 32) % 2 ^ 32 := by
          rw [hfresh_nat, hcv64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hfs_sb_idx : (BitVec.setWidth 64 (best_k + 1 - 1 - si)).toNat =
            (2 ^ 32 - si.toNat + (2 ^ 32 - 1 + (BitVec.toNat best_k + 1))) % 2 ^ 32 := by
          rw [fid_bv64_32, ht_eq]; omega
        have hfs_bv_eq : fs =
            sc1.scratch.scratch_buf[(2 ^ 32 - si.toNat +
              (2 ^ 32 - 1 + (BitVec.toNat best_k + 1))) % 2 ^ 32] := by
          dsimp only [fs]; congr 1
        have hfs_val_idx : fs.toNat =
            sc1.scratch.scratch_buf[(2 ^ 32 - si.toNat +
              (2 ^ 32 - 1 + (BitVec.toNat best_k + 1))) % 2 ^ 32].toNat := by
          rw [hfs_bv_eq]
        have hfr_n1 := cmt_v8_ne1 hinv1 hfr_lt_cv (by rw [← hfr_idx_eq]; exact hfr_vl')
          hfr_idx_eq (by assumption)
        have hfs_n1 := cmt_v8_ne1 hinv1 hfs_lt_cv (by rw [← hfs_val_idx]; exact hfs_vl')
          hfs_val_idx (by assumption)
        have hent_pair : (cnfOfClauses F_next).EntailsClause
            (cnfClause [(((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat, fs.toNat]) := by
          rw [hfresh_nat, hfs_eq]; exact hent_pos (best_k.toNat - si.toNat) (by omega)
        refine wp_join_state (α := Bool × BitVec 64 × FullState) (fun x => (x.1, x.2.1, ()))
          (fun (_, _, sc2) m2 =>
            FullFactorInvW c F0 F_next sc2 ∧ sc2.core.cur_vars = s0.core.cur_vars + 1 ∧
            sc2.core.arena = s0.core.arena ∧ sc2.core.arena_len = s0.core.arena_len ∧
            sc2.scratch.scratch_buf = s0.scratch.scratch_buf ∧
            sc2.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧ sc2.core.fuel = s0.core.fuel ∧
            sc2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
            sc2.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧ (FullMem c sc2 ⋆ R) m2)
          (fun _ (dd_b, br_b, sc2) m2 h2 => by c0_hfast; exact hJs (dd_b, br_b, sc2) m2 h2)
          (fun J2 hJ2 => ?_)
        refine wp_join0 (fun m2 => m2 = mc1 ∧
            ¬ (sc1.core.vals[(((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat]?.getD 0#8 = 0xFF#8 ∧
               sc1.core.vals[fs.toNat]?.getD 0#8 = 0xFF#8))
          (fun _ m2 ⟨hm2, hnot_both⟩ => ?_)
          (fun Jinc hJinc => by
            c0_hfast_nogrp
            · have hfr_neg := cmt_v8_eq_ff hinv1 hfr_lt_cv (by rw [← hfr_idx_eq]; exact hfr_vl')
                hfr_idx_eq hfr_n1 (by assumption)
              have hfs_neg := cmt_v8_eq_ff hinv1 hfs_lt_cv (by rw [← hfs_val_idx]; exact hfs_vl')
                hfs_val_idx hfs_n1 (by assumption)
              have huns := cmt_unsat_of_bin_conflict hinv1 hfr_lt_cv hfs_lt_cv hent_pair
                hfr_neg hfs_neg
              c0_hfast
              exact hJ2 (dd_a, 20#64, _) m
                ⟨fullFactorInvW_set_inconsistent hinv1 huns, hcv1, har1, hal1, hsb1, hrs1,
                  hfl1, htm1, htr1, hm⟩
            · refine hJinc mc1 ⟨rfl, fun ⟨_, hfs_neg⟩ => ?_⟩
              exact absurd (cmt_v8_eq_z hinv1 hfs_lt_cv (by rw [← hfs_val_idx]; exact hfs_vl')
                hfs_val_idx hfs_n1 (by assumption)) (by rw [hfs_neg]; decide)
            · refine hJinc mc1 ⟨rfl, fun ⟨hfr_neg, _⟩ => ?_⟩
              exact absurd (cmt_v8_eq_z hinv1 hfr_lt_cv (by rw [← hfr_idx_eq]; exact hfr_vl')
                hfr_idx_eq hfr_n1 (by assumption)) (by rw [hfr_neg]; decide))
        rw [hm2]
        refine wp_join_state (α := Bool × BitVec 64 × FullState) (fun x => (x.1, x.2.1, ()))
          (fun (_, _, sc2) m2 =>
            FullFactorInvW c F0 F_next sc2 ∧ sc2.core.cur_vars = s0.core.cur_vars + 1 ∧
            sc2.core.arena = s0.core.arena ∧ sc2.core.arena_len = s0.core.arena_len ∧
            sc2.scratch.scratch_buf = s0.scratch.scratch_buf ∧
            sc2.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧ sc2.core.fuel = s0.core.fuel ∧
            sc2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
            sc2.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧ (FullMem c sc2 ⋆ R) m2)
          (fun _ (dd_b, br_b, sc2) m2 h2 => by c0_hfast; exact hJ2 (dd_b, br_b, sc2) m2 h2)
          (fun J3 hJ3 => ?_)
        refine wp_join0 (fun m2 => m2 = mc1 ∧
            (sc1.core.vals[(((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat]?.getD 0#8 = 0xFF#8 ∨
             ((cv64.setWidth 32) <<< (1 : BitVec 32)) = fs))
          (fun _ m2 ⟨hm2', hcond⟩ => by
            rw [hm2']
            have hfs_zero : sc1.core.vals[fs.toNat]?.getD 0#8 = 0#8 := by
              have hdom := hinv1.2.1.base.vals_domain _ hfs_lt_cv
              change sc1.core.vals[_]?.getD 0#8 = 0#8 ∨ sc1.core.vals[_]?.getD 0#8 = 1#8 ∨
                sc1.core.vals[_]?.getD 0#8 = 0xFF#8 at hdom
              rcases hdom with h0 | h1 | h2
              · exact h0
              · exact absurd h1 hfs_n1
              · exfalso; rcases hcond with hfr_neg | heq
                · exact hnot_both ⟨hfr_neg, h2⟩
                · have hdom' := hinv1.2.1.base.vals_domain _ hfr_lt_cv
                  change sc1.core.vals[_]?.getD 0#8 = 0#8 ∨ sc1.core.vals[_]?.getD 0#8 = 1#8 ∨
                    sc1.core.vals[_]?.getD 0#8 = 0xFF#8 at hdom'
                  rw [heq] at hdom'
                  rcases hdom' with h0' | h1' | h2'
                  · rw [h0'] at h2; cases h2
                  · exact hfs_n1 h1'
                  · rw [← heq] at h2; exact hnot_both ⟨h2, h2'⟩
            have hent_fs : (cnfOfClauses F_next).EntailsClause (cnfClause [fs.toNat]) := by
              rcases hcond with hfr_neg | heq
              · exact cmt_unit_entails_of_false hinv1 hfr_lt_cv hent_pair hfr_neg
              · rw [heq] at hent_pair; exact cmt_entails_self_bin hent_pair
            have hte_lt := hinv1.2.1.base.trail_end_lt_of_unassigned hfs_lt_cv hfs_zero
            change sc1.core.trail_end < sc1.core.cur_vars at hte_lt
            fid_call hAssignLvl
            refine ⟨c, sc1, R, rfl, hinv1.1, hmc1, ?_⟩
            rw [ite_eq_right (by
              change ¬ (sc1.core.cur_vars ≤ fs.toNat / 2 ∨ c.max_vars ≤ sc1.core.trail_end ∨
                sc1.core.vals[fs.toNat]?.getD 0#8 ≠ 0#8)
              simp only [hfs_zero, ne_eq, not_true_eq_false, or_false]
              have := hinv1.1.core_ok.cur_vars_le; omega)]
            dsimp only
            intro fl' unass' ph' m' hfl' hph' hm_a
            c0_hfast
            exact hJ3 (dd_a, 1#64, _) m'
              ⟨cmt_fullFactorInvW_assignLevel0 hinv1 hfs_lt_cv hfs_zero hent_fs fl' hfl' ph' hph'
                 _ _ (by omega), hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hm_a⟩)
          (fun Jalb hJalb => by
            c0_hfast_nogrp
            · have hfr_neg := cmt_v8_eq_ff hinv1 hfr_lt_cv (by rw [← hfr_idx_eq]; exact hfr_vl')
                hfr_idx_eq hfr_n1 (by assumption)
              exact hJalb mc1 ⟨rfl, Or.inl hfr_neg⟩
            · exact hJalb mc1 ⟨rfl, Or.inr (by rw [hfs_bv_eq]; assumption)⟩
            · have hfr_zero := cmt_v8_eq_z hinv1 hfr_lt_cv (by rw [← hfr_idx_eq]; exact hfr_vl')
                hfr_idx_eq hfr_n1 (by assumption)
              refine wp_join_state (α := Bool × BitVec 64 × FullState) (fun x => (x.1, x.2.1, ()))
                (fun (_, _, sc2) m2 =>
                  FullFactorInvW c F0 F_next sc2 ∧
                  sc2.core.cur_vars = s0.core.cur_vars + 1 ∧
                  sc2.core.arena = s0.core.arena ∧ sc2.core.arena_len = s0.core.arena_len ∧
                  sc2.scratch.scratch_buf = s0.scratch.scratch_buf ∧
                  sc2.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
                  sc2.core.fuel = s0.core.fuel ∧
                  sc2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                  sc2.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
                  (FullMem c sc2 ⋆ R) m2)
                (fun _ (dd_b, br_b, sc2) m2 h2 => by c0_hfast; exact hJ3 (dd_b, br_b, sc2) m2 h2)
                (fun J4 hJ4 => by
                  c0_hfast_nogrp
                  · have hfs_neg := cmt_v8_eq_ff hinv1 hfs_lt_cv
                      (by rw [← hfs_val_idx]; exact hfs_vl') hfs_val_idx hfs_n1 (by assumption)
                    have hent_fr : (cnfOfClauses F_next).EntailsClause
                        (cnfClause [(((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat]) :=
                      cmt_unit_entails_of_false hinv1 hfs_lt_cv
                        (clause_entails_of_perm (List.Perm.swap _ _ []) hent_pair) hfs_neg
                    have hte_lt := hinv1.2.1.base.trail_end_lt_of_unassigned hfr_lt_cv hfr_zero
                    change sc1.core.trail_end < sc1.core.cur_vars at hte_lt
                    fid_call hAssignLvl
                    refine ⟨c, sc1, R, rfl, hinv1.1, hmc1, ?_⟩
                    rw [ite_eq_right (by
                      change ¬ (sc1.core.cur_vars ≤
                          (((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat / 2 ∨
                        c.max_vars ≤ sc1.core.trail_end ∨
                        sc1.core.vals[(((cv64.setWidth 32) <<< (1 : BitVec 32))).toNat]?.getD
                          0#8 ≠ 0#8)
                      simp only [hfr_zero, ne_eq, not_true_eq_false, or_false]
                      have := hinv1.1.core_ok.cur_vars_le; omega)]
                    dsimp only
                    intro fl' unass' ph' m' hfl' hph' hm_a
                    c0_hfast
                    exact hJ4 (dd_a, 1#64, _) m'
                      ⟨cmt_fullFactorInvW_assignLevel0 hinv1 hfr_lt_cv hfr_zero hent_fr fl' hfl'
                         ph' hph' _ _ (by omega),
                       hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hm_a⟩
                  · have hlay1 := (m6_factorWatchesInv_of_w hinv1).layout
                    have hbd_fr := hlay1.bounds _ hfr_lt_cv
                    have hfr_shl0 : (BitVec.setWidth 64
                        ((cv64.setWidth 32) <<< (1 : BitVec 32)) <<< (1 : Nat)).toNat <
                        sc1.core.wvec.length := by
                      rw [hinv1.1.core_ok.wvec_len, BitVec.toNat_shiftLeft, fid_bv64_32,
                        hfresh_nat, Nat.shiftLeft_eq]
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    let foff_bv : BitVec 64 := BitVec.setWidth 64
                      (sc1.core.wvec[(BitVec.setWidth 64
                        ((cv64.setWidth 32) <<< (1 : BitVec 32)) <<< (1 : Nat)).toNat]'hfr_shl0)
                    let fsz_bv : BitVec 64 := BitVec.setWidth 64
                      (sc1.core.wvec[((BitVec.setWidth 64
                        ((cv64.setWidth 32) <<< (1 : BitVec 32)) <<< (1 : Nat)) +
                        1#64).toNat]'hfr_wv)
                    have hfoff_nat : foff_bv.toNat =
                        fullWatchOff sc1 ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat := by
                      dsimp only [foff_bv]; rw [fid_bv64_32]
                      unfold fullWatchOff fullWatchOffCore
                      have heq0 : (BitVec.setWidth 64
                          ((cv64.setWidth 32) <<< (1 : BitVec 32)) <<< (1 : Nat)).toNat =
                          2 * ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat := by
                        rw [BitVec.toNat_shiftLeft, fid_bv64_32, Nat.shiftLeft_eq, Nat.pow_one,
                          Nat.mod_eq_of_lt (by rw [hfresh_nat]; omega), Nat.mul_comm]
                      apply congrArg BitVec.toNat; apply Option.some.inj
                      rw [← List.getElem?_eq_getElem hfr_shl0, heq0,
                        List.getElem?_eq_getElem (by rw [← heq0]; exact hfr_shl0),
                        Option.getD_some]
                    have hfsz_nat : fsz_bv.toNat =
                        fullWatchSize sc1 ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat := by
                      dsimp only [fsz_bv]; rw [fid_bv64_32]
                      unfold fullWatchSize fullWatchSizeCore
                      have heq1 : ((BitVec.setWidth 64
                          ((cv64.setWidth 32) <<< (1 : BitVec 32)) <<< (1 : Nat)) + 1#64).toNat =
                          2 * ((cv64.setWidth 32) <<< (1 : BitVec 32)).toNat + 1 := by
                        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, fid_bv64_32,
                          show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq,
                          Nat.pow_one, Nat.mod_eq_of_lt (by rw [hfresh_nat]; omega)]
                        rw [Nat.mod_eq_of_lt (by rw [hfresh_nat]; omega)]; omega
                      apply congrArg BitVec.toNat; apply Option.some.inj
                      rw [← List.getElem?_eq_getElem hfr_wv, heq1,
                        List.getElem?_eq_getElem (by rw [← heq1]; exact hfr_wv),
                        Option.getD_some]
                    have hwend_lt : foff_bv.toNat + fsz_bv.toNat ≤ sc1.core.wstk.length := by
                      rw [hfoff_nat, hfsz_nat, hinv1.1.core_ok.wstk_len_arr]
                      exact Nat.le_trans hbd_fr hinv1.1.core_ok.wlen_le
                    have hwend_nat : (foff_bv + fsz_bv).toNat = foff_bv.toNat + fsz_bv.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; have := hinv1.1.core_ok.wstk_len_arr
                      have := c.hwcap; unfold dimacsBound at *; omega
                    refine wp_join_state (α := BitVec 64 × Bool) (fun x => (x.1, x.2, ()))
                      (fun _ m' => m' = mc1)
                      (fun _ (_, dup) m' hm' => ?_)
                      (fun Jdup hJdup => ?_)
                    · rw [hm']
                      refine wp_join_state (α := Bool × BitVec 64 × FullState)
                        (fun x => (x.1, x.2.1, ()))
                        (fun (_, _, sc2) m2 =>
                          FullFactorInvW c F0 F_next sc2 ∧
                          sc2.core.cur_vars = s0.core.cur_vars + 1 ∧
                          sc2.core.arena = s0.core.arena ∧ sc2.core.arena_len = s0.core.arena_len ∧
                          sc2.scratch.scratch_buf = s0.scratch.scratch_buf ∧
                          sc2.scratch.res_sz = BitVec.ofNat 64 best_k.toNat ∧
                          sc2.core.fuel = s0.core.fuel ∧
                          sc2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                          sc2.scratch.tarjan_reach = s0.scratch.tarjan_reach ∧
                          (FullMem c sc2 ⋆ R) m2)
                        (fun _ (dd_b, br_b, sc2) m2 h2 => by
                          c0_hfast; exact hJ4 (dd_b, br_b, sc2) m2 h2)
                        (fun J4b hJ4b => ?_)
                      cases dup with
                      | true =>
                        dsimp only
                        refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl
                          (hJ4b (dd_a, 0#64, sc1) mc1
                            ⟨hinv1, hcv1, har1, hal1, hsb1, hrs1, hfl1, htm1, htr1, hmc1⟩))
                          (fun h => absurd h (by decide))
                      | false =>
                        dsimp only
                        refine head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ => ?_
                        exact cmt_bin_push_post_wp
                          (fresh_v := (cv64.setWidth 32) <<< (1 : BitVec 32)) (lb := fs)
                          (fl_fresh_bit := 32#32) hWatchPush hinv1 hmc1 hfr_lt_cv hfs_lt_cv
                          hent_pair
                          (by rw [bv32_lshr_1, hinv1.1.core_ok.flags_len, hfresh_nat]
                              have := hinv1.1.core_ok.cur_vars_le; omega)
                          (by rw [bv32_lshr_1, hinv1.1.core_ok.flags_len]
                              have := hinv1.1.core_ok.cur_vars_le; omega)
                          (fun dd_b br_b sw3 m3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
                            hJ4b (dd_b, br_b, sw3) m3
                              ⟨h1, h2.trans hcv1, h3.trans har1, h4.trans hal1, h5.trans hsb1,
                               h6.trans hrs1, h7.trans hfl1, h8.trans htm1, h9.trans htr1, h10⟩)
                    · exact cmt_bin_dup_loop_wp hmc1
                        (by change foff_bv.toNat ≤ (foff_bv + fsz_bv).toNat
                            rw [hwend_nat]; exact Nat.le_add_right _ _)
                        (by change (foff_bv + fsz_bv).toNat ≤ sc1.core.wstk.length
                            rw [hwend_nat]; exact hwend_lt)
                        (fun fp dup => hJdup (fp, dup) mc1 rfl))))

end

end LeanQbe.T.Examples.Kissat.Proof.Factor
