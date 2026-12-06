/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsBinPushHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_binary_on_the_fly_strengthen`
(`Proofs.Deduce.kissat_binary_on_the_fly_strengthen`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- Canonical `Func.wp` proof for `kissat_binary_on_the_fly_strengthen` (`deduce`). -/
public theorem kissat_binary_on_the_fly_strengthen_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, binaryOtfsSpec a m Q X →
      Func.wp Γ kissat_binary_on_the_fly_strengthen_body a m Q X := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, hcref, hng, huip_lt,
      hiu_cut, ht_u, hr_u, hlev_u, hent, hm, hQ⟩
  have hiu_te : idx_u < h.trail_end.toNat := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  have hac := hok.arena_cap_lt; have hmv := hok.max_vars_lt; have hwc := hok.wcap_lt
  unfold dimacsBound at hac hmv hwc
  have har_len := hok.arena_len_arr; have har_le := hok.arena_len_le
  have hcv_le := hok.cur_vars_le; have hlvl_len := hok.level_len
  have hwvec_len := hok.watch_vec_len; have hwstk_len := hok.watch_stk_len
  have hwl_le := hok.wlen_le
  have h2cv_lt : 2 * h.cur_vars.toNat < 2 ^ 31 - 1 := by omega
  obtain ⟨hsz_lt_ar, hcr2_bd, hsz_get_fn, hlits_info_fn⟩ := otfsBin_sz_lits_info hok hw hcref hng
  let old_sz := arenaClauseSize vs.arena cref.toNat
  have hsz_get : vs.arena[cref.toNat + 2]'(by omega) = BitVec.ofNat 32 old_sz :=
    hsz_get_fn (by omega)
  have hlits_info : ∀ j (hj : j < old_sz),
      let ot := vs.arena[cref.toNat + 3 + j]'(by omega)
      ot.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ ot.toNat < 2 * h.cur_vars.toNat ∧
      ot ≠ 0xFFFFFFFF#32 := fun j hj => hlits_info_fn j hj (by omega)
  let updVs (wv ws wso : List (BitVec 32)) : ArrVals :=
    { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
  have hnodup_j := otfsBin_lits_nodup hw hcref hng hsz_lt_ar
  have hpres_self : OtfsBinHdrPres h h := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hret_same : Q (false, ()) m :=
    hQ false h vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort vs.glue_used m hpres_self hok
      (deduceCutCoreInvW_shrink_cut hw (Nat.le_of_lt hiu_cut)) rfl rfl (fun hlp => hlp)
      (fun _ _ _ => rfl) (fun hc => by cases hc) hm
  let hQ_h := fun ok h' ar' wv' ws' wso' m' hp' hok' hw' hlp' href' hng' hc' hm' =>
    hQ ok h' vs.flags ar' wv' ws' wso' vs.glue_used m' hp' hok' hw' href' rfl hlp' hng' hc' hm'
  let hQ_tail :=
      fun ok h' fl' ar' wv' ws' wso' gu' m' hp' hok' hw' hlp' href' hgu' hng' hc' hm' =>
    hQ ok h' fl' ar' wv' ws' wso' gu' m' hp' hok' hw' href' hgu' hlp' hng' hc' hm'
  have hcr2_z : (cref.setWidth 64 + 2#64).toNat = cref.toNat + 2 := by
    rw [BitVec.toNat_add, bv32_setWidth64_toNat cref, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hcr2_c : vs.arena[cref.toNat + 2]'(by omega) =
      vs.arena[((cref.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
        rw [BitVec.toNat_mul, hcr2_z, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega) :=
    otfsBin_list_idx_congr (by omega)
      (by rw [BitVec.toNat_mul, hcr2_z, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_mul, hcr2_z, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
  rw [otfsBin_arrSet_eq] at hm
  unfold Func.wp kissat_binary_on_the_fly_strengthen_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32, i32, i32]) (fun p ml =>
        let f0 := p.1; let f1 := p.2.1
        ml = m ∧ ((f0 = 0xFFFFFFFF#32 ∨ f1 = 0xFFFFFFFF#32) ∨
          (f0.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧
           f1.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧
           f0 ≠ uip ∧ f1 ≠ uip ∧ f0 ≠ f1 ∧
           0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat ∧
           0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat))) ?_ ?_
      · rintro _ ⟨f0, f1, _iv, ⟨⟩⟩ ml ⟨hml, hpost⟩
        subst ml; dsimp only at hpost
        rw [Blocks.get_here]
        rcases hpost with hf_eq | ⟨hf0_m, hf1_m, hf0_u, hf1_u, hf_ne, hl0_pos, hl1_pos⟩
        · sym =>
            fsteps_nogrp
            · ftactic => exact hret_same
            · ftactic => exact hret_same
        · have hf0_lt : f0.toNat < 2 * h.cur_vars.toNat :=
            hw.arena.lits_lt cref.toNat hcref hng _ hf0_m
          have hf1_lt : f1.toNat < 2 * h.cur_vars.toNat :=
            hw.arena.lits_lt cref.toNat hcref hng _ hf1_m
          have hf0_31 : f0.toNat < 2 ^ 31 - 1 := Nat.lt_trans hf0_lt h2cv_lt
          have hf1_31 : f1.toNat < 2 ^ 31 - 1 := Nat.lt_trans hf1_lt h2cv_lt
          have hf0_2l1 : ((f0.setWidth 64 <<< (1#32 : BitVec 32).signExtend 64) + 1#64).toNat =
              2 * f0.toNat + 1 := by
            rw [otfsBin_bv32_shl1_add1_toNat _ (by rw [bv32_setWidth64_toNat f0]; omega),
              bv32_setWidth64_toNat f0]
          have hf1_2l1 : ((f1.setWidth 64 <<< (1#32 : BitVec 32).signExtend 64) + 1#64).toNat =
              2 * f1.toNat + 1 := by
            rw [otfsBin_bv32_shl1_add1_toNat _ (by rw [bv32_setWidth64_toNat f1]; omega),
              bv32_setWidth64_toNat f1]
          have hlay0 : WatchStackLayout h vs.watch_vec vs.watch_stk :=
            SparseWatchesInv.layout hw.watches
          sym =>
            fsteps_nogrp
            ftactic =>
                refine wp_join_group (ts := [i32]) (fun (src, ()) ml =>
                  ml = m ∧ (src = f0 ∨ src = f1)) ?_ ?_
                · rintro _ ⟨src, ⟨⟩⟩ ml ⟨hml_s, hsrc_or⟩; subst ml
                  rw [Blocks.get_here]
                  have hsrc_lt : src.toNat < 2 * h.cur_vars.toNat :=
                    hsrc_or.elim (fun h => h ▸ hf0_lt) (fun h => h ▸ hf1_lt)
                  have hsrc_2l : (src.setWidth 64 <<< (1#32 : BitVec 32).signExtend 64).toNat =
                      2 * src.toNat := by
                    rw [otfsBin_bv32_shl1_toNat _ (by rw [bv32_setWidth64_toNat src]; omega),
                      bv32_setWidth64_toNat src]
                  have hsrc_2l1 :
                      ((src.setWidth 64 <<< (1#32 : BitVec 32).signExtend 64) + 1#64).toNat =
                      2 * src.toNat + 1 := by
                    rw [otfsBin_bv32_shl1_add1_toNat _ (by rw [bv32_setWidth64_toNat src]; omega),
                      bv32_setWidth64_toNat src]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i32]) (fun (tgt, ()) ml =>
                        ml = m ∧ (tgt = f0 ∨ tgt = f1)) ?_ ?_
                      · rintro _ ⟨tgt, ⟨⟩⟩ ml ⟨hml_t, _htgt⟩; subst ml
                        rw [Blocks.get_here]
                        let off_s := watchOff vs.watch_vec src.toNat
                        let sz_s := watchSize vs.watch_vec src.toNat
                        let pend_s := off_s + sz_s
                        have hbnd_s := hlay0.bounds src.toNat hsrc_lt
                        have hoff_eq : (vs.watch_vec[2 * src.toNat]'(by
                            rw [hwvec_len]; omega)).toNat = off_s := by
                          unfold off_s watchOff
                          rw [List.getElem?_eq_getElem (by rw [hwvec_len]; omega), Option.getD_some]
                        have hsz_eq : (vs.watch_vec[2 * src.toNat + 1]'(by
                            rw [hwvec_len]; omega)).toNat = sz_s := by
                          unfold sz_s watchSize
                          rw [List.getElem?_eq_getElem (by rw [hwvec_len]; omega), Option.getD_some]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [.bool, i64])
                              (fun (_res, _p, ()) ml => ml = m) ?_ ?_
                            · rintro _ ⟨has_bin, _pfin, ⟨⟩⟩ ml hml_hb; subst ml
                              rw [Blocks.get_here]
                              have hent_f := hent f0 f1 hf0_m hf1_m hf0_u hf1_u hf_ne hl0_pos
                                hl1_pos
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := []) (fun () ml =>
                                      ∃ (wl2 wu2 nb2 : BitVec 64)
                                        (wv2 ws2 wso2 : List (BitVec 32)),
                                        let h2 :=
                                          ((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2
                                        let vs2 := updVs wv2 ws2 wso2
                                        wl2.toNat ≤ h.wcap.toNat ∧
                                        wv2.length = 4 * h.max_vars.toNat ∧
                                        ws2.length = h.wcap.toNat ∧
                                        wso2.length = 2 * h.max_vars.toNat ∧
                                        DeduceCutCoreInvW F0 F_cur cut h2 vs2 ∧
                                        (SparseWatchLargePairs0 h vs →
                                          SparseWatchLargePairs0 h2 vs2) ∧
                                        (Eq (h2.At hp) ⋆ ArrSet h2 otfsBinArrs vs2 ⋆ R) ml) ?_ ?_
                                  · rintro _ ⟨⟩ ml ⟨wl2, wu2, nb2, wv2, ws2, wso2, hwl2, hwv2, hws2,
                                      hwso2, hw2, hlp2, hm2⟩
                                    rw [Blocks.get_here]
                                    exact otfsBin_tail_wp hNext hUnw hMark hDec hok hw hcref hng
                                      huip_lt hiu_cut hiu_te ht_u hr_u hlev_u hf0_m hf1_m hf0_u
                                      hf1_u hf0_lt hf1_lt hent_f hwl2 hwv2 hws2 hwso2 hw2 hlp2
                                      hm2 hQ_tail
                                  · intro Jw hJw
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨h.wlen, h.wusable, h.num_binary, vs.watch_vec,
                                            vs.watch_stk, vs.wsort, hwl_le, hwvec_len, hwstk_len,
                                            hok.wsort_len, hw, fun hlp => hlp,
                                            by rw [otfsBin_arrSet_eq]; exact hm⟩
                                      · ftactic =>
                                          refine wp_join_group (ts := []) (fun () ml_d =>
                                            ∃ (wl_d wu_d : BitVec 64)
                                              (wv_d ws_d wso_d : List (BitVec 32)),
                                              let h_d := (h.set_wlen wl_d).set_wusable wu_d
                                              let vs_d := updVs wv_d ws_d wso_d
                                              wl_d.toNat ≤ h.wcap.toNat ∧
                                              wv_d.length = 4 * h.max_vars.toNat ∧
                                              ws_d.length = h.wcap.toNat ∧
                                              wso_d.length = 2 * h.max_vars.toNat ∧
                                              DeduceCutCoreInvW F0 F_cur cut h_d vs_d ∧
                                              (SparseWatchLargePairs0 h vs →
                                                SparseWatchLargePairs0 h_d vs_d) ∧
                                              (Eq (h_d.At hp) ⋆ ArrSet h_d otfsBinArrs vs_d ⋆
                                                R) ml_d) ?_ ?_
                                          · rintro _ ⟨⟩ ml_d ⟨wl_d, wu_d, wv_d, ws_d, wso_d,
                                              hwl_d, hwv_d, hws_d, hwso_d, hw_d, hlp_d, hm_d⟩
                                            rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                dsimp only
                                                have hwp := otfsBin_push_bin_pair_wp (X := X) hPush
                                                  hok hiu_cut hf0_lt hf1_lt hf0_31 hf1_31 hent_f
                                                  hwl_d hwv_d hws_d hwso_d hw_d hlp_d hm_d hJw hQ_h
                                                dsimp only [otfsBin_push_bin_pair_expr, pwLitMask,
                                                  pwBinFlag] at hwp
                                                exact hwp
                                          · intro Jd hJd
                                            exact otfsBin_wstack_ensure2_ret_false_wp hDefrag hok hw
                                              (by rw [otfsBin_arrSet_eq]; exact hm)
                                              (fun wl_i wu_i wv_i ws_i wso_i ml_o hwl_i hwv_i hws_i
                                                  hwso_i hw_i hlp_i hm_o =>
                                                otfsBin_oom_exit hiu_cut hwl_i hwv_i hws_i hwso_i
                                                  hok hw_i hlp_i hm_o hQ_h)
                                              hJd
                            · intro Jb hJb
                              dsimp only
                              have hm_wstk : (array (t := i32) h.watch_stk vs.watch_stk ⋆
                                  (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                                    array (t := i32) h.level vs.level ⋆
                                    array (t := i32) h.flags vs.flags ⋆
                                    array (t := i32) h.watch_vec vs.watch_vec ⋆
                                    array (t := i32) h.wsort vs.wsort ⋆
                                    array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by
                                framecalc
                              have hwp := otfsBin_scan_watch_wp (Γ := Γ) (Q := Q) (X := X) hok
                                hw.watches hm_wstk hsrc_lt
                                (tgt := tgt)
                                (p0 := BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat]'(by
                                  rw [hwvec_len]; omega)))
                                (pend0 := BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat]'(by
                                  rw [hwvec_len]; omega)) +
                                  BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat + 1]'(by
                                  rw [hwvec_len]; omega)))
                                (by rw [bv32_setWidth64_toNat]; exact hoff_eq)
                                (by rw [BitVec.toNat_add, bv32_setWidth64_toNat,
                                      bv32_setWidth64_toNat, hoff_eq, hsz_eq,
                                      Nat.mod_eq_of_lt (by omega)])
                                hJb
                              dsimp only [otfsBin_scan_watch_expr] at hwp
                              exact hwp
                      · intro Jt hJt
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, Or.inr rfl⟩
                          · ftactic => exact ⟨rfl, Or.inl rfl⟩
                · intro Js hJs
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, Or.inl rfl⟩
                    · ftactic => exact ⟨rfl, Or.inr rfl⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have hscan_m :
                (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
                  (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
                    array (t := i32) h.watch_vec vs.watch_vec ⋆
                    array (t := i32) h.watch_stk vs.watch_stk ⋆
                    array (t := i32) h.wsort vs.wsort ⋆
                    array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by framecalc
            dsimp only
            rw [hsz_get]
            have hwp := otfsBin_scan_wp (Γ := Γ) (Q := Q) (X := X)
              (bv32_ofNat_toNat (by omega)) hok hscan_m hsz_lt_ar
              (fun l : BitVec 32 => l.toNat ∈ arenaClauseLits vs.arena cref.toNat)
              hlits_info hnodup_j
              (fun f0 iv => hJ (f0, 0xFFFFFFFF#32, iv, ()) m ⟨rfl, Or.inl (Or.inr rfl)⟩)
              (fun i j hji hilt hp0 hp1 h0u h1u h01 hl0 hl1 =>
                hJ (_, _, BitVec.ofNat 32 i, ()) m
                  ⟨rfl, Or.inr ⟨hp0, hp1, h0u, h1u, h01, hl0, hl1⟩⟩)
            dsimp only [otfsBin_scan_expr] at hwp
            exact hwp

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
