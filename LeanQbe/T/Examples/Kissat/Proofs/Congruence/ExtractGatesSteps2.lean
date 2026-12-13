/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers2
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesSteps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Pass-2 Step Proofs for `kissat_congruence_extract_gates`
(`Proofs.Congruence.ExtractGatesSteps2`)

Small-footprint FrameCalc proofs (`0` `FullMem`, `0` `Proof.*`) for:
1. `eg_pass2_collect_wp`: wide-clause unassigned literal collection into `work_stk2`.
2. `eg_pass2_wp`: deferred Pass-2 loop over `red_refs[0 ..< wn)` calling `extract_and_clause`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pass-2 Literal Collection (`eg_pass2_collect_wp`) -/

private theorem eg_arrset_rest_set_ws2_2 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .work_stk2 ws2) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_scan_set_ws2_2 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    eg_scan_mem h (vs.set .work_stk2 ws2) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem
  rw [eg_arrset_rest_set_ws2_2]
  rfl

@[expose] public noncomputable def egPass2CollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar base nbc vals cv wp : V i64) (sz : V i32)
    (k : Tup V [i32, i32, i32, .bool, i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, .bool, i32]]) (fun (_B3, ()) => .cons k .nil)
    fun (B3, ()) =>
  .group (sig := [[i32, i32, i32, i32]]) (fun (L3, ()) =>
    .cons (fun (usz, (mx, (mn, (kk, ())))) =>
      egCmp32 .ult (.var kk) (.var sz) fun ck => .jnz (.var ck) (
        egL2 (.add i64) (.var wp) (.imm (3 : BitVec 64)) fun w3 =>
        egL1 (.zext 32 64) (.var kk) fun k64 =>
        egL2 (.add i64) (.var w3) (.var k64) fun w3k =>
        egLd32Idx ar w3k fun l => egLd8 vals l fun lv =>
        egSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump B3 (.var usz, (.var mx, (.var mn, (.imm (true : Bool), (.var kk, ())))))) (
        .group (sig := [[i32, i32, i32, .bool]])
          (fun (_Jl, ()) => .cons (fun (u', (mx', (mn', (_sat', ())))) =>
            egL2 (.add i32) (.var kk) (.imm (1 : BitVec 32)) fun k1 =>
            .jump L3 (.var u', (.var mx', (.var mn', (.var k1, ()))))) .nil) fun (Jl, ()) =>
        egSgn0 .eq lv fun hz => .jnz (.var hz) (
          egCmp32 .uge (.var usz) (.imm (1000001 : BitVec 32)) fun u1m =>
          .jnz (.var u1m) (.jump B3 (.var usz, (.var mx, (.var mn,
            (.imm (true : Bool), (.var kk, ())))))) (
          egL1 (.zext 32 64) (.var usz) fun u64 =>
          egCmp64 .uge (.var u64) (.var cv) fun ucv =>
          .jnz (.var ucv) (.jump B3 (.var usz, (.var mx, (.var mn,
            (.imm (true : Bool), (.var kk, ())))))) (
          egWs2SetExpr base usz l (
          egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
          egL1 (.zext 32 64) (.var l) fun l64 =>
          egLd32Idx nbc l64 fun cn =>
          .group (sig := [[i32]]) (fun (_Jmx, ()) => .cons (fun (mx', ()) =>
            .group (sig := [[i32]]) (fun (_Jmn, ()) => .cons (fun (mn', ()) =>
              .jump Jl (.var u1, (.var mx', (.var mn',
                (.imm (false : Bool), ()))))) .nil) fun (Jmn, ()) =>
            egCmp32 .ult (.var cn) (.var mn) fun clt => .jnz (.var clt)
              (.jump Jmn (.var cn, ())) (.jump Jmn (.var mn, ()))) .nil) fun (Jmx, ()) =>
          egCmp32 .ugt (.var cn) (.var mx) fun cgt => .jnz (.var cgt)
            (.jump Jmx (.var cn, ())) (.jump Jmx (.var mx, ()))))))
        (.jump Jl (.var usz, (.var mx, (.var mn, (.imm (false : Bool), ())))))))
      (.jump B3 (.var usz, (.var mx, (.var mn, (.imm (false : Bool), (.var kk, ()))))))) .nil)
    fun (L3, ()) =>
  .jump L3 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (0 : BitVec 32), ()))))

public theorem eg_pass2_collect_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz p : BitVec 64} {sz_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i32, i32, i32, .bool, i32] → Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs.arena.length)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hk : ∀ usz mx mn sat kk ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (sat = false → egCollectDone F_cur h.cur_vars.toNat usz ws2') →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2') ⋆ R) m' →
      wp Γ Q X (k (usz, (mx, (mn, (sat, (kk, ())))))) m') :
    wp Γ Q X (egPass2CollectExpr h.arena h.work_stk2 h.work_stk1 h.values
      h.cur_vars p sz_bv k) mp := by
  have hac := inv.bounds.arena_cap_lt; have hmx := inv.bounds.max_vars_lt
  unfold dimacsBound at hac hmx
  have hale := inv.bounds.arena_len_le; have hcv_le := inv.bounds.cur_vars_le
  have harl : vs.arena.length = h.arena_cap.toNat := inv.arr_lens .arena (by decide)
  have hvalsl : vs.values.length = 2 * h.max_vars.toNat := inv.arr_lens .values (by decide)
  have hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk1 (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  unfold egPass2CollectExpr
  dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx, egLd8, egSgn0]
  refine wp_loop_break_group (brkTs := [i32, i32, i32, .bool, i32])
    (lpTs := [i32, i32, i32, i32])
    (fun (usz, _, _, sat, _, ()) mb => ∃ ws2 : List (BitVec 32),
      ws2.length = 2 * h.max_vars.toNat ∧
      (sat = false → egCollectDone F_cur h.cur_vars.toNat usz ws2) ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mb)
    (fun rem (usz, _, _, kk, ()) mk => ∃ ws2 : List (BitVec 32),
      rem = sz_bv.toNat - kk.toNat ∧
      egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
        p.toNat sz_bv.toNat usz kk ws2 ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mk) ?_ ?_ ?_
  · rintro _ ⟨usz, mx, mn, sat, kk, ⟨⟩⟩ mb ⟨ws2, hws2_l, hnsat, hmb⟩
    rw [Blocks.get_here]
    exact hk usz mx mn sat kk ws2 mb hws2_l hnsat hmb
  · rintro B3 L3 rem3 ⟨usz, mx, mn, kk, ⟨⟩⟩ mk hB3 hL3
      ⟨ws2, rfl, ⟨hws2_l, hkk_le, hu_max, hu_k, hu_cv, hlt_u,
        ⟨idxs, hid_len, hid_nd, hid_lt, hws2_map, hcov_k⟩⟩, hmk⟩
    rw [Blocks.get_here]; dsimp only
    let vsb := vs.set .work_stk2 ws2
    have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 inv hws2_l
    have hmk_s : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vsb ⋆ R) mk :=
      hmk
    rw [eg_mem_eq_scan, eg_scan_set_ws2_2] at hmk_s
    clear hmk
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkk_lt : kk.toNat < sz_bv.toNat := by bv_alg
          have hkk1_n : (kk + 1#32).toNat = kk.toNat + 1 := by bv_alg
          have hp3k_n : (p + 3#64 + kk.setWidth 64).toNat = p.toNat + 3 + kk.toNat :=
            eg_bv64_add_zext32 (k := 3) (by omega)
          have hp3k_arr : (p + 3#64 + kk.setWidth 64).toNat < vs.arena.length := by omega
          have h4_p3k : ((p + 3#64 + kk.setWidth 64) * 4#64).toNat / 4 =
              p.toNat + 3 + kk.toNat := by
            rw [BitVec.toNat_mul, hp3k_n, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          let lk := vs.arena[((p + 3#64 + kk.setWidth 64) * 4#64).toNat / 4]'(by
            rw [h4_p3k]; omega)
          obtain ⟨hlk_eq_0, hlk_lt, hlk_v, hdom_lk⟩ :=
            eg_arena_lit_ok inv hp_ref hng hsz_eq hbd_sz hkk_lt hp3k_n hp3k_arr
          have hlk_eq : lk = vs.arena[p.toNat + 3 + kk.toNat]'(by omega) := by
            have hc1 : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
              eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
            rw [hc1]; exact hlk_eq_0
          have hlk_v' : (lk.setWidth 64).toNat < vs.values.length := by
            have hc1 : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
              eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
            rw [hc1]; exact hlk_v
          have hlk_n : lk.toNat < 2 * h.cur_vars.toNat := by
            have hc1 : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
              eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
            rw [hc1]; exact hlk_lt
          have h4_sym : (p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              p.toNat + 3 + kk.toNat := by
            rw [Nat.mod_eq_of_lt (by omega), show (4 % 2 ^ 64 : Nat) = 4 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          have hlk_sym : vs.arena[(p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
              by rw [h4_sym, ← hp3k_n]; exact hp3k_arr) = lk := by
            have := eg_list_getElem_congr h4_sym (by rw [h4_sym, ← hp3k_n]; exact hp3k_arr)
              (by rw [← hp3k_n]; exact hp3k_arr)
            rw [← hlk_eq] at this; exact this
          have hval_idx : (lk.setWidth 64).toNat =
              (vs.arena[(p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                by rw [h4_sym, ← hp3k_n]; exact hp3k_arr)).toNat := by
            rw [hlk_sym, Common.bv32_setWidth64_toNat]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ⟨ws2, hws2_l, (fun hf => by cases hf), by
                  rw [eg_mem_eq_scan, eg_scan_set_ws2_2]; exact hmk_s⟩
            · ftactic =>
                refine wp_join_group (ts := [i32, i32, i32, .bool])
                  (fun (u', _, _, _, ()) mc' => ∃ ws2' : List (BitVec 32),
                    egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
                      p.toNat sz_bv.toNat u' (kk + 1#32) ws2' ∧
                    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                      (vs.set .work_stk2 ws2') ⋆ R) mc')
                  (fun _ ⟨u', mx', mn', _, ⟨⟩⟩ mc' ⟨ws2', hbase', hmc'⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [show (kk + 1 : BitVec 32) = kk + 1#32 from rfl]
                        exact hL3 (sz_bv.toNat - (kk + 1#32).toNat)
                          (u', mx', mn', kk + 1#32, ()) mc' (by rw [hkk1_n]; omega)
                          ⟨ws2', rfl, hbase', hmc'⟩) ?_
                intro Jl hJl
                have hmk_arr : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                    vsb ⋆ R) mk := by
                  rw [eg_mem_eq_scan, eg_scan_set_ws2_2]; exact hmk_s
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨ws2, hws2_l, (fun hf => by cases hf), hmk_arr⟩
                  · ftactic =>
                      exact ⟨ws2, hws2_l, (fun hf => by cases hf), hmk_arr⟩
                  · ftactic =>
                      have hu_ltm : usz.toNat < 1000001 := by bv_alg
                      have hu_lt_cv : usz.toNat < h.cur_vars.toNat := by
                        have hnot : ¬ h.cur_vars.toNat ≤ usz.toNat % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt (by omega)] at hnot; omega
                      have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 := by bv_alg
                      have hu_ws2 : usz.toNat < ws2.length := by omega
                      have hu_ws2_64 : (usz.setWidth 64).toNat < vsb.work_stk2.length := by
                        change (usz.setWidth 64).toNat < ws2.length
                        rw [Common.bv32_setWidth64_toNat]; exact hu_ws2
                      have hlk_ws1 : (lk.setWidth 64).toNat < vsb.work_stk1.length := by
                        change (lk.setWidth 64).toNat < vs.work_stk1.length
                        rw [Common.bv32_setWidth64_toNat, hws1l]; omega
                      clear hmk_s
                      refine eg_ws2_set_wp hinvb hu_ws2_64 hmk_arr fun ws2' m_st hws2'_l
                          hset_eq hm2' => ?_
                      have hws2'_eq : ws2' = ws2.set usz.toNat lk := hset_eq
                      have hm2'' : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                          (vs.set .work_stk2 ws2') ⋆ R) m_st := by
                        rwa [show vsb.set .work_stk2 ws2' = vs.set .work_stk2 ws2' by
                          cases vs; rfl] at hm2'
                      have hstep := eg_collect_append_ok hu_ws2 (by omega) hlk_eq hlk_n
                        hlt_u hid_len hid_nd hid_lt hws2_map hcov_k
                      have hm2_s := hm2''
                      rw [eg_mem_eq_scan, eg_scan_set_ws2_2] at hm2_s
                      clear hm2'
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hm2_s
                          refine wp_join_group (ts := [i32]) (fun (_, ()) mmx => mmx = m_st)
                            (fun _ ⟨mx', ⟨⟩⟩ mmx hmmx => by
                              rw [hmmx, Blocks.get_here]
                              refine wp_join_group (ts := [i32]) (fun (_, ()) mmn => mmn = m_st)
                                (fun _ ⟨mn', ⟨⟩⟩ mmn hmmn => by
                                  rw [hmmn, Blocks.get_here]
                                  exact hJl (usz + 1#32, mx', mn', false, ()) m_st
                                    ⟨ws2', ⟨hws2'_l, by omega, by omega, by omega, by omega,
                                      by rw [hu1_n, hws2'_eq]; exact hstep.1,
                                      by rw [hu1_n, hkk1_n, hws2'_eq]; exact hstep.2⟩,
                                     hm2''⟩)
                                fun Jmn hJmn => by
                                  dsimp only
                                  sym => fsteps_nogrp <;> (ftactic => exact rfl))
                            fun Jmx hJmx => by
                              dsimp only
                              sym => fsteps_nogrp <;> (ftactic => exact rfl)
                  · ftactic =>
                      have hnsgt' := eg_vals_nsgt hlk_v' hval_idx.symm (by assumption)
                      have hne0 := eg_vals_ne0 hlk_v' hval_idx.symm (by assumption)
                      have hc_lk : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
                        eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
                      have hdom_lk' : vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 0#8 ∨
                          vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 1#8 ∨
                          vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 0xFF#8 := by
                        rw [hc_lk]; exact hdom_lk
                      exact ⟨ws2,
                        ⟨hws2_l, by omega, hu_max, by omega, hu_cv, hlt_u,
                          ⟨idxs, hid_len, hid_nd, (fun q hq => by have := hid_lt q hq; omega),
                           hws2_map, by
                             rw [hkk1_n]
                             exact eg_collect_false_ok (by omega) hlk_eq hdom_lk' hnsgt' hne0
                               hcov_k⟩⟩,
                        hmk_arr⟩
      · ftactic =>
          have hkk_e : kk.toNat = sz_bv.toNat := by bv_alg
          obtain ⟨hdiff_u, hent_u⟩ := eg_clause_collect_done inv hp_ref hng hsz_eq hbd_sz
            (by omega) hid_len hid_nd (hkk_e ▸ hid_lt) hws2_map (hkk_e ▸ hcov_k)
          exact ⟨ws2, hws2_l, fun _ => ⟨hu_max, hu_cv, hlt_u, hdiff_u, hent_u⟩, by
            rw [eg_mem_eq_scan, eg_scan_set_ws2_2]; exact hmk_s⟩
  · intro _ L3 _ hL3
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL3 sz_bv.toNat (0#32, 0#32, 0xFFFFFFFF#32, 0#32, ()) mp
          ⟨vs.work_stk2, rfl, eg_collect_init hws2l, by
            rwa [show vs.set .work_stk2 vs.work_stk2 = vs by cases vs; rfl]⟩

/-! ## 2. Pass-2 Deferred Wide-Clause AND Loop (`eg_pass2_wp`) -/

private def egPass2HtInv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs1 vp1 : ArrVals) (g_start g_cap ht_sz wn : BitVec 64)
    (R : Mem 64 → Prop) (gl wi rsz : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ vp : ArrVals,
    EgInv F0 F_cur h vp ∧
    vp.arena = vs1.arena ∧ vp.values = vs1.values ∧
    vp.watch_vec = vs1.watch_vec ∧ vp.watch_stk = vs1.watch_stk ∧
    vp.red_refs = vp1.red_refs ∧
    wi.toNat ≤ wn.toNat ∧ g_start.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧
    CongClHtInv h vp g_cap.toNat ht_sz.toNat ∧
    CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vp.scratch_buf gl.toNat 0 ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vp ⋆ R) mp

@[expose] public noncomputable def egPass2Expr {V : Ty → Type} {L : List Ty → Type}
    (hp g_cap tick_lim ar nbc base rr vals cv g_len1 ticks1 wn : V i64)
    (k : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun (J2, ()) => .cons (fun (gl2, (tk2, (wi, ()))) =>
    .group (sig := [[]]) (fun (_J2ex, ()) =>
      .cons (fun () => k (gl2, (tk2, ()))) .nil) fun (J2ex, ()) =>
    egCmp64 .ult (.var wi) (.var wn) fun cw => .jnz (.var cw) (
      egL2 (.add i64) (.var gl2) (.imm (4 : BitVec 64)) fun g4 =>
      egCmp64 .ule (.var g4) (.var g_cap) fun cg => .jnz (.var cg) (
        egCmp64 .ult (.var tk2) (.var tick_lim) fun ct => .jnz (.var ct) (
          egLd32Idx rr wi fun wp32 =>
          egL1 (.zext 32 64) (.var wp32) fun wp =>
          egLd32Idx ar wp fun hdr =>
          egL2 (.add i64) (.var wp) (.imm (2 : BitVec 64)) fun wp2 =>
          egLd32Idx ar wp2 fun sz =>
          egL2 (.add i64) (.var tk2) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64, i64]]) (fun (_Jw2, ()) => .cons (fun (gl', (tk', ())) =>
            egL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun wi1 =>
            .jump J2 (.var gl', (.var tk', (.var wi1, ())))) .nil) fun (Jw2, ()) =>
          egL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          egL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          egCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            egCmp32 .uge (.var sz) (.imm (66 : BitVec 32)) fun cs => .jnz (.var cs) (
              egPass2CollectExpr ar base nbc vals cv wp sz
                fun (usz, (mx, (mn, (sat, (_k, ()))))) =>
              .group (sig := [[i64, i64]]) (fun (_Jm, ()) => .cons (fun (gl', (tk', ())) =>
                .jump Jw2 (.var gl', (.var tk', ()))) .nil) fun (Jm, ()) =>
              .jnz (.var sat) (.jump Jm (.var gl2, (.var tk1, ()))) (
                egCmp32 .uge (.var usz) (.imm (66 : BitVec 32)) fun u66 => .jnz (.var u66) (
                  egCmp32 .ule (.var usz) (.imm (1000001 : BitVec 32)) fun umx => .jnz (.var umx) (
                    egL1 (.zext 32 64) (.var usz) fun u64 =>
                    egCmp64 .ule (.var u64) (.var cv) fun ucv => .jnz (.var ucv) (
                      egL2 (.sub i32) (.var usz) (.imm (1 : BitVec 32)) fun arity =>
                      .group (sig := [[i64, i64]]) (fun (_Jn, ()) => .cons (fun (gl', (tk', ())) =>
                        .jump Jm (.var gl', (.var tk', ()))) .nil) fun (Jn, ()) =>
                      egCmp32 .ugt (.var mn) (.imm (0 : BitVec 32)) fun cmn => .jnz (.var cmn) (
                        egCmp32 .uge (.var mx) (.var arity) fun cmx => .jnz (.var cmx) (
                          egCallExtAndHdrExpr hp tk1 gl2 g_cap tick_lim usz
                            fun (ret, (rsz', ())) =>
                          .jump Jn (.var ret, (.var rsz', ())))
                        (.jump Jn (.var gl2, (.var tk1, ()))))
                      (.jump Jn (.var gl2, (.var tk1, ()))))
                    (.jump Jm (.var gl2, (.var tk1, ()))))
                  (.jump Jm (.var gl2, (.var tk1, ()))))
                (.jump Jm (.var gl2, (.var tk1, ())))))
            (.jump Jw2 (.var gl2, (.var tk1, ()))))
          (.jump Jw2 (.var gl2, (.var tk1, ()))))
        (.jump J2ex ())) (.jump J2ex ())) (.jump J2ex ())) .nil)
    fun (J2, ()) =>
  .jump J2 (.var g_len1, (.var ticks1, (.imm (0 : BitVec 64), ())))

public theorem eg_pass2_wp {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs1 vp1 : ArrVals}
    {hp rsz1 g_start g_cap ht_sz tick_lim g_len1 ticks1 wn : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (inv1 : EgInv F0 F_cur h vp1)
    (ha1 : vp1.arena = vs1.arena) (hv1 : vp1.values = vs1.values)
    (hwv1 : vp1.watch_vec = vs1.watch_vec) (hws1 : vp1.watch_stk = vs1.watch_stk)
    (hgs : g_start.toNat ≤ g_len1.toNat) (hg_hi : g_len1.toNat ≤ g_cap.toNat)
    (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat) (hwn_le : wn.toNat ≤ h.red_cap.toNat)
    (hrr1 : ∀ idx < wn.toNat,
      (vp1.red_refs[idx]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat)
    (hht1 : CongClHtInv h vp1 g_cap.toNat ht_sz.toNat)
    (hseq1 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vp1.scratch_buf g_len1.toNat 0)
    (hm1 : (Eq ((h.set_res_sz rsz1).At hp) ⋆ ArrSet h congExtractGatesArrs vp1 ⋆ R) mp)
    (hk : ∀ (gl2 tk2 rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EgInv F0 F_cur h vs' →
      vs'.arena = vs1.arena → vs'.values = vs1.values →
      vs'.watch_vec = vs1.watch_vec → vs'.watch_stk = vs1.watch_stk →
      g_start.toNat ≤ gl2.toNat → gl2.toNat ≤ g_cap.toNat →
      CongClHtInv h vs' g_cap.toNat ht_sz.toNat →
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs'.scratch_buf gl2.toNat 0 →
      (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (gl2, (tk2, ()))) m') :
    wp Γ Q X (egPass2Expr hp g_cap tick_lim h.arena h.work_stk1 h.work_stk2 h.red_refs h.values
      h.cur_vars g_len1 ticks1 wn k) mp := by
  have hseq1_w : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vp1.scratch_buf
      g_len1.toNat 0 :=
    congGateSeqOk_mono (by unfold congAndArityMax; decide) hseq1
  unfold egPass2Expr
  dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (gl2, _, wi, ()) m2 =>
      ∃ rsz2 : BitVec 64, egPass2HtInv hp F0 F_cur h vs1 vp1 g_start g_cap ht_sz wn R
        gl2 wi rsz2 m2)
    (fun (_, _, wi, ()) _ => wn.toNat - wi.toNat) ?_ ?_
  · intro J2 hJ2
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rsz1, vp1, inv1, ha1, hv1, hwv1, hws1, rfl, Nat.zero_le _, hgs, hg_hi, hht1,
          hseq1_w, hm1⟩
  · rintro J2 ⟨gl2, tk2, wi, ⟨⟩⟩ m2
      ⟨rsz2, vp, invp, hap, hvp, hwvp, hwsp, hrrp, hwi_le, hgl2_lo, hgl2_hi, hhtp, hseq2, hm2⟩
      ih2
    rw [Blocks.get_here]; dsimp only
    have hac := invp.bounds.arena_cap_lt; have hale := invp.bounds.arena_len_le
    have hrc := invp.caps.red_cap_lt
    unfold dimacsBound at hac hrc
    have harl : vp.arena.length = h.arena_cap.toNat := invp.arr_lens .arena (by decide)
    have hrrl : vp.red_refs.length = h.red_cap.toNat := invp.arr_lens .red_refs (by decide)
    have hws2l : vp.work_stk2.length = 2 * h.max_vars.toNat := invp.arr_lens .work_stk2 (by decide)
    refine wp_join_group (ts := []) (fun () m => m = m2) ?_ ?_
    · rintro _ ⟨⟩ m hm; rw [hm, Blocks.get_here]
      exact hk gl2 tk2 rsz2 vp m2 invp hap hvp hwvp hwsp hgl2_lo hgl2_hi hhtp hseq2 hm2
    · intro J2ex hJ2ex
      have hdone_same : J2ex () m2 := hJ2ex () m2 rfl
      have hm2_s := hm2
      rw [eg_mem_eq_scan] at hm2_s
      unfold eg_scan_mem at hm2_s
      clear hm2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hwi_lt : wi.toNat < wn.toNat := by assumption
            have hwi_rr : wi.toNat < vp.red_refs.length := by omega
            have h4_wi : (wi * 4#64).toNat / 4 = wi.toNat := idx_mul4_div4 (by omega)
            have hwi_4_rr : (wi * 4#64).toNat / 4 < vp.red_refs.length := by
              rw [h4_wi]; exact hwi_rr
            let wpv := (vp.red_refs[wi.toNat]'hwi_rr).setWidth 64
            have hwp_ref : wpv.toNat ∈ arenaClauseRefs vp.arena h.arena_len.toNat := by
              have h1 := hrr1 wi.toNat hwi_lt
              rw [← hrrp, List.getElem?_eq_getElem hwi_rr, Option.getD_some] at h1
              rwa [hap, Common.bv32_setWidth64_toNat]
            have hwp_wf := invp.arena_inv.refs_wf wpv.toNat hwp_ref
            have hwp_arr : wpv.toNat < vp.arena.length := by omega
            have h4_wp : (wpv * 4#64).toNat / 4 = wpv.toNat := idx_mul4_div4 (by omega)
            have hwp_4_arr : (wpv * 4#64).toNat / 4 < vp.arena.length := by
              rw [h4_wp]; exact hwp_arr
            have hwp2_n : (wpv + 2#64).toNat = wpv.toNat + 2 := by bv_alg
            have hwp2_arr : (wpv + 2#64).toNat < vp.arena.length := by omega
            have h4_wp2 : ((wpv + 2#64) * 4#64).toNat / 4 = (wpv + 2#64).toNat :=
              idx_mul4_div4 (by omega)
            have hwp2_4_arr : ((wpv + 2#64) * 4#64).toNat / 4 < vp.arena.length := by
              rw [h4_wp2]; exact hwp2_arr
            have hwi1_n : (wi + 1#64).toNat = wi.toNat + 1 := eg_bv64_add1_lt (by omega)
            have hwpv_sym : (vp.red_refs[(wi * 4#64).toNat / 4]'hwi_4_rr).setWidth 64 = wpv := by
              simp only [wpv, eg_list_getElem_congr h4_wi hwi_4_rr hwi_rr]
            have hwp4_sym : (((vp.red_refs[(wi * 4#64).toNat / 4]'hwi_4_rr).setWidth 64) *
                4#64).toNat / 4 = wpv.toNat := by
              rw [hwpv_sym, h4_wp]
            have hwp4_arr_s : (((vp.red_refs[(wi * 4#64).toNat / 4]'hwi_4_rr).setWidth 64) *
                4#64).toNat / 4 < vp.arena.length := by
              rw [hwp4_sym]; exact hwp_arr
            have hwp2_sym : (((vp.red_refs[(wi * 4#64).toNat / 4]'hwi_4_rr).setWidth 64 + 2#64) *
                4#64).toNat / 4 = (wpv + 2#64).toNat := by
              rw [hwpv_sym, h4_wp2]
            have hwp2_arr_s : (((vp.red_refs[(wi * 4#64).toNat / 4]'hwi_4_rr).setWidth 64 + 2#64) *
                4#64).toNat / 4 < vp.arena.length := by
              rw [hwp2_sym]; exact hwp2_arr
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64, i64])
                  (fun (gl', (_, ())) mj => ∃ rszj : BitVec 64,
                    egPass2HtInv hp F0 F_cur h vs1 vp1 g_start g_cap ht_sz wn R gl' (wi + 1#64)
                      rszj mj) ?_ ?_
                · rintro _ ⟨gl', tk', ⟨⟩⟩ mj ⟨rszj, hinvj⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [show (wi + 1 : BitVec 64) = wi + 1#64 from rfl, hwi1_n]; omega
                    · ftactic => exact ⟨rszj, hinvj⟩
                · intro Jw2 hJw2
                  have hm2_arr : (Eq ((h.set_res_sz rsz2).At hp) ⋆ ArrSet h congExtractGatesArrs
                      vp ⋆ R) m2 := by
                    rw [eg_mem_eq_scan]; unfold eg_scan_mem; exact hm2_s
                  clear hm2_s
                  have hjw2_same : Jw2 (gl2, (tk2 + 1#64, ())) m2 :=
                    hJw2 (gl2, (tk2 + 1#64, ())) m2 ⟨rsz2, vp, invp, hap, hvp, hwvp, hwsp, hrrp,
                      by omega, hgl2_lo, hgl2_hi, hhtp, hseq2, hm2_arr⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h4_wi_sym : wi.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = wi.toNat := by
                          rw [show (4 % 2 ^ 64 : Nat) = 4 from rfl, Nat.mod_eq_of_lt (by omega),
                            Nat.mul_div_cancel _ (by decide)]
                        have hwpv_wi : (vp.red_refs[wi.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                            by rw [h4_wi_sym]; exact hwi_rr)).toNat = wpv.toNat := by
                          rw [Common.bv32_setWidth64_toNat]
                          congr 1
                          exact eg_list_getElem_congr h4_wi_sym
                            (by rw [h4_wi_sym]; exact hwi_rr) hwi_rr
                        have hng_s : (vp.arena[(vp.red_refs[wi.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                            by rw [h4_wi_sym]; exact hwi_rr)).toNat]'(
                            by rw [hwpv_wi]; exact hwp_arr) &&&
                            (524288#32 ||| 4194304#32)) = 0#32 := by assumption
                        have hng_raw : (vp.arena[wpv.toNat]'hwp_arr &&& 0x00480000#32) = 0#32 := by
                          rw [← eg_list_getElem_congr hwpv_wi
                            (by rw [hwpv_wi]; exact hwp_arr) hwp_arr]
                          simpa only [show (524288#32 ||| 4194304#32 : BitVec 32) =
                            0x00480000#32 from rfl] using hng_s
                        obtain ⟨hng, hsz_eq, hbd_sz⟩ :=
                          eg_clause_hdr_ok invp hwp_ref hwp_arr hwp2_n hwp2_arr hng_raw
                        dsimp only
                        let wpv_s := (vp.red_refs[(wi * 4#64).toNat / 4]'hwi_4_rr).setWidth 64
                        let sz_s := vp.arena[((wpv_s + 2#64) * 4#64).toNat / 4]'hwp2_arr_s
                        have hsz_get : sz_s = vp.arena[(wpv + 2#64).toNat]'hwp2_arr :=
                          eg_list_getElem_congr hwp2_sym hwp2_arr_s hwp2_arr
                        have hwp_ref_s :
                            wpv_s.toNat ∈ arenaClauseRefs vp.arena h.arena_len.toNat := by
                          dsimp only [wpv_s]; rw [hwpv_sym]; exact hwp_ref
                        have hng_s' : arenaClauseGarb vp.arena wpv_s.toNat = false := by
                          dsimp only [wpv_s]; rw [hwpv_sym]; exact hng
                        have hsz_eq_s : arenaClauseSize vp.arena wpv_s.toNat = sz_s.toNat := by
                          dsimp only [wpv_s]; rw [hwpv_sym, hsz_get]; exact hsz_eq
                        have hbd_sz_s : wpv_s.toNat + 3 + sz_s.toNat ≤ vp.arena.length := by
                          dsimp only [wpv_s]; rw [hwpv_sym, hsz_get]; exact hbd_sz
                        refine eg_pass2_collect_wp invp hwp_ref_s hng_s' hsz_eq_s hbd_sz_s hm2_arr
                          fun usz mx mn sat _kk ws2 m_b hws2_l hnsat hmb => ?_
                        let vsb := vp.set .work_stk2 ws2
                        have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 invp hws2_l
                        have hhtb : CongClHtInv h vsb g_cap.toNat ht_sz.toNat := fun h64 => hhtp h64
                        dsimp only
                        refine wp_join_group (ts := [i64, i64])
                          (fun (gl', (_, ())) mj => ∃ rszj : BitVec 64,
                            egPass2HtInv hp F0 F_cur h vs1 vp1 g_start g_cap ht_sz wn R gl'
                              (wi + 1#64) rszj mj)
                          (fun _ ⟨gl', tk', ⟨⟩⟩ mj h => by
                            rw [Blocks.get_here]; dsimp only
                            exact hJw2 (gl', (tk', ())) mj h) ?_
                        intro Jm hJm
                        have hjm_same : Jm (gl2, (tk2 + 1#64, ())) m_b :=
                          hJm (gl2, (tk2 + 1#64, ())) m_b ⟨rsz2, vsb, hinvb, hap, hvp, hwvp, hwsp,
                            hrrp, by omega, hgl2_lo, hgl2_hi, hhtb, hseq2, hmb⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hjm_same
                          · ftactic =>
                              have hsat_f : sat = false := by assumption
                              have hu66 : 66 ≤ usz.toNat := by bv_alg
                              have hu_max : usz.toNat ≤ 1000001 := by bv_alg
                              have hucv_mod : usz.toNat % 2 ^ 64 ≤ h.cur_vars.toNat := by assumption
                              have hucv : usz.toNat ≤ h.cur_vars.toNat := by
                                have hmx := invp.bounds.max_vars_lt; unfold dimacsBound at hmx
                                rwa [Nat.mod_eq_of_lt (by omega)] at hucv_mod
                              obtain ⟨_, _, hlt_u, hdiff_u, hent_u⟩ := hnsat hsat_f
                              refine wp_join_group (ts := [i64, i64])
                                (fun (gl', (_, ())) mj => ∃ rszj : BitVec 64,
                                  egPass2HtInv hp F0 F_cur h vs1 vp1 g_start g_cap ht_sz wn R gl'
                                    (wi + 1#64) rszj mj)
                                (fun _ ⟨gl', tk', ⟨⟩⟩ mj h => by
                                  rw [Blocks.get_here]; dsimp only
                                  exact hJm (gl', (tk', ())) mj h) ?_
                              intro Jn hJn
                              have hjn_same : Jn (gl2, (tk2 + 1#64, ())) m_b :=
                                hJn (gl2, (tk2 + 1#64, ())) m_b ⟨rsz2, vsb, hinvb, hap, hvp, hwvp,
                                  hwsp, hrrp, by omega, hgl2_lo, hgl2_hi, hhtb, hseq2, hmb⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hdiff_lit : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
                                        (vsb.work_stk2[j]?.getD 0#32).toNat ≠
                                        (vsb.work_stk2[j2]?.getD 0#32).toNat :=
                                      fun j hj j2 hj2 hne heq =>
                                        hdiff_u j hj j2 hj2 hne (congrArg (· / 2) heq)
                                    refine eg_call_extAnd_hdr_wp hExtAnd (maxA := congAndArityMax)
                                      (Nat.le_refl _) hinvb (by omega)
                                      (by unfold congAndArityMax; omega) hucv hgl2_hi hgcap hseq2
                                      hlt_u hdiff_lit hent_u hmb
                                      fun ret rsz' vs' m' inv' ha' hv' hwv' hws' _hws1' _hws2' hrr'
                                        hlo' hhi' _hpre _hpost hseq' hm' => ?_
                                    exact hJn (ret, (rsz', ())) m' ⟨rsz', vs', inv',
                                      ha'.trans hap, hv'.trans hvp, hwv'.trans hwvp,
                                      hws'.trans hwsp, hrr'.trans hrrp, by omega,
                                      Nat.le_trans hgl2_lo hlo', hhi',
                                      eg_clht_congr hhtb ha' _hpost, hseq', hm'⟩
                                · ftactic => exact hjn_same
                                · ftactic => exact hjn_same
                          · ftactic => exact hjm_same
                          · ftactic => exact hjm_same
                          · ftactic => exact hjm_same
                    · ftactic => exact hjw2_same
                    · ftactic => exact hjw2_same
        · ftactic => exact hdone_same
        · ftactic => exact hdone_same
        · ftactic => exact hdone_same

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
