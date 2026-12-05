/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_try_xor_ite
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_xor_k
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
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

/-!
# Pass-3 XOR/ITE Step Proofs for `kissat_congruence_extract_gates`
(`Proofs.Congruence.ExtractGatesSteps3`)

Small-footprint FrameCalc proofs (`0` `FullMem`, `0` `Proof.*`) for Pass 3:
1. `eg_pass3_collect_wp`: bounded (`usz ≤ 5`, no false lits) literal collection.
2. `eg_pass3_narrow_wp`: `try_xor_ite` (`usz == 3`) and `extract_xor_k` (`4 ≤ usz ≤ 5`).
3. `eg_pass3_wp`: full Pass-3 arena scan loop returning final `g_len`.
-/

set_option autoImplicit false
set_option framecalc.check true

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

/-! ## 1. Shared `work_stk2` Scan Lemma -/

private theorem eg_arrset_rest_set_ws2_3 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .work_stk2 ws2) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_scan_set_ws2_3 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    eg_scan_mem h (vs.set .work_stk2 ws2) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem
  rw [eg_arrset_rest_set_ws2_3]
  rfl

/-! ## 2. Pass-3 Literal Collection (`eg_pass3_collect_wp`) -/

@[expose] public def egPass3CollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar base vals cv : V i64) (p : V i64) (sz : V i32)
    (k : Tup V [i32, i32, .bool, .bool, i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, .bool, .bool, i32]]) (fun (_B3, ()) => .cons k .nil)
    fun (B3, ()) =>
  .group (sig := [[i32, i32, i32]]) (fun (L3, ()) =>
    .cons (fun (usz, (neg_p, (kk, ()))) =>
      egCmp32 .ult (.var kk) (.var sz) fun ck => .jnz (.var ck) (
        egL2 (.add i64) (.var p) (.imm (3 : BitVec 64)) fun p3 =>
        egL1 (.zext 32 64) (.var kk) fun k64 =>
        egL2 (.add i64) (.var p3) (.var k64) fun pk =>
        egLd32Idx ar pk fun l => egLd8 vals l fun lv =>
        egSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump B3 (.var usz, (.var neg_p,
            (.imm (true : Bool), (.imm (false : Bool), (.var kk, ())))))) (
        egSgn0 .slt lv fun hn => .jnz (.var hn) (
          .jump B3 (.var usz, (.var neg_p,
            (.imm (false : Bool), (.imm (true : Bool), (.var kk, ())))))) (
        .group (sig := [[i32, i32]])
          (fun (_Jl, ()) => .cons (fun (u', (np', ())) =>
            egL2 (.add i32) (.var kk) (.imm (1 : BitVec 32)) fun kk1 =>
            .jump L3 (.var u', (.var np', (.var kk1, ())))) .nil) fun (Jl, ()) =>
        egSgn0 .eq lv fun hz => .jnz (.var hz) (
          egCmp32 .uge (.var usz) (.imm (5 : BitVec 32)) fun u5 =>
          .jnz (.var u5) (.jump B3 (.imm (6 : BitVec 32), (.var neg_p,
            (.imm (false : Bool), (.imm (false : Bool), (.var kk, ())))))) (
          egL1 (.zext 32 64) (.var usz) fun u64 =>
          egCmp64 .uge (.var u64) (.var cv) fun ucv =>
          .jnz (.var ucv) (.jump B3 (.imm (6 : BitVec 32), (.var neg_p,
            (.imm (false : Bool), (.imm (false : Bool), (.var kk, ())))))) (
          egWs2SetExpr base usz l (
          egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
          .group (sig := [[i32]]) (fun (_Jnp, ()) => .cons (fun (np', ()) =>
            .jump Jl (.var u1, (.var np', ()))) .nil) fun (Jnp, ()) =>
          egL2 (.and i32) (.var l) (.imm (1 : BitVec 32)) fun b1 =>
          egCmp32 .ne (.var b1) (.imm (0 : BitVec 32)) fun hb1 => .jnz (.var hb1)
            (egL2 (.xor i32) (.var neg_p) (.imm (1 : BitVec 32)) fun np1 =>
              .jump Jnp (.var np1, ()))
            (.jump Jnp (.var neg_p, ()))))))
        (.jump Jl (.var usz, (.var neg_p, ()))))))
      (.jump B3 (.var usz, (.var neg_p,
        (.imm (false : Bool), (.imm (false : Bool), (.var kk, ()))))))) .nil) fun (L3, ()) =>
  .jump L3 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))

public theorem eg_pass3_collect_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz p : BitVec 64} {sz_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i32, i32, .bool, .bool, i32] → Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs.arena.length)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hk : ∀ usz neg_p sat has_false kk ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (sat = false → has_false = false → usz.toNat ≤ 5 →
        egNegPBit ws2' usz neg_p ∧ egCollectDone F_cur h.cur_vars.toNat usz ws2') →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2') ⋆ R) m' →
      wp Γ Q X (k (usz, (neg_p, (sat, (has_false, (kk, ())))))) m') :
    wp Γ Q X (egPass3CollectExpr h.arena h.work_stk2 h.values h.cur_vars p sz_bv k) mp := by
  have hac := inv.bounds.arena_cap_lt; have hmx := inv.bounds.max_vars_lt
  unfold dimacsBound at hac hmx
  have hale := inv.bounds.arena_len_le; have hcv_le := inv.bounds.cur_vars_le
  have harl : vs.arena.length = h.arena_cap.toNat := inv.arr_lens .arena (by decide)
  have hvalsl : vs.values.length = 2 * h.max_vars.toNat := inv.arr_lens .values (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  unfold egPass3CollectExpr
  dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx, egLd8, egSgn0]
  refine wp_loop_break_group (brkTs := [i32, i32, .bool, .bool, i32])
    (lpTs := [i32, i32, i32])
    (fun (usz, neg_p, sat, has_false, _, ()) mb => ∃ ws2 : List (BitVec 32),
      ws2.length = 2 * h.max_vars.toNat ∧
      (sat = false → has_false = false → usz.toNat ≤ 5 →
        egNegPBit ws2 usz neg_p ∧ egCollectDone F_cur h.cur_vars.toNat usz ws2) ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mb)
    (fun rem (usz, neg_p, kk, ()) mk => ∃ ws2 : List (BitVec 32),
      rem = sz_bv.toNat - kk.toNat ∧ usz.toNat ≤ 5 ∧ egNegPBit ws2 usz neg_p ∧
      egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
        p.toNat sz_bv.toNat usz kk ws2 ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mk) ?_ ?_ ?_
  · rintro _ ⟨usz, neg_p, sat, has_false, kk, ⟨⟩⟩ mb ⟨ws2, hws2_l, hnsat, hmb⟩
    rw [Blocks.get_here]
    exact hk usz neg_p sat has_false kk ws2 mb hws2_l hnsat hmb
  · rintro B3 L3 rem3 ⟨usz, neg_p, kk, ⟨⟩⟩ mk hB3 hL3
      ⟨ws2, rfl, hu5_le, hneg_u, ⟨hws2_l, hkk_le, hu_max, hu_k, hu_cv, hlt_u,
        ⟨idxs, hid_len, hid_nd, hid_lt, hws2_map, hcov_k⟩⟩, hmk⟩
    rw [Blocks.get_here]; dsimp only
    let vsb := vs.set .work_stk2 ws2
    have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 inv hws2_l
    have hmk_s : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vsb ⋆ R) mk :=
      hmk
    rw [eg_mem_eq_scan, eg_scan_set_ws2_3] at hmk_s
    clear hmk
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkk_lt : kk.toNat < sz_bv.toNat := by bv_omega
          have hkk1_n : (kk + 1#32).toNat = kk.toNat + 1 := by bv_omega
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
          have hmk_arr : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
              vsb ⋆ R) mk := by
            rw [eg_mem_eq_scan, eg_scan_set_ws2_3]; exact hmk_s
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨ws2, hws2_l, (fun hf => by cases hf), hmk_arr⟩
            · ftactic => exact ⟨ws2, hws2_l, (fun _ hf => by cases hf), hmk_arr⟩
            · ftactic =>
                refine wp_join_group (ts := [i32, i32])
                  (fun (u', np', ()) mc' => ∃ ws2' : List (BitVec 32),
                    u'.toNat ≤ 5 ∧ egNegPBit ws2' u' np' ∧
                    egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
                      p.toNat sz_bv.toNat u' (kk + 1#32) ws2' ∧
                    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                      (vs.set .work_stk2 ws2') ⋆ R) mc')
                  (fun _ ⟨u', np', ⟨⟩⟩ mc' ⟨ws2', hu5', hneg', hbase', hmc'⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [show (kk + 1 : BitVec 32) = kk + 1#32 from rfl]
                        exact hL3 (sz_bv.toNat - (kk + 1#32).toNat)
                          (u', np', kk + 1#32, ()) mc' (by rw [hkk1_n]; omega)
                          ⟨ws2', rfl, hu5', hneg', hbase', hmc'⟩) ?_
                intro Jl hJl
                clear hmk_s
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨ws2, hws2_l, (fun _ _ h => absurd h (by decide)), hmk_arr⟩
                  · ftactic =>
                      exact ⟨ws2, hws2_l, (fun _ _ h => absurd h (by decide)), hmk_arr⟩
                  · ftactic =>
                      have hu_lt5 : usz.toNat < 5 := by bv_omega
                      have hu_lt_cv : usz.toNat < h.cur_vars.toNat := by
                        have hnot : ¬ h.cur_vars.toNat ≤ usz.toNat % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt (by omega)] at hnot; omega
                      have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 := by bv_omega
                      have hu_ws2 : usz.toNat < ws2.length := by omega
                      have hu_ws2_64 : (usz.setWidth 64).toNat < vsb.work_stk2.length := by
                        change (usz.setWidth 64).toNat < ws2.length
                        rw [Dense.bv32_setWidth64_toNat]; exact hu_ws2
                      refine eg_ws2_set_wp hinvb hu_ws2_64 hmk_arr fun ws2' m_st hws2'_l
                          hset_eq hm2' => ?_
                      have hws2'_eq : ws2' = ws2.set usz.toNat lk := hset_eq
                      have hm2'' : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                          (vs.set .work_stk2 ws2') ⋆ R) m_st := by
                        rwa [show vsb.set .work_stk2 ws2' = vs.set .work_stk2 ws2' by
                          cases vs; rfl] at hm2'
                      have hstep := eg_collect_append_ok hu_ws2 (by omega) hlk_eq hlk_n
                        hlt_u hid_len hid_nd hid_lt hws2_map hcov_k
                      have hneg_st := eg_collect_negp_step (lk := lk) hu_ws2 hneg_u
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i32])
                            (fun (np', ()) mnp => mnp = m_st ∧ egNegPBit ws2' (usz + 1#32) np')
                            (fun _ ⟨np', ⟨⟩⟩ mnp ⟨hmnp, hnp'⟩ => by
                              rw [hmnp, Blocks.get_here]
                              exact hJl (usz + 1#32, np', ()) m_st
                                ⟨ws2', by omega, hnp',
                                 ⟨hws2'_l, by omega, by omega, by omega, by omega,
                                  by rw [hu1_n, hws2'_eq]; exact hstep.1,
                                  by rw [hu1_n, hkk1_n, hws2'_eq]; exact hstep.2⟩,
                                 hm2''⟩)
                            fun Jnp hJnp => by
                              dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hne0 : (lk &&& 1#32) ≠ 0#32 := by
                                      rw [← hlk_sym]; exact (by assumption)
                                    refine ⟨rfl, ?_⟩
                                    dsimp only [egNegPBit]
                                    rw [hu1_n, hws2'_eq]
                                    simpa [bne_iff_ne.mpr hne0] using hneg_st
                                · ftactic =>
                                    have heq0 : (lk &&& 1#32) = 0#32 := by
                                      rw [← hlk_sym]; exact (by assumption)
                                    refine ⟨rfl, ?_⟩
                                    dsimp only [egNegPBit]
                                    rw [hu1_n, hws2'_eq]
                                    simpa [heq0] using hneg_st
                  · ftactic =>
                      exfalso
                      let idx_a := vs.arena[(p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                        2 ^ 64 / 4]'(by rw [h4_sym, ← hp3k_n]; exact hp3k_arr)
                      have h_idx_lt : idx_a.toNat < 2 * h.cur_vars.toNat := by
                        have hia : idx_a = lk := hlk_sym
                        rw [hia]; exact hlk_n
                      have hv_bd : idx_a.toNat < vs.values.length := by rw [hvalsl]; omega
                      rcases inv.vals_sound.domain idx_a.toNat h_idx_lt with hv0 | hv1 | hvff
                      · rw [List.getElem?_eq_getElem hv_bd, Option.getD_some] at hv0
                        have hne0 : BitVec.signExtend 32 (vs.values[idx_a.toNat]'hv_bd) ≠ 0#32 :=
                          by assumption
                        exact hne0 (by rw [hv0]; decide)
                      · rw [List.getElem?_eq_getElem hv_bd, Option.getD_some] at hv1
                        have hsgt : BitVec.slt 0#32
                            (BitVec.signExtend 32 (vs.values[idx_a.toNat]'hv_bd)) = false :=
                          by assumption
                        have ht : BitVec.slt 0#32 (BitVec.signExtend 32 1#8) = true := by decide
                        rw [hv1, ht] at hsgt; cases hsgt
                      · rw [List.getElem?_eq_getElem hv_bd, Option.getD_some] at hvff
                        have hslt : BitVec.slt
                            (BitVec.signExtend 32 (vs.values[idx_a.toNat]'hv_bd)) 0#32 = false :=
                          by assumption
                        have hf : BitVec.slt (BitVec.signExtend 32 0xFF#8) 0#32 = true := by decide
                        rw [hvff, hf] at hslt; cases hslt
      · ftactic =>
          have hkk_e : kk.toNat = sz_bv.toNat := by bv_omega
          obtain ⟨hdiff_u, hent_u⟩ := eg_clause_collect_done inv hp_ref hng hsz_eq hbd_sz
            (by omega) hid_len hid_nd (hkk_e ▸ hid_lt) hws2_map (hkk_e ▸ hcov_k)
          exact ⟨ws2, hws2_l, fun _ _ _ => ⟨hneg_u, hu_max, hu_cv, hlt_u, hdiff_u, hent_u⟩, by
            rw [eg_mem_eq_scan, eg_scan_set_ws2_3]; exact hmk_s⟩
  · intro _ L3 _ hL3
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL3 sz_bv.toNat (0#32, 0#32, 0#32, ()) mp
          ⟨vs.work_stk2, rfl, Nat.zero_le _, rfl, eg_collect_init hws2l, by
            rwa [show vs.set .work_stk2 vs.work_stk2 = vs by cases vs; rfl]⟩

/-! ## 3. Pass-3 Narrow Helper & Full Pass-3 Loop (`eg_pass3_narrow_wp`, `eg_pass3_wp`) -/

@[expose] public def egPass3NarrowExpr {V : Ty → Type} {L : List Ty → Type}
    (hp base g_cap ht_off ht_sz gl3 tk' : V i64)
    (usz neg_p : V i32) (sat has_false : V .bool) (J3s : L [i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun (_Jcond, ()) => .cons (fun (gl', (tk'', ())) =>
    .jump J3s (.var gl', (.var tk'', ()))) .nil) fun (Jcond, ()) =>
  .group (sig := [[]]) (fun (_Jek, ()) => .cons (fun () =>
    .group (sig := [[i64, i64]]) (fun (_Jx4, ()) => .cons (fun (gl', (tk'', ())) =>
      .jump Jcond (.var gl', (.var tk'', ()))) .nil) fun (Jx4, ()) =>
    .jnz (.var sat) (.jump Jx4 (.var gl3, (.var tk', ()))) (
      .jnz (.var has_false) (.jump Jx4 (.var gl3, (.var tk', ()))) (
        egCmp32 .uge (.var usz) (.imm (4 : BitVec 32)) fun c4 => .jnz (.var c4) (
          egCmp32 .ule (.var usz) (.imm (5 : BitVec 32)) fun c5 => .jnz (.var c5) (
            egL1 (.zext 32 64) (.var usz) fun u64 =>
            egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun up1 =>
            egL1 (.zext 32 64) (.var up1) fun up64 =>
            egL2 (.mul i64) (.var u64) (.var up64) fun szn =>
            egL2 (.add i64) (.var gl3) (.var szn) fun gnx =>
            egCmp64 .ule (.var gnx) (.var g_cap) fun cg => .jnz (.var cg) (
              egL1 (.zext 32 64) (.var usz) fun uk64 =>
              egL1 (.zext 32 64) (.var neg_p) fun np64 =>
              egL1 (.sext 32 64) (.imm (32 : BitVec 32)) fun s32 =>
              egL2 (.shl i64) (.var np64) (.var s32) fun npsh =>
              egL2 (.or i64) (.var uk64) (.var npsh) fun k_neg =>
              .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                "kissat_congruence_extract_xor_k"
                (.var hp, (.var k_neg, (.var gl3, (.var g_cap, (.var ht_off,
                  (.var ht_sz, ())))))) fun (ret, ()) =>
              egL2 (.add i64) (.var tk') (.imm (8 : BitVec 64)) fun tk8 =>
              .jump Jx4 (.var ret, (.var tk8, ())))
            (.jump Jx4 (.var gl3, (.var tk', ()))))
          (.jump Jx4 (.var gl3, (.var tk', ()))))
        (.jump Jx4 (.var gl3, (.var tk', ())))))) .nil) fun (Jek, ()) =>
  .jnz (.var sat) (.jump Jek ()) (
    .jnz (.var has_false) (.jump Jek ()) (
      egCmp32 .eq (.var usz) (.imm (3 : BitVec 32)) fun c3 => .jnz (.var c3) (
        egL2 (.add i64) (.var gl3) (.imm (12 : BitVec 64)) fun g12 =>
        egCmp64 .ule (.var g12) (.var g_cap) fun cg3 => .jnz (.var cg3) (
          egL1 (.sext 32 64) (.imm (0 : BitVec 32)) fun z0 =>
          egLd32Idx base z0 fun l0 =>
          egL1 (.zext 32 64) (.var l0) fun l0_64 =>
          egL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun z1 =>
          egLd32Idx base z1 fun l1 =>
          egL1 (.zext 32 64) (.var l1) fun l1_64 =>
          egL1 (.sext 32 64) (.imm (32 : BitVec 32)) fun s32 =>
          egL2 (.shl i64) (.var l1_64) (.var s32) fun l1sh =>
          egL2 (.or i64) (.var l0_64) (.var l1sh) fun ab =>
          egL1 (.sext 32 64) (.imm (2 : BitVec 32)) fun z2 =>
          egLd32Idx base z2 fun l2 =>
          egL1 (.sext 32 64) (.imm (32 : BitVec 32)) fun s32' =>
          egL2 (.shl i64) (.var g_cap) (.var s32') fun gcsh =>
          egL2 (.or i64) (.var gl3) (.var gcsh) fun gcap_p =>
          .call (as := [i64, i64, i32, i64, i64, i64]) (bs := [i64])
            "kissat_congruence_try_xor_ite"
            (.var hp, (.var ab, (.var l2, (.var gcap_p, (.var ht_off,
              (.var ht_sz, ())))))) fun (ret, ()) =>
          egL2 (.add i64) (.var tk') (.imm (4 : BitVec 64)) fun tk4 =>
          .jump Jcond (.var ret, (.var tk4, ())))
        (.jump Jek ()))
      (.jump Jek ())))

public theorem eg_pass3_narrow_wp {Γ : Env}
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec)
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {hp rsz g_start g_cap ht_sz gl3 tk' : BitVec 64}
    {usz neg_p : BitVec 32} {sat has_false : Bool}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost} {J3s : Cont [i64, i64]}
    (inv : EgInv F0 F_cur h vs)
    (hdone : sat = false → has_false = false → usz.toNat ≤ 5 →
      egNegPBit vs.work_stk2 usz neg_p ∧ egCollectDone F_cur h.cur_vars.toNat usz vs.work_stk2)
    (hgl_lo : g_start.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hht : CongClHtInv h vs g_cap.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf gl3.toNat 0)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hJ3s : ∀ gl'' tk'' vs'' m'',
      EgInv F0 F_cur h vs'' →
      vs''.arena = vs.arena → vs''.values = vs.values →
      vs''.watch_vec = vs.watch_vec → vs''.watch_stk = vs.watch_stk →
      g_start.toNat ≤ gl''.toNat → gl''.toNat ≤ g_cap.toNat →
      CongClHtInv h vs'' g_cap.toNat ht_sz.toNat →
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) m'' →
      J3s (gl'', (tk'', ())) m'') :
    wp Γ Q X (egPass3NarrowExpr hp h.work_stk2 g_cap g_cap ht_sz gl3 tk'
      usz neg_p sat has_false J3s) mp := by
  have hmx := inv.bounds.max_vars_lt; have hsc := inv.caps.scratch_cap_lt
  unfold dimacsBound at hmx hsc
  have hcv_le := inv.bounds.cur_vars_le
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  unfold egPass3NarrowExpr; dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx]
  refine wp_join_group (ts := [i64, i64])
    (fun (gl'', (tk'', ())) mj => ∃ vs'' : ArrVals,
      EgInv F0 F_cur h vs'' ∧ vs''.arena = vs.arena ∧ vs''.values = vs.values ∧
      vs''.watch_vec = vs.watch_vec ∧ vs''.watch_stk = vs.watch_stk ∧
      g_start.toNat ≤ gl''.toNat ∧ gl''.toNat ≤ g_cap.toNat ∧
      CongClHtInv h vs'' g_cap.toNat ht_sz.toNat ∧
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) mj)
    (fun _ ⟨gl'', tk'', ⟨⟩⟩ mj ⟨vs'', inv'', ha'', hv'', hwv'', hws'',
        hlo'', hhi'', hht'', hseq'', hmj⟩ => by
      rw [Blocks.get_here]; dsimp only
      exact hJ3s gl'' tk'' vs'' mj inv'' ha'' hv'' hwv'' hws'' hlo'' hhi'' hht'' hseq'' hmj)
    ?_
  intro Jcond hJcond
  refine wp_join_group (ts := []) (fun () mk => mk = mp) ?_ ?_
  · rintro _ ⟨⟩ mk hmk; rw [hmk, Blocks.get_here]
    refine wp_join_group (ts := [i64, i64])
      (fun (gl'', (tk'', ())) mj => ∃ vs'' : ArrVals,
        EgInv F0 F_cur h vs'' ∧ vs''.arena = vs.arena ∧ vs''.values = vs.values ∧
        vs''.watch_vec = vs.watch_vec ∧ vs''.watch_stk = vs.watch_stk ∧
        g_start.toNat ≤ gl''.toNat ∧ gl''.toNat ≤ g_cap.toNat ∧
        CongClHtInv h vs'' g_cap.toNat ht_sz.toNat ∧
        CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 ∧
        (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) mj)
      (fun _ ⟨gl'', tk'', ⟨⟩⟩ mj ⟨vs'', inv'', ha'', hv'', hwv'', hws'',
          hlo'', hhi'', hht'', hseq'', hmj⟩ => by
        rw [Blocks.get_here]; dsimp only
        exact hJcond (gl'', (tk'', ())) mj
          ⟨vs'', inv'', ha'', hv'', hwv'', hws'', hlo'', hhi'', hht'', hseq'', hmj⟩)
      ?_
    intro Jx4 hJx4
    have hjx4_same : Jx4 (gl3, (tk', ())) mp :=
      hJx4 (gl3, (tk', ())) mp ⟨vs, inv, rfl, rfl, rfl, rfl, hgl_lo, hgl_hi, hht, hseq, hm⟩
    sym =>
      fsteps_nogrp
      · ftactic => exact hjx4_same
      · ftactic => exact hjx4_same
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have hhf_f : has_false = false := by assumption
          have hu4 : 4 ≤ usz.toNat := by bv_omega
          have hu5 : usz.toNat ≤ 5 := by bv_omega
          obtain ⟨hneg, _, hucv, hlt_u, _, hent_u⟩ := hdone hsat_f hhf_f hu5
          dsimp only
          refine eg_call_extractXorK hExtractXorK (maxA := congAndArityMax)
            (by unfold congAndArityMax; decide) (Nat.le_refl _) inv hu4 hu5 hucv hgl_hi
            hgcap (Nat.le_refl _) hht hseq hlt_u hneg hent_u hm
            fun ret vs'' m'' inv'' ha'' hv'' hwv'' hws'' _hws1'' _hws2'' _hrr'' hlo_r hhi_r
              _hpre _hpost hht'' hseq'' hm'' => ?_
          dsimp only
          sym =>
            fsteps_nogrp
            fsteps_nogrp
            ftactic =>
              exact hJx4 (ret, (tk' + 8#64, ())) m'' ⟨vs'', inv'', ha'', hv'', hwv'', hws'',
                Nat.le_trans hgl_lo hlo_r, hhi_r, hht'', hseq'', hm''⟩
      · ftactic => exact hjx4_same
      · ftactic => exact hjx4_same
      · ftactic => exact hjx4_same
  · intro Jek hJek
    have hws2_m : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 vs.work_stk2) ⋆ R) mp := by
      rwa [show vs.set .work_stk2 vs.work_stk2 = vs by cases vs; rfl]
    rw [eg_mem_eq_scan, eg_scan_set_ws2_3] at hws2_m
    clear hm
    sym =>
      fsteps_nogrp
      · ftactic => exact rfl
      · ftactic => exact rfl
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have hhf_f : has_false = false := by assumption
          have hu3_eq : usz.toNat = 3 := by bv_omega
          have hgl12 : gl3.toNat + 12 ≤ g_cap.toNat := by bv_omega
          obtain ⟨_, _, hucv, hlt_u, hdiff_u, hent_u⟩ := hdone hsat_f hhf_f (by omega)
          have hcv3 : 3 ≤ h.cur_vars.toNat := by omega
          have h0_lt : 0 < vs.work_stk2.length := by rw [hws2l]; omega
          have h1_lt : 1 < vs.work_stk2.length := by rw [hws2l]; omega
          have h2_lt : 2 < vs.work_stk2.length := by rw [hws2l]; omega
          let a := vs.work_stk2[0 / 4]'(by rw [hws2l]; omega)
          let b := vs.work_stk2[4 / 4]'(by rw [hws2l]; omega)
          let cl := vs.work_stk2[8 / 4]'(by rw [hws2l]; omega)
          have ha0 : a = vs.work_stk2[0]'h0_lt := rfl
          have hb1 : b = vs.work_stk2[1]'h1_lt := rfl
          have hc2 : cl = vs.work_stk2[2]'h2_lt := rfl
          have ha_lt : a.toNat < 2 * h.cur_vars.toNat := by
            have h := hlt_u 0 (by omega)
            rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some, ← ha0] at h
          have hb_lt : b.toNat < 2 * h.cur_vars.toNat := by
            have h := hlt_u 1 (by omega)
            rwa [List.getElem?_eq_getElem h1_lt, Option.getD_some, ← hb1] at h
          have hc_lt : cl.toNat < 2 * h.cur_vars.toNat := by
            have h := hlt_u 2 (by omega)
            rwa [List.getElem?_eq_getElem h2_lt, Option.getD_some, ← hc2] at h
          have hab : a.toNat / 2 ≠ b.toNat / 2 := by
            have h := hdiff_u 0 (by omega) 1 (by omega) (by decide)
            rwa [List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem h1_lt,
              Option.getD_some, Option.getD_some, ← ha0, ← hb1] at h
          have hac : a.toNat / 2 ≠ cl.toNat / 2 := by
            have h := hdiff_u 0 (by omega) 2 (by omega) (by decide)
            rwa [List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem h2_lt,
              Option.getD_some, Option.getD_some, ← ha0, ← hc2] at h
          have hbc : b.toNat / 2 ≠ cl.toNat / 2 := by
            have h := hdiff_u 1 (by omega) 2 (by omega) (by decide)
            rwa [List.getElem?_eq_getElem h1_lt, List.getElem?_eq_getElem h2_lt,
              Option.getD_some, Option.getD_some, ← hb1, ← hc2] at h
          have hent3 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])
              := by
            have hr : ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat) =
                [a.toNat, b.toNat, cl.toNat] := by
              rw [hu3_eq]
              simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
                List.map_cons, List.map_nil, List.getElem?_eq_getElem h0_lt,
                List.getElem?_eq_getElem h1_lt, List.getElem?_eq_getElem h2_lt,
                Option.getD_some, ← ha0, ← hb1, ← hc2]
              rfl
            rwa [← hr]
          have hmg_arr : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R)
              mp := by
            rw [show vs = vs.set .work_stk2 vs.work_stk2 by cases vs; rfl,
              eg_mem_eq_scan, eg_scan_set_ws2_3]
            exact hws2_m
          sym =>
            fsteps_nogrp
            fsteps_nogrp
            ftactic =>
              clear hws2_m
              dsimp only
              refine eg_call_tryXorIte hTryXorIte (maxA := congAndArityMax)
                (by unfold congAndArityMax; decide) (Nat.le_refl _) inv ha_lt hb_lt hc_lt hab
                hac hbc hent3 (by omega) hgcap (Nat.le_refl _) hht hseq hmg_arr
                fun ret vs'' m'' inv'' ha'' hv'' hwv'' hws'' _hws1'' _hws2'' _hrr'' _htr''
                  hlo_r hhi_r _hpre _hpost hht'' hseq'' hm'' => ?_
              dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨vs'', inv'', ha'', hv'', hwv'', hws'',
                    Nat.le_trans hgl_lo hlo_r, hhi_r, hht'', hseq'', hm''⟩
      · ftactic => exact rfl
      · ftactic => exact rfl

private def egPass3Inv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs1 : ArrVals) (g_start g_cap ht_sz rsz : BitVec 64)
    (R : Mem 64 → Prop) (p gl : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ vp : ArrVals,
    EgInv F0 F_cur h vp ∧
    vp.arena = vs1.arena ∧ vp.values = vs1.values ∧
    vp.watch_vec = vs1.watch_vec ∧ vp.watch_stk = vs1.watch_stk ∧
    p.toNat ≤ h.arena_len.toNat ∧
    (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) ∧
    g_start.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧
    CongClHtInv h vp g_cap.toNat ht_sz.toNat ∧
    CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vp.scratch_buf gl.toNat 0 ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vp ⋆ R) mp

@[expose] public def egPass3Expr {V : Ty → Type} {L : List Ty → Type}
    (hp g_cap tick_lim ht_sz ar base vals cv gl2 tk2 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun (L3, ()) => .cons (fun (p, (gl, (tk, ()))) =>
    egL2 (.add i64) (.var hp) (.imm (48 : BitVec 64)) fun pal =>
    .load i64 (.var pal) fun alen =>
    egCmp64 .ult (.var p) (.var alen) fun cp => .jnz (.var cp) (
      egL2 (.add i64) (.var gl) (.imm (4 : BitVec 64)) fun g4 =>
      egCmp64 .ule (.var g4) (.var g_cap) fun cg => .jnz (.var cg) (
        egCmp64 .ult (.var tk) (.var tick_lim) fun ct => .jnz (.var ct) (
          egLd32Idx ar p fun hdr =>
          egL2 (.add i64) (.var p) (.imm (2 : BitVec 64)) fun p2 =>
          egLd32Idx ar p2 fun sz =>
          egL1 (.trunc 64 32) (.var p) fun p32 =>
          .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, (.var p32, ()))
            fun (np32, ()) =>
          egL1 (.zext 32 64) (.var np32) fun np =>
          egL2 (.add i64) (.var tk) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64, i64]]) (fun (_J3s, ()) =>
            .cons (fun (gl', (tk', ())) =>
              .jump L3 (.var np, (.var gl', (.var tk', ())))) .nil) fun (J3s, ()) =>
          egL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          egL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          egCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            egCmp32 .uge (.var sz) (.imm (3 : BitVec 32)) fun cs => .jnz (.var cs) (
              egPass3CollectExpr ar base vals cv p sz
                fun (usz, (neg_p, (sat, (has_false, (_kk, ()))))) =>
              egPass3NarrowExpr hp base g_cap g_cap ht_sz gl tk1 usz neg_p sat has_false J3s)
            (.jump J3s (.var gl, (.var tk1, ()))))
          (.jump J3s (.var gl, (.var tk1, ()))))
        (.ret (.var gl, ()))) (.ret (.var gl, ()))) (.ret (.var gl, ()))) .nil) fun (L3, ()) =>
  .jump L3 (.imm (0 : BitVec 64), (.var gl2, (.var tk2, ())))

public theorem eg_pass3_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec)
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs1 vp2 : ArrVals}
    {hp rsz2 g_start g_cap ht_sz tick_lim g_len2 ticks2 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    (inv2 : EgInv F0 F_cur h vp2)
    (ha2 : vp2.arena = vs1.arena) (hv2 : vp2.values = vs1.values)
    (hwv2 : vp2.watch_vec = vs1.watch_vec) (hws2 : vp2.watch_stk = vs1.watch_stk)
    (hgs : g_start.toNat ≤ g_len2.toNat) (hg_hi : g_len2.toNat ≤ g_cap.toNat)
    (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hht2 : CongClHtInv h vp2 g_cap.toNat ht_sz.toNat)
    (hseq2 : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vp2.scratch_buf g_len2.toNat 0)
    (hm2 : (Eq ((h.set_res_sz rsz2).At hp) ⋆ ArrSet h congExtractGatesArrs vp2 ⋆ R) mp)
    (hQ : ∀ (ret rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := h.set_res_sz rsz'
      ArrLensOk h' congExtractGatesArrs vs' →
      vs'.arena = vs1.arena → vs'.values = vs1.values →
      vs'.watch_vec = vs1.watch_vec → vs'.watch_stk = vs1.watch_stk →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      g_start.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractGatesArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (egPass3Expr hp g_cap tick_lim ht_sz h.arena h.work_stk2 h.values h.cur_vars
      g_len2 ticks2) mp := by
  have h0_mem : 0 = h.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
    rw [← ha2]; exact eg_arena0_mem inv2.arena_inv
  unfold egPass3Expr
  dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p3, gl3, _, ()) mp3 =>
      egPass3Inv hp F0 F_cur h vs1 g_start g_cap ht_sz rsz2 R p3 gl3 mp3)
    (fun (p3, _, _, ()) _ => h.arena_len.toNat - p3.toNat) ?_ ?_
  · intro L3 hL3
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨vp2, inv2, ha2, hv2, hwv2, hws2, Nat.zero_le _, h0_mem, hgs, hg_hi, hht2, hseq2,
          hm2⟩
  · rintro L3 ⟨p3, gl3, tk3, ⟨⟩⟩ mp3
      ⟨vp, invp, hap, hvp, hwvp, hwsp, hp3_le, hp3_mem, hgl3_lo, hgl3_hi, hht_p, hseq_p, hmp3⟩
      ih3
    rw [Blocks.get_here]; dsimp only
    have hac := invp.bounds.arena_cap_lt; have hale := invp.bounds.arena_len_le
    unfold dimacsBound at hac
    have harl : vp.arena.length = h.arena_cap.toNat := invp.arr_lens .arena (by decide)
    have hws2l : vp.work_stk2.length = 2 * h.max_vars.toNat := invp.arr_lens .work_stk2 (by decide)
    have hq_done : Q (gl3, ()) mp3 := by
      have hcfg : h.CfgEq (h.set_res_sz rsz2) := rfl
      have hlen' : ArrLensOk (h.set_res_sz rsz2) congExtractGatesArrs vp :=
        arrLensOk_congr_hdr hcfg.symm invp.arr_lens
      have hm3' : (Eq ((h.set_res_sz rsz2).At hp) ⋆
          ArrSet (h.set_res_sz rsz2) congExtractGatesArrs vp ⋆ R) mp3 := by
        rwa [← ArrSet.congr_hdr hcfg]
      exact hQ gl3 rsz2 vp mp3 hlen' hap hvp hwvp hwsp invp.marks_clr hgl3_lo hgl3_hi hseq_p hm3'
    have hp3_m := hmp3
    rw [eg_mem_eq_scan] at hp3_m
    unfold eg_scan_mem at hp3_m
    clear hmp3
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp3_lt : p3.toNat < h.arena_len.toNat := by assumption
          have hp3_ref_s1 := hp3_mem.resolve_left (by omega)
          have hp3_ref : p3.toNat ∈ arenaClauseRefs vp.arena h.arena_len.toNat := by
            rwa [hap]
          have hp3_wf := invp.arena_inv.refs_wf p3.toNat hp3_ref
          have hp3_arr : p3.toNat < vp.arena.length := by omega
          have h4_p3 : (p3 * 4#64).toNat / 4 = p3.toNat := idx_mul4_div4 (by omega)
          have hp3_4_arr : (p3 * 4#64).toNat / 4 < vp.arena.length := by
            rw [h4_p3]; exact hp3_arr
          have hp32_n : (p3 + 2#64).toNat = p3.toNat + 2 := by bv_omega
          have hp32_arr : (p3 + 2#64).toNat < vp.arena.length := by omega
          have h4_p2 : ((p3 + 2#64) * 4#64).toNat / 4 = (p3 + 2#64).toNat :=
            idx_mul4_div4 (by omega)
          have hp32_4_arr : ((p3 + 2#64) * 4#64).toNat / 4 < vp.arena.length := by
            rw [h4_p2]; exact hp32_arr
          obtain ⟨hp3_tr, hnp3_le, hnp3_mem, hp3_np3⟩ :=
            eg_arena_next_ok invp hp3_lt (by rwa [hap])
          let np3 := (BitVec.ofNat 32 (arenaNextOff vp.arena h.arena_len.toNat
            (p3.setWidth 32).toNat)).setWidth 64
          have hnp3_n := eg_arena_np_toNat (ar := vp.arena) hp3_wf.1 (by omega) hp3_tr
          have hnp3_le' : np3.toNat ≤ h.arena_len.toNat := hnp3_le
          have hnp3_mem' : np3.toNat = h.arena_len.toNat ∨
              np3.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
            rw [← hap]; exact hnp3_mem
          have hp3_lt_np : p3.toNat < np3.toNat := hp3_np3
          sym =>
            fsteps_nogrp
            fsteps_nogrp
            ftactic =>
              dsimp only
              have hp3_m_arr : (Eq ((h.set_res_sz rsz2).At hp) ⋆ ArrSet h congExtractGatesArrs
                  vp ⋆ R) mp3 := by
                rw [eg_mem_eq_scan]; unfold eg_scan_mem; exact hp3_m
              clear hp3_m
              refine eg_call_arenaNext hNext invp hp3_m_arr ?_
              dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
              refine wp_join_group (ts := [i64, i64])
                (fun (gl', (_, ())) mj =>
                  egPass3Inv hp F0 F_cur h vs1 g_start g_cap ht_sz rsz2 R np3 gl' mj) ?_ ?_
              · rintro _ ⟨gl', tk', ⟨⟩⟩ mj hinvj
                rw [Blocks.get_here]; dsimp only
                exact ih3 (np3, (gl', (tk', ()))) mj
                  (Nat.sub_lt_sub_left hp3_lt hp3_lt_np) hinvj
              · intro J3s hJ3s
                have hj3s_same : J3s (gl3, (tk3 + 1#64, ())) mp3 :=
                  hJ3s (gl3, (tk3 + 1#64, ())) mp3
                    ⟨vp, invp, hap, hvp, hwvp, hwsp, hnp3_le', hnp3_mem', hgl3_lo, hgl3_hi,
                      hht_p, hseq_p, hp3_m_arr⟩
                have hm_nx_c := hp3_m_arr
                clear hp3_m_arr
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hng_s : (vp.arena[(p3 * 4#64).toNat / 4]'hp3_4_arr &&&
                          (524288#32 ||| 4194304#32)) = 0#32 := by assumption
                      have hng_raw : (vp.arena[p3.toNat]'hp3_arr &&& 0x00480000#32) = 0#32 := by
                        rw [← eg_list_getElem_congr h4_p3 hp3_4_arr hp3_arr]
                        simpa only [show (524288#32 ||| 4194304#32 : BitVec 32) =
                          0x00480000#32 from rfl] using hng_s
                      obtain ⟨hng, hsz_eq, hbd_sz⟩ :=
                        eg_clause_hdr_ok invp hp3_ref hp3_arr hp32_n hp32_arr hng_raw
                      have hsz_get : vp.arena[((p3 + 2#64) * 4#64).toNat / 4]'hp32_4_arr =
                          vp.arena[(p3 + 2#64).toNat]'hp32_arr :=
                        eg_list_getElem_congr h4_p2 hp32_4_arr hp32_arr
                      refine eg_pass3_collect_wp invp hp3_ref hng
                        (by rw [hsz_get]; exact hsz_eq) (by rw [hsz_get]; exact hbd_sz) hm_nx_c
                        fun usz neg_p sat has_false _kk ws2 m_b hws2_l hnsat hmb => ?_
                      let vsb := vp.set .work_stk2 ws2
                      have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 invp hws2_l
                      have hht_b : CongClHtInv h vsb g_cap.toNat ht_sz.toNat := fun h64 => hht_p h64
                      dsimp only
                      exact eg_pass3_narrow_wp hTryXorIte hExtractXorK hinvb hnsat
                        hgl3_lo hgl3_hi hgcap hht_b hseq_p hmb
                        fun gl'' tk'' vs'' m'' inv'' ha'' hv'' hwv'' hws''
                          hlo'' hhi'' hht'' hseq'' hm'' =>
                        hJ3s (gl'', (tk'', ())) m'' ⟨vs'', inv'', ha''.trans hap, hv''.trans hvp,
                          hwv''.trans hwvp, hws''.trans hwsp, hnp3_le', hnp3_mem',
                          hlo'', hhi'', hht'', hseq'', hm''⟩
                  · ftactic => exact hj3s_same
                  · ftactic => exact hj3s_same
      · ftactic => exact hq_done
      · ftactic => exact hq_done
      · ftactic => exact hq_done

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
