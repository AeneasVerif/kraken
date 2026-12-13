/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndSteps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Subsequent-Candidate Step Proof (`Proofs.Congruence.ExtractAndSteps2`)

Small-footprint FrameCalc proof (`0` `FullMem`, `0` `Proof.*`) for:
1. `ae_cinz_scan_k_wp` (private helper)
2. `ae_cinz_step_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

@[expose] public noncomputable def aeCinzScanKExpr {V : Ty → Type} {L : List Ty → Type}
    (ticks off64 wend64 tick_lim nlits : V i64) (not_lhs : V i32)
    (wstk lm wsort : V i64) (J8 : L [i64, i64, i32]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i32]]) (fun (J9, ()) =>
    .cons (fun (tki, (wi, (sc, ()))) => aeCmp64 .ult (.var wi) (.var wend64) fun hwi =>
      .jnz (.var hwi) (aeCmp64 .ult (.var tki) (.var tick_lim) fun htk => .jnz (.var htk) (
        aeLd32Idx wstk wi fun w0 => aeL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun w1 =>
        aeL2 (.add i64) (.var tki) (.imm (1 : BitVec 64)) fun t1 =>
        .group (sig := [[i64, i32]]) (fun (_J10, ()) => .cons (fun (wn, (sn', ())) =>
          .jump J9 (.var t1, (.var wn, (.var sn', ())))) .nil) fun (J10, ()) =>
        aeL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        aeCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb =>
        .jnz (.var hb) (
          aeL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[i32]]) (fun (_J11, ()) =>
            .cons (fun (sn', ()) => .jump J10 (.var w1, (.var sn', ()))) .nil) fun (J11, ()) =>
          aeL1 (.zext 32 64) (.var ot) fun ot64 =>
            aeCmp64 .ult (.var ot64) (.var nlits) fun hol =>
          .jnz (.var hol) (aeCmp32 .ne (.var ot) (.var not_lhs) fun hne => .jnz (.var hne) (
            aeLd8 lm ot fun lmo => aeByteAndEq .eq lmo (5 : BitVec 32) (1 : BitVec 32) fun h5 =>
            .jnz (.var h5) (
              aeL1 (.zext 32 64) (.var ot) fun o64 =>
                aeL2 (.add i64) (.var lm) (.var o64) fun p =>
              aeLd8 lm ot fun lmo2 => aeL1 (.trunc 32 8) (.imm (4 : BitVec 32)) fun f4 =>
              aeL1 (.zext 8 32) (.var lmo2) fun b32 => aeL1 (.zext 8 32) (.var f4) fun f32 =>
              aeL2 (.or i32) (.var b32) (.var f32) fun o32 =>
                aeL1 (.trunc 32 8) (.var o32) fun v8 =>
              .store (t := i8) (.var v8) (.var p) (aeSt32 wsort sc (.var ot) (
                aeL2 (.add i32) (.var sc) (.imm (1 : BitVec 32)) fun sc1 =>
                  .jump J11 (.var sc1, ())))
            ) (.jump J11 (.var sc, ()))
          ) (.jump J11 (.var sc, ()))) (.jump J11 (.var sc, ()))
        ) (aeCmp64 .uge (.var w1) (.var wend64) fun hge => .jnz (.var hge)
          (.jump J8 (.var t1, (.var w1, (.var sc, ()))))
          (aeL2 (.add i64) (.var w1) (.imm (1 : BitVec 64)) fun w2 =>
            .jump J10 (.var w2, (.var sc, ()))))
      ) (.jump J8 (.var tki, (.var wi, (.var sc, ())))))
      (.jump J8 (.var tki, (.var wi, (.var sc, ()))))) .nil) fun (J9, ()) =>
  .jump J9 (.var ticks, (.var off64, (.imm (0 : BitVec 32), ())))

@[expose] public noncomputable def aeCinzStepExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur ticks : V i64) (sn lhs not_lhs : V i32) (nlits : V i64) (arity : V i32)
    (tick_lim : V i64) (usz : V i32) (scr base mclr wsort wvec wstk lm : V i64)
    (J6 : L [i64, i64, i32]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i32]]) (fun (_J7, ()) =>
    .cons (fun (gx, (tx, (sx, ()))) => .jump J6 (.var gx, (.var tx, (.var sx, ()))))
    .nil) fun (J7, ()) =>
  aeLd8 lm not_lhs fun b => aeByteAndEq .ne b (2 : BitVec 32) (0 : BitVec 32) fun hb2 =>
  .jnz (.var hb2) (
    aeLdWvec wvec not_lhs false fun off64 => aeLdWvec wvec not_lhs true fun wlen64 =>
    aeL2 (.add i64) (.var off64) (.var wlen64) fun wend64 =>
    .group (sig := [[i64, i64, i32]]) (fun (_J8, ()) =>
      .cons (fun (tkw, (_wp, (seen_n, ()))) =>
        .group (sig := [[i64]]) (fun (_J9, ()) =>
          .cons (fun (gn, ()) => .group (sig := [[i32, i32]]) (fun (J10, ()) =>
            .cons (fun (sw, (sr, ())) => aeCmp32 .ult (.var sr) (.var sn) fun hsr =>
              .jnz (.var hsr) (
                aeLd32 mclr sr fun sl =>
                .group (sig := [[i32]]) (fun (_J11, ()) => .cons (fun (sw', ()) =>
                  aeL2 (.add i32) (.var sr) (.imm (1 : BitVec 32)) fun sr1 =>
                  .jump J10 (.var sw', (.var sr1, ()))) .nil) fun (J11, ()) =>
                aeLd8 lm sl fun lms => aeByteAndEq .ne lms (4 : BitVec 32) (0 : BitVec 32)
                  fun hb4 => .jnz (.var hb4) (
                  aeSt32 mclr sw (.var sl) (aeL2 (.add i32) (.var sw) (.imm (1 : BitVec 32))
                    fun sw1 => .jump J11 (.var sw1, ()))
                ) (aeL1 (.zext 32 64) (.var sl) fun sl64 =>
                  aeL2 (.add i64) (.var lm) (.var sl64) fun p =>
                  aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
                  .store (t := i8) (.var u1) (.var p) (.jump J11 (.var sw, ())))
              ) (.group (sig := [[i32]]) (fun (J11, ()) => .cons (fun (sc, ()) =>
                aeCmp32 .ult (.var sc) (.var seen_n) fun hsc => .jnz (.var hsc) (
                  aeLd32 wsort sc fun sl =>
                  aeL1 (.zext 32 64) (.var sl) fun p_d =>
                    aeL2 (.add i64) (.var lm) (.var p_d) fun p =>
                  aeLd8 lm sl fun lms => aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun m3 =>
                  aeL1 (.zext 8 32) (.var lms) fun b32 => aeL1 (.zext 8 32) (.var m3) fun m32 =>
                  aeL2 (.and i32) (.var b32) (.var m32) fun a32 =>
                    aeL1 (.trunc 32 8) (.var a32) fun v8 =>
                  .store (t := i8) (.var v8) (.var p) (
                    aeL2 (.add i32) (.var sc) (.imm (1 : BitVec 32)) fun sc1 =>
                      .jump J11 (.var sc1, ()))
                ) (.jump J7 (.var gn, (.var tkw, (.var sw, ()))))) .nil) fun (J11, ()) =>
                .jump J11 (.imm (0 : BitVec 32), ()))
            ) .nil) fun (J10, ()) =>
              .jump J10 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ()))) .nil) fun (J9, ()) =>
        aeCmp32 .eq (.var seen_n) (.var arity) fun heq => .jnz (.var heq)
          (aeEmitGateExpr g_cur lhs arity usz scr base J9) (.jump J9 (.var g_cur, ())))
      .nil) fun (J8, ()) =>
    aeCinzScanKExpr ticks off64 wend64 tick_lim nlits not_lhs wstk lm wsort J8
  ) (.jump J7 (.var g_cur, (.var ticks, (.var sn, ()))))

private abbrev aeScanKOuterInv (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (usz isel : Nat)
    (lhs : BitVec 32) (tmp mclr scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (wend64 widx : BitVec 64) (seen_nc : BitVec 32) (mw : Mem 64) : Prop :=
  widx.toNat ≤ wend64.toNat ∧
  aeSliceOk F_cur h alen ar vs.watch_stk lhs widx wend64 ∧
  ∃ lmw wsortw, aeScanKInv hp F_cur h vs usz isel lhs tmp mclr scr R seen_nc lmw wsortw mw

private abbrev aeSurvLoopInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (usz sn seen_n : Nat) (tmp wsortw scr3 : List (BitVec 32)) (R : Mem 64 → Prop)
    (sw sr : BitVec 32) (mk : Mem 64) : Prop :=
  sr.toNat ≤ sn ∧ sw.toNat ≤ sr.toNat ∧
  ∃ lmf mclrf, lmf.length = 2 * h.max_vars.toNat ∧ mclrf.length = h.max_vars.toNat ∧
    aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmf ∧
    (∀ k, k < usz → (lmf[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
    (∀ l, l < 2 * h.max_vars.toNat → (lmf[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
    aeSurvOk vs.work_stk2 mclrf usz sw.toNat ∧
    (∀ r, sr.toNat ≤ r → r < sn → ∃ k, k < usz ∧
      (mclrf[r]?.getD 0#32).toNat = litNeg (vs.work_stk2[k]?.getD 0#32).toNat) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclrf wsortw scr3 lmf ⋆ R) mk

private abbrev aeSeenClrInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (usz _sw seen_n : Nat) (tmp mclrf wsortw scr3 : List (BitVec 32)) (R : Mem 64 → Prop)
    (sc : BitVec 32) (mc : Mem 64) : Prop :=
  sc.toNat ≤ seen_n ∧
  ∃ lmc, lmc.length = 2 * h.max_vars.toNat ∧ aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmc ∧
    (∀ k, k < usz → (lmc[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
    (∀ l, l < 2 * h.max_vars.toNat → (lmc[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sc.toNat ≤ r ∧ r < seen_n ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclrf wsortw scr3 lmc ⋆ R) mc

private theorem ae_cinz_scan_k_wp {Γ : Env} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {alen : Nat} {ar : List (BitVec 32)} {vs : ArrVals} {usz : BitVec 32}
    {tick_lim ticks off64 wend64 nlits : BitVec 64} {not_lhs lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)} {R : Mem 64 → Prop}
    {mi : Mem 64} {J8 : Cont [i64, i64, i32]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (husz_u31 : usz.toNat < 2 ^ 31) (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i, i < usz.toNat → (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hnl_eq_def : not_lhs = lhs ^^^ 1#32)
    (_hnl_lt : not_lhs.toNat < 2 * h.cur_vars.toNat)
    (hoff_nat : off64.toNat = watchOff vs.watch_vec not_lhs.toNat)
    (hwend_nat : wend64.toNat = watchOff vs.watch_vec not_lhs.toNat +
      watchSize vs.watch_vec not_lhs.toNat)
    (hwend_bd : wend64.toNat ≤ h.wcap.toNat)
    (hslice_init : aeSliceOk F_cur h alen ar vs.watch_stk not_lhs off64 wend64)
    (hnlits_eq : nlits.toNat = 2 * h.cur_vars.toNat)
    (hlmi : lmi.length = 2 * h.max_vars.toNat) (hwsi : wsorti.length = 2 * h.max_vars.toNat)
    (hbi : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lmi)
    (hmi : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi)
    (hJ8 : ∀ tkw wp0 seen_n mw, seen_n.toNat ≤ usz.toNat - 1 →
      (∃ lmw wsortw,
        aeScanKInv hp F_cur h vs usz.toNat isel not_lhs tmpi mclri scri R seen_n lmw wsortw mw) →
      wp Γ Q X (.jump J8 (.var tkw, (.var wp0, (.var seen_n, ())))) mw) :
    wp Γ Q X (aeCinzScanKExpr (V := Val) (L := Cont) ticks off64 wend64 tick_lim nlits
      not_lhs h.watch_stk h.lit_mark h.wsort J8) mi := by
  have hmxs := hwb.max_vars_lt
  have hwc := hwb.wcap_lt
  unfold dimacsBound at hmxs hwc
  have hcv_le := hwb.cur_vars_le
  have hwsl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  dsimp only [aeCinzScanKExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeSt32, aeLd8, aeByteAndEq]
  refine wp_loop_inv (ts := [i64, i64, i32])
    (fun (tkw, w_idx, seen_nc, ()) mw => off64.toNat ≤ w_idx.toNat ∧
      aeScanKOuterInv hp F_cur h alen ar vs usz.toNat isel not_lhs tmpi mclri scri R
        wend64 w_idx seen_nc mw)
    (fun (_, w_idx, _, ()) _ => wend64.toNat - w_idx.toNat) ?_ ?_
  · intro L0 hL0
    sym =>
      fsteps
      ftactic =>
        have hinit := ae_scan_init_mask_ok (F_cur := F_cur) (isel := isel) 4#8
          aeSeenGood (fun _ _ => rfl) hws2_lt hcv_le hbi.2.2 not_lhs
        exact ⟨Nat.le_refl _, by rw [hoff_nat, hwend_nat]; omega, hslice_init, lmi,
          wsorti, hlmi, hwsi, hbi.1, hbi.2.1,
          fun l hl hne => absurd (hbi.2.2 l hl) hne,
          fun _ h => absurd h (Nat.not_lt_zero _), hinit.1, hinit.2, hmi⟩
  · rintro _ ⟨tkw, w_idx, seen_nc, ⟨⟩⟩ mw ⟨hw_ge, hw_le, hslice, lmw, wsortw, hlmw,
        hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩ ihw
    rw [Blocks.get_here]
    have hsn_le_w : seen_nc.toNat ≤ usz.toNat - 1 := by
      have hle := ae_countP_le_excl usz.toNat isel (aeSeenGood lmw vs.work_stk2)
      simp [hisel_lt] at hle; rw [hcntw]; exact hle
    have hw_exit : wp Γ Q X (.jump J8 (.var tkw, (.var w_idx, (.var seen_nc, ())))) mw :=
      hJ8 tkw w_idx seen_nc mw hsn_le_w
        ⟨lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩
    rw [ae_mem_eq_scan] at hmw
    unfold ae_scan_mem at hmw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hw_lt : w_idx.toNat < wend64.toNat := by assumption
          have hrem_pos : 0 < wend64.toNat - w_idx.toNat := by omega
          obtain ⟨w0, hw0_some, hw0_cases⟩ := cg_slice_pop_step hslice hrem_pos
          have hw_wstk : w_idx.toNat < vs.watch_stk.length := by omega
          have hw0_eq : vs.watch_stk[w_idx.toNat]'hw_wstk = w0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hw0_some)
          have hidx_4 : (w_idx * 4#64).toNat / 4 = w_idx.toNat := by bv_alg
          have hidx_4' : w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = w_idx.toNat := by omega
          have hw_wstk4 :
              w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.watch_stk.length := by omega
          let ot_load := vs.watch_stk[w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hw_wstk4
          have hw0_4 : ot_load = w0 := by
            rw [← hw0_eq]; exact aeListGetElemCongr hidx_4' hw_wstk4 hw_wstk
          refine wp_join_group (ts := [i64, i32]) (fun (w_nx, sn_nx, ()) mv =>
              w_idx.toNat < w_nx.toNat ∧ aeScanKOuterInv hp F_cur h alen ar vs usz.toNat
                isel not_lhs tmpi mclri scri R wend64 w_nx sn_nx mv) ?_ ?_
          · rintro _ ⟨w_nx, sn_nx, ⟨⟩⟩ mv ⟨hwn_gt, hwn_le, hsn, lmv, wsortv, hlmv, hwsv,
                hmkv, hb0v, hb4v, hsvv, hcntv, hentv, hmv⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => omega
              · ftactic =>
                  exact ⟨Nat.le_trans hw_ge (Nat.le_of_lt hwn_gt), hwn_le, hsn, lmv,
                    wsortv, hlmv, hwsv, hmkv, hb0v, hb4v, hsvv, hcntv, hentv, hmv⟩
          · intro Jv hJv
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                    rw [← hw0_4]; intro h0; exact absurd h0 (by assumption)
                  rcases hw0_cases with ⟨_, hent_bin, hslice_nx⟩ | ⟨hzero, _⟩
                  · have hwi1 : (w_idx + 1#64).toNat = w_idx.toNat + 1 := by bv_alg
                    have hst := ae_watch_step Nat.zero_lt_one hwi1 (by omega) hslice_nx
                    refine wp_join_group (ts := [i32]) (fun (mc_nx, ()) mm =>
                        ∃ lmv wsortv, aeScanKInv hp F_cur h vs usz.toNat isel not_lhs tmpi
                          mclri scri R mc_nx lmv wsortv mm) ?_ ?_
                    · rintro _ ⟨mc_nx, ⟨⟩⟩ mm ⟨lmv, wsortv, h⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps
                        ftactic => exact ⟨hst.1, hst.2.1, hst.2.2, lmv, wsortv, h⟩
                    · intro Jm hJm
                      have hstay_m : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsortw scri
                          lmw ⋆ R) mw := by
                        rw [ae_mem_eq_scan]; unfold ae_scan_mem
                        simpa only [sep_assoc] using hmw
                      have hstay : Jm (seen_nc, ()) mw := hJm (seen_nc, ()) mw
                        ⟨lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hstay_m⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i _ pk1_h _ _ m_pk _ pk2_h _ hm_pk
                            let other := ot_load &&& 2147483647#32
                            have hot_eq_w : other = w0 &&& 2147483647#32 := by
                              dsimp only [other]; rw [hw0_4]
                            have hot_lt_cv : other.toNat < 2 * h.cur_vars.toNat := by
                              have h1 : other.toNat % 2 ^ 64 < nlits.toNat := by assumption
                              rw [Nat.mod_eq_of_lt (Nat.lt_trans other.isLt
                                (by decide : 2 ^ 32 < 2 ^ 64)), hnlits_eq] at h1
                              exact h1
                            have hot_lt : other.toNat < 2 * h.max_vars.toNat := by omega
                            have hot_ne : other ≠ not_lhs := by assumption
                            have hot_lm : other.toNat < lmw.length := by rw [hlmw]; exact hot_lt
                            have hmk5 : BitVec.setWidth 32 (lmw[other.toNat]'hot_lm) &&&
                                5#32 = 1#32 := by assumption
                            have hnl_eq : not_lhs = (vs.work_stk2[isel]?.getD 0#32) ^^^ 1#32 := by
                              rw [hnl_eq_def, hlhs_ws, List.getElem?_eq_getElem hisel_cv,
                                Option.getD_some]
                            rw [pk1_h, pk2_h] at hm_pk
                            have hot_swap : vs.watch_stk[(w_idx * 4#64).toNat / 4]'
                                  (by rw [hidx_4]; exact hw_wstk) &&& 2147483647#32 = other := by
                              dsimp only [other, ot_load]
                              rw [aeListGetElemCongr (show (w_idx * 4#64).toNat / 4 =
                                  w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 by bv_alg)
                                (by rw [hidx_4]; exact hw_wstk) hw_wstk4]
                            have hv8_eq : BitVec.setWidth 8
                                (BitVec.setWidth 32 (lmw[other.toNat]'hot_lm) ||| 4#32) =
                                lmw[other.toNat]'hot_lm ||| 4#8 := by
                              ext i _; simp
                            have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri
                                (wsortw.set seen_nc.toNat other) scri (lmw.set
                                  other.toNat (lmw[other.toNat]'hot_lm ||| 4#8)) ⋆ R) m_pk := by
                              rw [ae_mem_eq_scan]; unfold ae_scan_mem
                              simpa only [sep_assoc, hot_swap, hv8_eq, BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                                  (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                            have hent_bin' : (cnfOfClauses F_cur).EntailsClause
                                (cnfClause [not_lhs.toNat, other.toNat]) := by
                              rwa [hot_eq_w]
                            have hst_m := ae_scank_step_ok hisel_lt hws2_nd hlmw hwsw
                              hmkw hb0w hb4w hsw hcntw hnl_eq husz_u31 (by omega)
                              hot_lt hot_ne hot_lm hmk5 hent_bin' hentw hm_pk'
                            exact hJm (seen_nc + 1#32, ()) m_pk ⟨_, _, hst_m.2⟩
                        · ftactic => exact hstay
                        · ftactic => exact hstay
                        · ftactic => exact hstay
                  · exact absurd hzero hbin
              · ftactic =>
                  have hnb : (w0 &&& 0x80000000#32) = 0#32 := by
                    rw [← hw0_4]; exact by assumption
                  rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, _, _, _, _, _⟩
                  · exact absurd hnb hne0
                  · exfalso
                    have hge : wend64.toNat ≤ (w_idx.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 := hc
                    rw [show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)] at hge
                    omega
              · ftactic =>
                  have hnb : (w0 &&& 0x80000000#32) = 0#32 := by
                    rw [← hw0_4]; exact by assumption
                  rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, _, _, _, _, hslice_nx⟩
                  · exact absurd hnb hne0
                  · have hw2 : (w_idx + 1#64 + 1#64).toNat = w_idx.toNat + 2 := by bv_alg
                    have hst := ae_watch_step (by decide) hw2 (by omega) hslice_nx
                    have hmw' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsortw scri lmw ⋆ R)
                        mw := by
                      rw [ae_mem_eq_scan]; unfold ae_scan_mem
                      simpa only [sep_assoc] using hmw
                    exact ⟨hst.1, hst.2.1, hst.2.2, lmw, wsortw, hlmw, hwsw, hmkw, hb0w,
                      hb4w, hsw, hcntw, hentw, hmw'⟩
      · ftactic => exact hw_exit
      · ftactic => exact hw_exit

public theorem ae_cinz_step_wp {Γ : Env} {maxA : Nat} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {alen : Nat} {ar : List (BitVec 32)} {vs : ArrVals} {usz : BitVec 32}
    {g_len g_cap tick_lim g_cur ticks : BitVec 64} {sn lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)} {R : Mem 64 → Prop}
    {mi : Mem 64} {J6 : Cont [i64, i64, i32]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (_hg_le : g_len.toNat ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i, i < usz.toNat → (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_c2 : g_cur.toNat ≤ g_cap.toNat)
    (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hsn_le : sn.toNat ≤ usz.toNat - 1) (_hti : tmpi.length = h.max_vars.toNat)
    (hlmi : lmi.length = 2 * h.max_vars.toNat) (hmci : mclri.length = h.max_vars.toNat)
    (hwsi : wsorti.length = 2 * h.max_vars.toNat) (hscri : scri.length = h.scratch_cap.toNat)
    (hprei : ∀ idx, idx < g_len.toNat → scri[idx]? = vs.scratch_buf[idx]?)
    (hhii : ∀ idx, g_cap.toNat ≤ idx → scri[idx]? = vs.scratch_buf[idx]?)
    (hseqi : CongGateSeqOk maxA F_cur h.cur_vars.toNat scri g_cur.toNat 0)
    (hbi : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lmi)
    (hsurvi : aeSurvOk vs.work_stk2 mclri usz.toNat sn.toNat)
    (hmi : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi)
    (hJ6 : ∀ g_nx tk_nx sn_nx mn,
      aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R g_nx sn_nx mn →
      wp Γ Q X (.jump J6 (.var g_nx, (.var tk_nx, (.var sn_nx, ())))) mn) :
    wp Γ Q X (aeCinzStepExpr (V := Val) (L := Cont) g_cur ticks sn lhs (lhs ^^^ 1#32)
      (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64) (usz - 1#32) tick_lim usz
      h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec h.watch_stk h.lit_mark J6) mi := by
  have hmxs := hwb.max_vars_lt
  have hwc := hwb.wcap_lt
  have hscr_lt := hcb.scratch_cap_lt
  unfold dimacsBound at hmxs hwc hscr_lt
  have hcv_le := hwb.cur_vars_le
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have husz_u31 : usz.toNat < 2 ^ 31 := by have : congAndArityMax = 1000000 := rfl; omega
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * h.cur_vars.toNat := ae_not_lt hlhs_lt
  have hnl_lm : not_lhs.toNat < lmi.length := by rw [hlmi]; omega
  have hnl_i0 : ((not_lhs.setWidth 64) <<< 1#64).toNat = 2 * not_lhs.toNat := by
    change ((not_lhs.setWidth 64) <<< (1 : Nat)).toNat = 2 * not_lhs.toNat
    rw [ae_bv64_shl1_nat_eq (by rw [ae_bv32_zext64_toNat]; omega),
      ae_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnl_i1 : (((not_lhs.setWidth 64) <<< 1#64) + 1#64).toNat = 2 * not_lhs.toNat + 1 := by
    rw [BitVec.toNat_add, hnl_i0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hnl_w0 : ((not_lhs.setWidth 64) <<< 1#64).toNat < vs.watch_vec.length := by
    rw [hnl_i0, hwvl]; omega
  have hnl_w1 : (((not_lhs.setWidth 64) <<< 1#64) + 1#64).toNat < vs.watch_vec.length := by
    rw [hnl_i1, hwvl]; omega
  obtain ⟨hw_ub, hw_sl⟩ := ae_mode_slices hwb hwt hnl_lt
  let off64 := BitVec.setWidth 64
    (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64).toNat]'hnl_w0)
  let wend64 := off64 + BitVec.setWidth 64
    (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)
  have hoff_nat : off64.toNat = watchOff vs.watch_vec not_lhs.toNat :=
    ae_wvec_off hnl_i0 hnl_w0
  have hadd_nat : (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64).toNat]'hnl_w0).toNat +
      (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1).toNat =
      watchOff vs.watch_vec not_lhs.toNat + watchSize vs.watch_vec not_lhs.toNat :=
    ae_wvec_add_toNat hnl_i0 hnl_i1 hnl_w0 hnl_w1
  have hwend_nat : wend64.toNat = watchOff vs.watch_vec not_lhs.toNat +
      watchSize vs.watch_vec not_lhs.toNat := by
    have hlo : off64.toNat + (BitVec.setWidth 64
        (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)).toNat =
        watchOff vs.watch_vec not_lhs.toNat + watchSize vs.watch_vec not_lhs.toNat := by
      dsimp only [off64]; rw [ae_bv32_zext64_toNat, ae_bv32_zext64_toNat, hadd_nat]
    dsimp only [wend64]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact hlo
  have hwend_bd : wend64.toNat ≤ h.wcap.toNat := by rw [hwend_nat]; exact hw_ub
  have hslice_init : aeSliceOk F_cur h alen ar vs.watch_stk not_lhs off64 wend64 := by
    simpa only [aeSliceOk, hoff_nat, hwend_nat, Nat.add_sub_cancel_left] using hw_sl
  have hnlits_eq : (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64).toNat = 2 * h.cur_vars.toNat := by
    have hc64 : (BitVec.ofNat 64 h.cur_vars.toNat).toNat = h.cur_vars.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
    rw [ae_bv64_shl1_nat_eq (by rw [hc64]; omega), hc64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only [aeCinzStepExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32, aeLd32Idx, aeSt32, aeLd8,
    aeLdWvec, aeByteAndEq]
  refine wp_join_group (ts := [i64, i64, i32]) (fun (g_nx, tk_nx, sn_nx, ()) mn =>
      aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R g_nx sn_nx mn) ?_ ?_
  · rintro _ ⟨g_nx, tk_nx, sn_nx, ⟨⟩⟩ mn hinv
    rw [Blocks.get_here]
    exact hJ6 g_nx tk_nx sn_nx mn hinv
  · intro J7 hJ7
    rw [ae_mem_eq_scan] at hmi
    unfold ae_scan_mem at hmi
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmi' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi := by
            rw [ae_mem_eq_scan]; unfold ae_scan_mem; simpa only [sep_assoc] using hmi
          refine wp_join_group (ts := [i64, i64, i32]) (fun (tkw, _wp, seen_n, ()) mw =>
              seen_n.toNat ≤ usz.toNat - 1 ∧ ∃ lmw wsortw,
                aeScanKInv hp F_cur h vs usz.toNat isel not_lhs tmpi mclri scri R seen_n lmw
                  wsortw mw) ?_ ?_
          · rintro _ ⟨tkw, _, seen_n, ⟨⟩⟩ mw ⟨hsnw_le, lmw, wsortw, hlwm, hws_w, hmkw, hb0w,
                hb4w, hseen_ok, hcntw, hentw, hmw⟩
            rw [Blocks.get_here]
            dsimp only
            refine wp_join_group (ts := [i64]) (fun (g_nx, ()) mg =>
                aeEmitPost maxA hp F_cur h vs g_len g_cap tmpi lmw mclri wsortw R g_nx mg) ?_ ?_
            · rintro _ ⟨g_nx, ⟨⟩⟩ mg ⟨hgna, hgnb, scr3, hscr3, hpre3, hhi3, hseq3, hmg⟩
              rw [Blocks.get_here]
              dsimp only
              refine wp_loop_inv (ts := [i32, i32]) (fun (sw, sr, ()) mk =>
                  aeSurvLoopInv hp h vs usz.toNat sn.toNat seen_n.toNat tmpi wsortw scr3 R sw sr mk)
                (fun (_, sr, ()) _ => sn.toNat - sr.toNat) ?_ ?_
              · intro Jf hJf
                sym =>
                  fsteps
                  ftactic =>
                    exact ⟨Nat.zero_le _, Nat.zero_le _, lmw, mclri, hlwm, hmci, hmkw, hb0w,
                      hb4w, fun _ h => absurd h (Nat.not_lt_zero _),
                      fun _ _ hr => hsurvi _ hr, hmg⟩
              · rintro _ ⟨sw, sr, ⟨⟩⟩ mk ⟨hsr_le, hsw_le, lmf, mclrf, hlmf, hmcf, hmkf,
                    hb0f, hb4f, hsvf, htailf, hmkf_m⟩ ihf
                rw [Blocks.get_here]
                rw [ae_mem_eq_scan] at hmkf_m
                unfold ae_scan_mem at hmkf_m
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hsr_lt : sr.toNat < sn.toNat := by assumption
                      obtain ⟨hsl_ok, htail_nx, hsv_nx⟩ :=
                        ae_surv_step hsr_lt hsw_le (by omega) hmcf hsvf htailf
                      have hsr_mc : sr.toNat < mclrf.length := by rw [hmcf]; omega
                      have hsl_lm : (mclrf[sr.toNat]'hsr_mc).toNat < lmf.length := by
                        rcases hsl_ok with ⟨k, hk, hsk⟩
                        have := ae_not_lt (hws2_lt k hk)
                        rw [cg_bv32_xor1_eq_litNeg] at this
                        rw [hsk, hlmf]; omega
                      have hsr1 : (sr + 1 : BitVec 32).toNat = sr.toNat + 1 := by bv_alg
                      refine wp_join_group (ts := [i32]) (fun (sw', ()) mk' =>
                          sw'.toNat ≤ sr.toNat + 1 ∧ ∃ lmf' mclrf',
                            lmf'.length = 2 * h.max_vars.toNat ∧
                            mclrf'.length = h.max_vars.toNat ∧
                            aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat lmf' ∧
                            (∀ k, k < usz.toNat → (lmf'[litNeg (vs.work_stk2[k]?.getD
                              0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
                            (∀ l, l < 2 * h.max_vars.toNat → (lmf'[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
                              ∃ r, r < seen_n.toNat ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
                            aeSurvOk vs.work_stk2 mclrf' usz.toNat sw'.toNat ∧
                            (∀ r, sr.toNat + 1 ≤ r → r < sn.toNat → ∃ k, k < usz.toNat ∧
                              (mclrf'[r]?.getD 0#32).toNat =
                                litNeg (vs.work_stk2[k]?.getD 0#32).toNat) ∧
                            (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrf' wsortw scr3 lmf' ⋆ R) mk')
                        ?_ ?_
                      · rintro _ ⟨sw', ⟨⟩⟩ mk' ⟨hsw', lmf', mclrf', h1, h2, h3, h4, h5, h6, h7, h8⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hsr1]; omega
                          · ftactic =>
                              exact ⟨by rw [hsr1]; omega, by rw [hsr1]; exact hsw', lmf', mclrf',
                                h1, h2, h3, h4, h5, h6, by rw [hsr1]; exact h7, h8⟩
                      · intro Js hJs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i m_pk pk1 pk1_h _ hm_pk
                              have hsw_mc : sw.toNat < mclrf.length := by rw [hmcf]; omega
                              have hsw1 : (sw + 1 : BitVec 32).toNat = sw.toNat + 1 := by bv_alg
                              let sl := mclrf[sr.toNat]'hsr_mc
                              let mclrf' := mclrf.set sw.toNat sl
                              rw [pk1_h] at hm_pk
                              have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrf' wsortw scr3
                                  lmf ⋆ R) m_pk := by
                                rw [ae_mem_eq_scan]; unfold ae_scan_mem
                                simpa only [sep_assoc, mclrf', sl, BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans sw.isLt
                                    (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                              exact ⟨by rw [hsw1]; exact Nat.succ_le_succ hsw_le, lmf, mclrf',
                                hlmf, by simp [mclrf', hmcf], hmkf, hb0f, hb4f,
                                by simpa only [mclrf', hsw1] using hsv_nx,
                                fun r hr1 hr2 => by
                                  simpa only [mclrf'] using htail_nx r hr1 hr2,
                                hm_pk'⟩
                          · ftactic =>
                              rename_i m_pk _ pk1_h _ hm_pk
                              let sl := mclrf[sr.toNat]'hsr_mc
                              have hnot4 : (lmf[sl.toNat]'hsl_lm &&& 4#8) = 0#8 := by
                                apply BitVec.eq_of_toNat_eq
                                have hm32 : (lmf[sl.toNat]'hsl_lm).toNat < 2 ^ 32 :=
                                  Nat.lt_trans (BitVec.isLt _) (by decide)
                                have hc0 : (BitVec.setWidth 32 (lmf[sl.toNat]'hsl_lm) &&&
                                    BitVec.setWidth 32 (4#8)) = 0#32 := by assumption
                                have hc0n := congrArg BitVec.toNat hc0
                                simp only [BitVec.toNat_and, BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt hm32] at hc0n
                                change (lmf[sl.toNat]'hsl_lm).toNat &&& (4#8).toNat = 0
                                rwa [show (4#8).toNat % 2 ^ 32 = (4#8).toNat from rfl] at hc0n
                              obtain ⟨hmkf', hb0f', hb4f'⟩ := ae_surv_else_ok hlmf hmkf hb0f hb4f
                                (by simpa only [sl] using hsl_ok) hsl_lm hnot4
                              let lmf' := lmf.set sl.toNat 1#8
                              rw [pk1_h] at hm_pk
                              have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrf wsortw scr3
                                  lmf' ⋆ R) m_pk := by
                                rw [ae_mem_eq_scan]; unfold ae_scan_mem
                                simpa only [sep_assoc, BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                                    (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                              exact ⟨Nat.le_trans hsw_le (Nat.le_succ _), lmf',
                                mclrf, by simp [lmf', hlmf], hmcf, hmkf', hb0f', hb4f', hsvf,
                                fun r hr1 hr2 => htailf r (by omega) hr2, hm_pk'⟩
                  · ftactic =>
                      have hsr_eq : sr.toNat = sn.toNat := by omega
                      have hsw_le' : sw.toNat ≤ usz.toNat - 1 := by omega
                      have hmkf_m' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrf wsortw scr3 lmf ⋆ R)
                          mk := by
                        rw [ae_mem_eq_scan]; unfold ae_scan_mem; simpa only [sep_assoc] using hmkf_m
                      refine wp_loop_inv (ts := [i32]) (fun (sc, ()) mc =>
                          aeSeenClrInv hp h vs usz.toNat sw.toNat seen_n.toNat tmpi mclrf wsortw
                            scr3 R sc mc)
                        (fun (sc, ()) _ => seen_n.toNat - sc.toNat) ?_ ?_
                      · intro Js hJs
                        sym =>
                          fsteps
                          ftactic =>
                            exact ⟨Nat.zero_le _, lmf, hlmf, hmkf, hb0f, fun l hl hne => by
                              rcases hb4f l hl hne with ⟨r, hr, hgr⟩
                              exact ⟨r, Nat.zero_le _, hr, hgr⟩, hmkf_m'⟩
                      · rintro _ ⟨sc, ⟨⟩⟩ mc ⟨hsc_le, lmc, hlmc, hmkc, hb0c, hb4c, hmc⟩ ihs
                        rw [Blocks.get_here]
                        rw [ae_mem_eq_scan] at hmc
                        unfold ae_scan_mem at hmc
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsc_lt : sc.toNat < seen_n.toNat := by assumption
                              have hsc_ws : sc.toNat < wsortw.length := by rw [hws_w]; omega
                              have hsl_seen := hseen_ok sc.toNat hsc_lt
                              rw [List.getElem?_eq_getElem hsc_ws, Option.getD_some] at hsl_seen
                              have hsl_lm : (wsortw[sc.toNat]'hsc_ws).toNat < lmc.length := by
                                rcases hsl_seen with ⟨k, hk, hsk⟩
                                have := ae_not_lt (hws2_lt k hk)
                                rw [cg_bv32_xor1_eq_litNeg] at this
                                rw [hsk, hlmc]; omega
                              have hsc1 : (sc + 1 : BitVec 32).toNat = sc.toNat + 1 := by bv_alg
                              obtain ⟨hmkc', hb0c', hb4c'⟩ := ae_seen_clr_step hlmc hmkc hb0c
                                hb4c hsl_seen hsl_lm (by
                                  rw [List.getElem?_eq_getElem hsc_ws, Option.getD_some])
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hsc1]; omega
                                · ftactic =>
                                    rename_i m_pk pk1 pk1_h _ hm_pk
                                    rw [pk1_h] at hm_pk
                                    let lmc' := lmc.set (wsortw[sc.toNat]'hsc_ws).toNat
                                      (lmc[(wsortw[sc.toNat]'hsc_ws).toNat]'hsl_lm &&& 3#8)
                                    have hv8_eq : ∀ x : BitVec 8,
                                        BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 3#32) =
                                        x &&& 3#8 := fun x => by ext i _; simp
                                    have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrf wsortw
                                        scr3 lmc' ⋆ R) m_pk := by
                                      rw [ae_mem_eq_scan]; unfold ae_scan_mem
                                      simpa only [sep_assoc, lmc', hv8_eq, BitVec.toNat_setWidth,
                                        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                                          (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                                    exact ⟨by rw [hsc1]; omega, lmc', by simp [lmc', hlmc], hmkc',
                                      hb0c', by rw [hsc1]; exact hb4c', hm_pk'⟩
                          · ftactic =>
                              have hsc_eq : sc.toNat = seen_n.toNat := by omega
                              have hb4_all : ∀ l, l < 2 * h.max_vars.toNat →
                                  (lmc[l]?.getD 0#8 &&& 4#8) = 0#8 := fun l hl => by
                                refine Classical.byContradiction fun hne => ?_
                                rcases hb4c l hl hne with ⟨r, hr1, hr2, _⟩; omega
                              have hmc' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrf wsortw scr3 lmc ⋆
                                  R) mc := by
                                rw [ae_mem_eq_scan]; unfold ae_scan_mem
                                simpa only [sep_assoc] using hmc
                              exact ⟨hgna, hgnb, hsw_le', lmc, mclrf,
                                wsortw, scr3, hlmc, hmcf, hws_w, hscr3, hpre3, hhi3, hseq3,
                                ⟨hmkc, hb0c, hb4_all⟩, hsvf, hmc'⟩
            · intro Jg hJg
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsn_eq : seen_n.toNat = usz.toNat - 1 := by bv_alg
                    rw [hsn_eq] at hcntw
                    have hnl_nat : not_lhs.toNat =
                        litNeg (vs.work_stk2[isel]?.getD 0#32).toNat := by
                      dsimp only [not_lhs]
                      rw [hlhs_ws, cg_bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hisel_cv,
                        Option.getD_some]
                    have hall_m2 := ae_all_good_m2 hisel_lt aeSeenGood hnl_nat hcntw hentw
                    exact ae_emit_gate_wp hwb hcb hlen husz3 hmaxA husz_maxA husz_cv hg_c1 hg_room
                      hg_cap hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws hent hall_m2 hscri hprei hhii
                      hseqi hmw (fun g_nx mn hpost => hJg (g_nx, ()) mn hpost)
                · ftactic =>
                    exact ⟨hg_c1, hg_c2, scri, hscri, hprei, hhii, hseqi, hmw⟩
          · intro Jw hJw
            have hidx_s0 : (not_lhs.setWidth 64 <<< 1 * 4#64).toNat / 4 = 2 * not_lhs.toNat := by
              rw [← hnl_i0]; bv_alg
            have hidx_s1 :
                ((not_lhs.setWidth 64 <<< 1 + 1#64) * 4#64).toNat / 4 =
                2 * not_lhs.toNat + 1 := by
              have : (not_lhs.setWidth 64 <<< 1 + 1#64).toNat = 2 * not_lhs.toNat + 1 := hnl_i1
              bv_alg
            have hw_s0 : (not_lhs.setWidth 64 <<< 1 * 4#64).toNat / 4 < vs.watch_vec.length := by
              rw [hidx_s0, hwvl]; omega
            have hw_s1 : ((not_lhs.setWidth 64 <<< 1 + 1#64) * 4#64).toNat / 4 <
                vs.watch_vec.length := by
              rw [hidx_s1, hwvl]; omega
            have hoff_s_eq : BitVec.setWidth 64
                (vs.watch_vec[(not_lhs.setWidth 64 <<< 1 * 4#64).toNat / 4]'hw_s0) = off64 := by
              dsimp only [off64]; congr 1
              exact aeListGetElemCongr (by rw [hidx_s0, hnl_i0]) hw_s0 hnl_w0
            have hwend_s_eq : BitVec.setWidth 64
                  (vs.watch_vec[(not_lhs.setWidth 64 <<< 1 * 4#64).toNat / 4]'hw_s0) +
                BitVec.setWidth 64 (vs.watch_vec[((not_lhs.setWidth 64 <<< 1 + 1#64) *
                  4#64).toNat / 4]'hw_s1) = wend64 := by
              dsimp only [wend64]; rw [hoff_s_eq]; congr 2
              exact aeListGetElemCongr (by rw [hidx_s1, hnl_i1]) hw_s1 hnl_w1
            dsimp only
            rw [hwend_s_eq, hoff_s_eq]
            exact ae_cinz_scan_k_wp hwb hlen husz_u31 husz_cv hws2_nd hws2_lt hisel_lt
              hisel_cv hlhs_ws rfl hnl_lt hoff_nat hwend_nat hwend_bd hslice_init hnlits_eq hlmi
              hwsi hbi hmi' (fun tkw wp0 seen_n mw hsn_le hinv =>
                hJw (tkw, wp0, seen_n, ()) mw ⟨hsn_le, hinv⟩)
      · ftactic =>
          have hmi' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi := by
            rw [ae_mem_eq_scan]; unfold ae_scan_mem; simpa only [sep_assoc] using hmi
          exact ⟨hg_c1, hg_c2, hsn_le, lmi, mclri, wsorti, scri,
            hlmi, hmci, hwsi, hscri, hprei, hhii, hseqi, hbi, hsurvi, hmi'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
