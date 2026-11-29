/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Congruence.WpExtractFid
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence AND-Clause Feature-ID WP Entry (`WpExtractFidA`)

Canonical `Func.wp` proof for `kissat_congruence_extract_and_clause`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence

open Std.Sat
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open Kraken.Bedrock2.Test

open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.Congruence.CongTactics

local macro "ae_u" : tactic =>
  `(tactic| (
    (try dsimp only [aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd32, aeSt32, aeSt32Idx,
      aeLd8, aeLdWvec, aeByteAndEq, aeEmitGateExpr]);
    (try dsimp only [aeMem] at *)))

local macro "ae_straight" : tactic => `(tactic| (ae_u; c0_hstraight!))
local macro "ae_steps_ng" : tactic => `(tactic| (ae_u; c0_hsteps_nogrp))
local macro "ae_split" : tactic => `(tactic| (ae_u; c0_hsplit))

private theorem ae_phase1_step_wp {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {usz ncand mi : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64} {J1 : Cont [i32, i32]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hdense : FullDenseInvW c F0 F_cur s) (husz_cv : usz.toNat ≤ s.core.cur_vars)
    (hws2_lt : ∀ i < usz.toNat, (s.scratch.work_stk2[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hinv : aePhase1Inv c s usz R mi ncand m1) (hm_lt : mi.toNat < usz.toNat)
    (ih1 : ∀ ncand' mi' m', usz.toNat - mi'.toNat < usz.toNat - mi.toNat →
      aePhase1Inv c s usz R mi' ncand' m' → J1 (ncand', mi', ()) m') :
    wp Γ Q X
      (aeLd32 c.pWorkStk2 mi fun bm => aeL2 (.xor i32) (.var bm) (.imm (1 : BitVec 32)) fun nbm =>
        aeL1 (.zext 32 64) (.var nbm) fun n64 =>
        aeL2 (.add i64) (.var c.pLitMark) (.var n64) fun p =>
        aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
        .store (t := i8) (.var u1) (.var p) (
          .group (sig := [[i32]]) (fun _J2 => .cons (fun q =>
            aeL2 (.add i32) (.var mi) (.imm (1 : BitVec 32)) fun m1 =>
            .jump J1 (.var q.fst, (.var m1, ()))) .nil) fun J2 =>
          aeLd32 c.pWorkStk1 bm fun deg =>
          aeCmp32 .uge (.var deg) (.var (usz - 1#32)) fun hd => .jnz (.var hd) (
            aeSt32 c.pTmp ncand (.var bm) (
              aeL1 (.zext 32 64) (.var ncand) fun nc64 =>
              aeL2 (.mul i64) (.var nc64) (.imm (4 : BitVec 64)) fun ncoff =>
              aeL2 (.add i64) (.var c.pMinClr) (.var ncoff) fun dp =>
              aeL1 (.zext 32 64) (.var nbm) fun a =>
              aeL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
              aeL2 (.shl i64) (.var a) (.var b) fun sh =>
              aeL2 (.add i64) (.var sh) (.imm (1 : BitVec 64)) fun d =>
              aeLd32Idx c.pWvec d fun d32 =>
              .store (t := i32) (.var d32) (.var dp) (
                aeL2 (.add i32) (.var ncand) (.imm (1 : BitVec 32)) fun nc1 =>
                .jump J2.fst (.var nc1, ())))
          ) (.jump J2.fst (.var ncand, ())))) m1 := by
  obtain ⟨hm_le, hnc_le, tmp1, lm1, mclr1, htl1, hlml1, hmclrl1, hmk1, hpre1, hca1, hm1⟩ := hinv
  have hcl := hdense.1.core_ok; have hsc := hdense.1.scratch_ok
  have hcv_le := hcl.cur_vars_le; have hwvl := hcl.wvec_len
  have hws1l := hsc.work_stk1_len; have hws2l := hsc.work_stk2_len
  have hmaxv := c.hmaxv; unfold dimacsBound at hmaxv
  have hm_ws2 : (mi.setWidth 64).toNat < s.scratch.work_stk2.length := by bv_omega
  have hbm_lt : (s.scratch.work_stk2[mi.toNat]'(by omega)).toNat < 2 * s.core.cur_vars := by
    have q := hws2_lt mi.toNat hm_lt
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at q
  obtain ⟨hnot_lt2, hnot_lt, hnot_eq⟩ := andExtract_not_idx hws2_lt hcv_le hlml1 hm_lt (by omega)
  have hnot_wv := (andExtract_wvec_bds hwvl hcv_le hmaxv hnot_lt2).2
  have hbm_ws1 : ((s.scratch.work_stk2[(mi.setWidth 64).toNat]'hm_ws2).setWidth 64).toNat <
      s.scratch.work_stk1.length := by
    rw [bv_zext32_toNat, hws1l, list_getElem_congr (bv_zext32_toNat mi) hm_ws2 (by omega)]; omega
  have hnot_wv' : (((s.scratch.work_stk2[(mi.setWidth 64).toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<<
      1#64) + 1#64).toNat < s.core.wvec.length := by
    rw [list_getElem_congr (bv_zext32_toNat mi) hm_ws2 (by omega)]; exact hnot_wv
  have ⟨hmk1', hpre1'⟩ := andExtract_phase1_mark hlml1 hmk1 hpre1 hm_lt hnot_eq hnot_lt
  have hm1_n : (mi + 1#32).toNat = mi.toNat + 1 := by bv_omega
  ae_steps_ng
  refine wp_join_group (ts := [i32]) (fun (nc', ()) mn =>
      nc'.toNat ≤ mi.toNat + 1 ∧ ∃ t' c', t'.length = c.max_vars ∧ c'.length = c.max_vars ∧
        aeCandsOk s.scratch.work_stk2 t' usz.toNat nc'.toNat ∧
        aeMem c s t'
          (lm1.set (((s.scratch.work_stk2[(mi.setWidth 64).toNat]'hm_ws2 ^^^ 1#32).setWidth
            64).toNat) 1#8) c' s.scratch.wsort s.scratch.scratch_buf R mn)
    (fun _ ⟨nc', ⟨⟩⟩ mn ⟨hnc', t', c', htl', hmclrl', hca', hmn⟩ => by
      ae_straight; exact ih1 nc' (mi + 1#32) mn (by rw [hm1_n]; omega)
        ⟨by rw [hm1_n]; omega, by rw [hm1_n]; exact hnc', t', _, c', htl', by simp [hlml1],
          hmclrl', hmk1', by rw [hm1_n]; exact hpre1', hca', hmn⟩) ?_
  intro Jn hJn; ae_split
  · have hnc_lt : ncand.toNat < c.max_vars := by omega
    have hnc_tl : (ncand.setWidth 64).toNat < tmp1.length := by rw [bv_zext32_toNat]; omega
    have hnc_mc : (ncand.setWidth 64).toNat < mclr1.length := by rw [bv_zext32_toNat]; omega
    have hnc1 : (ncand + 1#32).toNat = ncand.toNat + 1 := by bv_omega
    clear hc; ae_straight
    refine hJn (ncand + 1#32, ()) m ⟨by rw [hnc1]; omega,
      tmp1.set ncand.toNat (s.scratch.work_stk2[(mi.setWidth 64).toNat]'hm_ws2),
      mclr1.set ncand.toNat _, by simp [htl1], by simp [hmclrl1], fun q hq => by
        rw [hnc1] at hq; by_cases hqn : q = ncand.toNat
        · subst hqn
          rw [List.getElem?_set_self (by rw [bv_zext32_toNat] at hnc_tl; exact hnc_tl)]
          exact ⟨mi.toNat, hm_lt, by
            rw [list_getElem_congr (bv_zext32_toNat mi) hm_ws2 (by omega),
              List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
        · rw [List.getElem?_set_ne (Ne.symm hqn)]; exact hca1 q (by omega),
      by simpa [bv_zext32_toNat, BitVec.toNat_xor, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
        (by decide : 2 ^ 32 < 2 ^ 64))] using hm⟩
  · clear hc; ae_straight; exact hJn (ncand, ()) m
      ⟨Nat.le_trans hnc_le (Nat.le_succ _), tmp1, mclr1, htl1, hmclrl1, hca1, by assumption⟩

private def ae_cizScanExpr {V : Ty → Type} {L : List Ty → Type}
    (ticks tick_lim nlits off64 wend64 : V i64) (sn not_lhs : V i32)
    (wstk lm mclr : V i64) (Jw : L [i64, i32, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i32, i64]]) (fun (J9, ()) =>
    .cons (fun (tki, (mc, (wi, ()))) => aeCmp64 .ult (.var wi) (.var wend64) fun hwi =>
      .jnz (.var hwi) (aeCmp64 .ult (.var tki) (.var tick_lim) fun htk => .jnz (.var htk) (
        aeLd32Idx wstk wi fun w0 => aeL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun w1 =>
        aeL2 (.add i64) (.var tki) (.imm (1 : BitVec 64)) fun t1 =>
        .group (sig := [[i32, i64]]) (fun (_J10, ()) => .cons (fun (sn', (wn, ())) =>
          .jump J9 (.var t1, (.var sn', (.var wn, ())))) .nil) fun (J10, ()) =>
        aeL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        aeCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb => .jnz (.var hb) (
          aeL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[i32]]) (fun (_J11, ()) => .cons (fun (sn', ()) =>
            .jump J10 (.var sn', (.var w1, ()))) .nil) fun (J11, ()) =>
          aeL1 (.zext 32 64) (.var ot) fun ot64 =>
          aeCmp64 .ult (.var ot64) (.var nlits) fun hol => .jnz (.var hol) (
          aeCmp32 .ne (.var ot) (.var not_lhs) fun hne => .jnz (.var hne) (
            aeLd8 lm ot fun lmo => aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
            aeL1 (.zext 8 32) (.var lmo) fun b32 => aeL1 (.zext 8 32) (.var u1) fun u32 =>
            aeCmp32 .eq (.var b32) (.var u32) fun h1 => .jnz (.var h1) (
              aeL1 (.zext 32 64) (.var ot) fun o64 =>
              aeL2 (.add i64) (.var lm) (.var o64) fun p =>
              aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun v3 =>
              .store (t := i8) (.var v3) (.var p) (aeSt32 mclr mc (.var ot) (
                aeL2 (.add i32) (.var mc) (.imm (1 : BitVec 32)) fun mc1 =>
                .jump J11 (.var mc1, ())))
            ) (.jump J11 (.var mc, ()))
          ) (.jump J11 (.var mc, ()))) (.jump J11 (.var mc, ()))
        ) (aeCmp64 .uge (.var w1) (.var wend64) fun hge => .jnz (.var hge)
          (.jump Jw (.var t1, (.var mc, (.var w1, ()))))
          (aeL2 (.add i64) (.var w1) (.imm (1 : BitVec 64)) fun w2 =>
            .jump J10 (.var mc, (.var w2, ()))))
      ) (.jump Jw (.var tki, (.var mc, (.var wi, ())))))
      (.jump Jw (.var tki, (.var mc, (.var wi, ()))))) .nil) fun (J9, ()) =>
  .jump J9 (.var ticks, (.var sn, (.var off64, ())))

private theorem ae_ciz_scan_wp {Γ : Env} {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {usz : BitVec 32} {tick_lim ticks : BitVec 64} {sn lhs : BitVec 32}
    {isel : Nat} {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)}
    {R : Mem 64 → Prop} {mi : Mem 64} {Jw : Cont [i64, i32, i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hdense : FullDenseInvW c F0 F_cur s)
    (husz_u31 : usz.toNat < 2 ^ 31) (husz_cv : usz.toNat ≤ s.core.cur_vars)
    (hws2_nd : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (s.scratch.work_stk2[j]?.getD 0#32).toNat ≠ (s.scratch.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i < usz.toNat, (s.scratch.work_stk2[i]?.getD 0#32).toNat < 2 * s.core.cur_vars)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < s.scratch.work_stk2.length)
    (hlhs_ws : lhs = s.scratch.work_stk2[isel]'hisel_cv)
    (hlmi : lmi.length = 2 * c.max_vars) (hmci : mclri.length = c.max_vars)
    (hbi : aeBit0Ok c s.scratch.work_stk2 usz.toNat lmi)
    (hsn_z : sn = 0#32)
    (hlm_all1 : ∀ k < usz.toNat,
      lmi[litNeg (s.scratch.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmi : aeMem c s tmpi lmi mclri wsorti scri R mi)
    (hnl_w0 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat < s.core.wvec.length)
    (hnl_w1 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat < s.core.wvec.length)
    (hJw : ∀ tkw snw wpb mw,
      (snw.toNat ≤ usz.toNat - 1 ∧ ∃ lmw mclrw,
        aeScanInv c F_cur s usz.toNat isel (lhs ^^^ 1#32) tmpi mclrw wsorti scri R snw lmw mw) →
      wp Γ Q X (.jump Jw (.var tkw, (.var snw, (.var wpb, ())))) mw) :
    let off64 := BitVec.setWidth 64
      (s.core.wvec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat]'hnl_w0)
    let wend64 := off64 + BitVec.setWidth 64
      (s.core.wvec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1)
    wp Γ Q X (ae_cizScanExpr (V := Val) (L := Cont) ticks tick_lim
      (BitVec.ofNat 64 s.core.cur_vars <<< 1#64) off64 wend64 sn (lhs ^^^ 1#32)
      c.pWstk c.pLitMark c.pMinClr Jw) mi := by
  have hcl := hdense.1.core_ok; have hcv_le := hcl.cur_vars_le; have hwsl := hcl.wstk_len_arr
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * s.core.cur_vars := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * s.core.cur_vars := andExtract_not_lt hlhs_lt
  unfold ae_cizScanExpr; ae_u
  let off64 := BitVec.setWidth 64 (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64).toNat]'hnl_w0)
  let wend64 := off64 + BitVec.setWidth 64
    (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1)
  have hw_ok := andExtract_scan_bounds hdense hnl_lt hnl_w0 hnl_w1
  have hwend_bd : wend64.toNat ≤ c.wcap := by dsimp only [wend64, off64]; exact hw_ok.2.1
  refine wp_loop_inv (ts := [i64, i32, i64])
    (fun (tkw, mcnt, w_idx, ()) mw => off64.toNat ≤ w_idx.toNat ∧
      aeScanOuterInv c F_cur s usz.toNat isel not_lhs tmpi mclri wsorti scri R
        wend64 w_idx mcnt mw)
    (fun (_, _, w_idx, ()) _ => wend64.toNat - w_idx.toNat)
    (fun L0 hL0 => by
      ae_straight
      have hinit := andExtract_scan0_init_all (F_cur := F_cur) (isel := isel)
        hws2_lt hcv_le hlm_all1 hbi.1 not_lhs
      exact hL0 (ticks, sn, off64, ()) mi ⟨Nat.le_refl _, hw_ok.1, hw_ok.2.2,
        lmi, mclri, hlmi, hmci, hbi, fun _ h => absurd (hsn_z ▸ h)
          (Nat.not_lt_zero _), (by rw [hsn_z]; exact hinit.1), hinit.2, hmi⟩)
    (fun _ ⟨tkw, mcnt, w_idx, ⟨⟩⟩ mw ⟨hw_ge, hw_le, hslice, lmw, mclrw, hlmw, hmcrw,
        hbw, hsvw, hcntw, hentw, hmw⟩ ihw => by
      have hsn_le_w : mcnt.toNat ≤ usz.toNat - 1 := by
        have hle := andExtract_countP_le_excl usz.toNat isel
          (andExtractMarkGood lmw s.scratch.work_stk2)
        simp [hisel_lt] at hle; rw [hcntw]; exact hle
      have hw_exit := hJw tkw mcnt w_idx mw
        ⟨hsn_le_w, lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hmw⟩
      ae_straight; ae_split; rotate_left; · ae_straight; exact hw_exit
      have hw_lt : w_idx.toNat < wend64.toNat := by
        have hc' := hc
        have hidx1 : (not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat =
            ((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64 := by
          rw [BitVec.toNat_add]; rfl
        have hw1_v : (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1).toNat =
            (s.core.wvec[((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64]'(by
              rw [← hidx1]; exact hnl_w1)).toNat :=
          congrArg BitVec.toNat (list_getElem_congr hidx1 hnl_w1 _)
        have hwb : (off64 + BitVec.setWidth 64
            (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1)).toNat ≤ c.wcap :=
          hw_ok.2.1
        have hw0_nat : (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64).toNat]'hnl_w0).toNat +
            (s.core.wvec[((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64]'(by
              rw [← hidx1]; exact hnl_w1)).toNat < 2 ^ 64 := by
          have := c.hwcap; unfold dimacsBound at this
          dsimp only [off64] at hwb
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
            Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
            hw1_v] at hwb
          omega
        dsimp only [wend64, off64]
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
          Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
          hw1_v, Nat.mod_eq_of_lt hw0_nat]
        simpa only [not_lhs, Nat.mod_eq_of_lt hw0_nat] using hc'
      clear hc; ae_straight; ae_split; rotate_left; · ae_straight; exact hw_exit
      clear hc; have hrem_pos : 0 < wend64.toNat - w_idx.toNat := by omega
      obtain ⟨w0, hw0_some, hw0_cases⟩ := slice_pop_step hslice hrem_pos
      have hw_wstk : w_idx.toNat < s.core.wstk.length := by omega
      have hw0_eq : s.core.wstk[w_idx.toNat]'hw_wstk = w0 :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hw0_some)
      ae_straight
      refine wp_join_group (ts := [i32, i64]) (fun (sn_nx, w_nx, ()) mv =>
          w_idx.toNat < w_nx.toNat ∧ aeScanOuterInv c F_cur s usz.toNat isel not_lhs
            tmpi mclri wsorti scri R wend64 w_nx sn_nx mv)
        (fun _ ⟨sn_nx, w_nx, ⟨⟩⟩ mv ⟨hwn_gt, hwn_le, hsn, lmv, mclrv, hlmv, hmcv,
            hbv, hsvv, hcntv, hentv, hmv⟩ => by
          ae_straight; exact ihw (tkw + 1#64, sn_nx, w_nx, ()) mv (by dsimp only; omega)
            ⟨Nat.le_trans hw_ge (Nat.le_of_lt hwn_gt), hwn_le, hsn, lmv, mclrv, hlmv,
              hmcv, hbv, hsvv, hcntv, hentv, hmv⟩) ?_
      intro Jv hJv; ae_split
      · have hbin := hc; clear hc
        rcases hw0_cases with ⟨_, hent_bin, hslice_nx⟩ | ⟨hzero, _⟩
        · rw [hw0_eq]
          have hst := andExtract_watch_step (w_nx := w_idx + 1#64) (d := 1)
            Nat.zero_lt_one (by bv_omega) (by bv_omega) hslice_nx
          refine wp_join_group (ts := [i32]) (fun (mc_nx, ()) mm => ∃ lmv mclrv,
              aeScanInv c F_cur s usz.toNat isel not_lhs tmpi mclrv wsorti scri R
                mc_nx lmv mm)
            (fun _ ⟨mc_nx, ⟨⟩⟩ mm ⟨lmv, mclrv, h⟩ =>
              hJv (mc_nx, w_idx + 1#64, ()) mm ⟨hst.1, hst.2.1, hst.2.2, lmv, mclrv, h⟩) ?_
          intro Jm hJm
          have hstay : Jm (mcnt, ()) mw := hJm (mcnt, ()) mw
            ⟨lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hmw⟩
          ae_straight; ae_split
          · have hot_lt_nat : (w0 &&& 2147483647#32).toNat < 2 * s.core.cur_vars := by
              have h1 : (w0 &&& 2147483647#32).toNat <
                  2 * (s.core.cur_vars % 2 ^ 64) % 2 ^ 64 := hc
              have := hcv_le; omega
            clear hc; ae_straight; ae_split
            · have hot_ne := hc; clear hc; let other := w0 &&& 2147483647#32
              have hot_lm : (other.setWidth 64).toNat < lmw.length := by
                dsimp only [other]; rw [bv_zext32_toNat, hlmw]
                exact Nat.lt_of_lt_of_le hot_lt_nat (Nat.mul_le_mul_left 2 hcv_le)
              ae_straight; ae_split
              · have hmk_eq1 : lmw[(other.setWidth 64).toNat]'hot_lm = 1#8 := by
                  apply BitVec.eq_of_toNat_eq
                  have hw32 : w0.toNat < 2 ^ 64 := Nat.lt_trans (BitVec.isLt w0) (by decide)
                  have h832 : lmw[w0.toNat &&& 2147483647].toNat < 2 ^ 32 :=
                    Nat.lt_trans (BitVec.isLt _) (by decide)
                  dsimp only [Arg.val, lift2] at hc
                  simpa [other, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hw32,
                    Nat.mod_eq_of_lt h832, BitVec.toNat_and,
                    (rfl : (2147483647#32 : BitVec 32).toNat = 2147483647)] using
                    congrArg BitVec.toNat hc
                have hnl_eq : not_lhs =
                    (s.scratch.work_stk2[isel]?.getD 0#32) ^^^ 1#32 := by
                  dsimp only [not_lhs]
                  rw [hlhs_ws, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
                ae_straight; dsimp only [Arg.val, lift2] at hm
                have hm' : aeMem c s tmpi (lmw.set (other.setWidth 64).toNat 3#8)
                    (mclrw.set (mcnt.setWidth 64).toNat other) wsorti scri R m := by
                  rw [bv_zext32_toNat other, bv_zext32_toNat mcnt]
                  dsimp only [aeMem, other]; exact hm
                have hst_m := andExtract_scan_step_ok hisel_lt hws2_nd hlmw hmcrw
                  hbw hsvw hcntw hnl_eq husz_u31 (by omega)
                  (Nat.lt_of_lt_of_le hot_lt_nat (Nat.mul_le_mul_left 2 hcv_le))
                  hot_ne hot_lm hmk_eq1 hent_bin hentw hm'
                exact hJm (mcnt + 1#32, ()) _ hst_m
              · clear hc; ae_straight; exact hstay
            · clear hc; ae_straight; exact hstay
          · clear hc; ae_straight; exact hstay
        · rw [hw0_eq] at hbin; exact absurd hzero (by simpa using hbin)
      · have hnonbin := hc; clear hc
        rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, hrem2, _, _, _, hslice_nx⟩
        · rw [hw0_eq] at hnonbin; exact absurd (by simpa using hnonbin) hne0
        · ae_straight; ae_split
          · exfalso
            have hc' := hc
            have hidx1 : (not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat =
                ((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64 := by
              rw [BitVec.toNat_add]; rfl
            have hw1_v : (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1).toNat =
                (s.core.wvec[((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64]'(by
                  rw [← hidx1]; exact hnl_w1)).toNat :=
              congrArg BitVec.toNat (list_getElem_congr hidx1 hnl_w1 _)
            dsimp only [wend64, off64] at hwend_bd
            have hw0_nat : (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64).toNat]'hnl_w0).toNat +
                (s.core.wvec[((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64]'(by
                  rw [← hidx1]; exact hnl_w1)).toNat < 2 ^ 64 := by
              have := c.hwcap; unfold dimacsBound at this
              rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
                hw1_v] at hwend_bd
              omega
            have hwn_eq : wend64.toNat =
                (s.core.wvec[(not_lhs.setWidth 64 <<< 1#64).toNat]'hnl_w0).toNat +
                (s.core.wvec[((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64]'(by
                  rw [← hidx1]; exact hnl_w1)).toNat := by
              dsimp only [wend64, off64]
              rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64)),
                hw1_v, Nat.mod_eq_of_lt hw0_nat]
            have hwi1 : (w_idx + 1#64).toNat = w_idx.toNat + 1 := by bv_omega
            have hge : wend64.toNat ≤ w_idx.toNat + 1 := by
              rw [hwn_eq]
              have hwi1' : (w_idx + 1#64).toNat = (w_idx.toNat + 1) % 2 ^ 64 := by
                rw [BitVec.toNat_add]; rfl
              rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hw0_nat,
                ← hwi1', hwi1] at hc'
              exact hc'
            have : c.wcap < 2 * 2 ^ 28 := by have := c.hwcap; unfold dimacsBound at this; exact this
            omega
          · clear hc; ae_straight
            have hst := andExtract_watch_step (w_nx := w_idx + 1#64 + 1#64) (d := 2)
              (by decide) (by bv_omega) (by bv_omega) hslice_nx
            exact hJv (mcnt, w_idx + 1#64 + 1#64, ()) mw ⟨hst.1, hst.2.1, hst.2.2,
              lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hmw⟩)

public section

theorem kissat_congruence_extract_and_clause_wp {Γ : Env} :
    ∀ args m Q X, Spec.fullCongExtractAndClauseFidSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_and_clause_body args m Q X := by
  rintro ⟨h_arg, usz, g_len, g_cap, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨maxA, c, F0, F_cur, s, R, hmaxA, rfl, hdense, husz3, husz_maxA, husz_cv,
      hg_le, hg_cap, hseq, hws2_lt, hws2_nd, hent, hm0, hQ⟩
  have hcl := hdense.1.core_ok; have hsc := hdense.1.scratch_ok
  have hcv_le := hcl.cur_vars_le; have hlml := hcl.lit_mark_len; have hwvl := hcl.wvec_len
  have hsl := hsc.scratch_buf_len; have hmaxv := c.hmaxv; unfold dimacsBound at hmaxv
  have hwsortl := hsc.wsort_len; have hws2l := hsc.work_stk2_len
  dsimp only [Func.wp, kissat_congruence_extract_and_clause_body]; ae_straight
  ae_split; next => exfalso; bv_omega
  clear hc; ae_straight; ae_split
  · exfalso; have hca : congAndArityMax = 1000000 := rfl; bv_omega
  clear hc; ae_straight; ae_split; next => exfalso; bv_omega
  clear hc; ae_straight; ae_split; next => exfalso; bv_omega
  clear hc; ae_straight; ae_split
  · clear hc; ae_straight; exact hQ g_len s.core.tmp s.core.lit_mark s.core.min_clr
      s.scratch.wsort s.scratch.scratch_buf s.scratch.res_sz m0 hdense (Nat.le_refl _) hg_le
      (fun _ _ => rfl) (fun _ _ => rfl) hseq hm0
  have hroom_bv := hc; clear hc
  have hscr_u30 : c.scratch_cap < 2 ^ 30 := by have := c.hscr; unfold dimacsBound at this; omega
  have husz_u31 : usz.toNat < 2 ^ 31 := by have : congAndArityMax = 1000000 := rfl; omega
  have hg_room : g_len.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat := by bv_omega
  have hmrk := hdense.2.2.1
  have hnot_inv0 : aeMarkInv c s.scratch.work_stk2 usz.toNat s.core.lit_mark ∧
      aeBit1Pre c s.scratch.work_stk2 0 s.core.lit_mark :=
    ⟨fun l hl hne => absurd (hmrk.2 l hl) hne, fun _ h => absurd h (Nat.not_lt_zero _),
      fun l hl => Or.inl (hmrk.2 l hl)⟩
  ae_straight
  refine wp_loop_inv (ts := [i32, i32]) (fun (ncand, mi, ()) m1 =>
      aePhase1Inv c s usz R mi ncand m1) (fun (_, mi, ()) _ => usz.toNat - mi.toNat)
    (fun J1 hJ1 => by ae_straight; exact hJ1 (0#32, 0#32, ()) m0 ⟨Nat.zero_le _, Nat.zero_le _,
      s.core.tmp, s.core.lit_mark, s.core.min_clr, hcl.tmp_len_arr, hlml, hcl.min_clr_len_arr,
      hnot_inv0.1, hnot_inv0.2, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩) ?_
  rintro J1 ⟨ncand, mi, ⟨⟩⟩ m1 hinv ih1
  ae_straight; ae_split
  · exact ae_phase1_step_wp hdense husz_cv hws2_lt hinv hc
      (fun ncand' mi' m' hdec hinv' => ih1 (ncand', mi', ()) m' hdec hinv')
  obtain ⟨hm_le, hnc_le, tmp1, lm1, mclr1, htl1, hlml1, hmclrl1, hmk1, hpre1, hca1, hm1⟩ := hinv
  have hm_eq : mi = usz := BitVec.eq_of_toNat_eq (by bv_omega)
  clear hc; subst mi; ae_straight
  have hbit0_ok : aeBit0Ok c s.scratch.work_stk2 usz.toNat lm1 :=
    ⟨hmk1, fun k hk => by rw [hpre1.1 k hk]; decide, fun l hl => by
      rcases hpre1.2 l hl with h | h <;> rw [h] <;> decide⟩
  refine wp_join_group (ts := [i64, i64]) (fun (ret, ticks, ()) mp =>
      aeCiOut maxA c F_cur s usz.toNat ncand.toNat g_len g_cap R ret mp) ?_ ?_
  · rintro _ ⟨ret, ticks, ⟨⟩⟩ mp ⟨hrl, hrg, tmpc, lmc, mclrc, wsortc, scrc,
        htc, hlmc, hmcc, hwsc, hscrc, hpre_c, hhi_c, hseqc, hmkc, hmc⟩
    refine wp_loop_inv (ts := [i32]) (fun (kc, ()) mk => aeCleanInv c s usz.toNat
        tmpc mclrc wsortc scrc R kc mk) (fun (kc, ()) _ => usz.toNat - kc.toNat)
      (fun Jc hJc => by ae_straight; exact hJc (0#32, ()) mp ⟨Nat.zero_le _, lmc, hlmc,
        fun _ h => absurd h (Nat.not_lt_zero _), hmkc, hmc⟩) ?_
    rintro _ ⟨kc, ⟨⟩⟩ mk ⟨hkc_le, lmk, hlmk, hclr_k, hinv_k, hmk⟩ ihc
    ae_straight; ae_split
    · have hkc_lt : kc.toNat < usz.toNat := hc; clear hc
      have hk_ws2 : (kc.setWidth 64).toNat < s.scratch.work_stk2.length := by bv_omega
      obtain ⟨_, hnot_lt, hnot_eq⟩ := andExtract_not_idx hws2_lt hcv_le hlmk hkc_lt (by omega)
      ae_straight
      have hstep := andExtract_clear_step hkc_lt hws2_nd hnot_eq hnot_lt hclr_k hinv_k
      have hkcn : (kc + 1#32).toNat = kc.toNat + 1 := by bv_omega
      exact ihc (kc + 1#32, ()) _ (by dsimp only; omega)
        ⟨by bv_omega, lmk.set _ 0#8, by simp [hlmk], by rw [hkcn]; exact hstep.1,
          hstep.2, by assumption⟩
    · have hkc_eq : kc.toNat = usz.toNat := by bv_omega
      rw [hkc_eq] at hclr_k; ae_straight
      exact hQ ret tmpc lmk mclrc wsortc scrc ticks _
        (andExtract_fullDenseInvW hdense ticks htc hlmk hmcc hwsc hscrc
          (andExtract_cleanup_clear hinv_k hclr_k)) hrl hrg hpre_c hhi_c hseqc (by assumption)
  · intro Jp hJp; ae_straight; ae_split
    · have hnc_pos : 0 < ncand.toNat := by bv_omega
      clear hc
      refine ae_shell_sort_wp hdense.1 husz_cv htl1 hmclrl1 hlml1 hnc_pos hnc_le hca1 hm1 ?_
      intro tmps mclrs ms hts hmcs hcas hms
      ae_straight
      refine wp_loop_break_group (brkTs := [i64, i64, i32, i32])
        (lpTs := [i64, i64, i32, i32])
        (fun (g_cur, tk_b, _, _, ()) mb => aeCiOut maxA c F_cur s usz.toNat ncand.toNat
          g_len g_cap R g_cur mb)
        (fun rem (g_cur, tk_i, sn, ci, ()) mi => rem = ncand.toNat - ci.toNat ∧
          ci.toNat ≤ ncand.toNat ∧ ∃ tmpi lmi mclri wsorti scri,
            aeStateInv maxA c F_cur s usz.toNat ncand.toNat g_len g_cap R g_cur sn ci
              tmpi lmi mclri wsorti scri mi) ?_ ?_ ?_
      · rintro _ ⟨ret, tk_b, _, _, ⟨⟩⟩ mb hmb; ae_straight; exact hJp (ret, tk_b, ()) mb hmb
      · rintro Bc Lc rem ⟨g_cur, tk_i, sn, ci, ⟨⟩⟩ mi hBc hLc
          ⟨rfl, hci_le, tmpi, lmi, mclri, wsorti, scri, hg_c1, hg_c2, hsn_le, hti, hlmi,
            hmci, hwsi, hscri, hprei, hhii, hseqi, hcai, hbi, hci0, hsurvi, hmi⟩
        have hci_exit : Bc (g_cur, tk_i, sn, ci, ()) mi := hBc (g_cur, tk_i, sn, ci, ()) mi
          ⟨hg_c1, hg_c2, tmpi, lmi, mclri, wsorti, scri, hti, hlmi, hmci, hwsi, hscri,
            hprei, hhii, hseqi, hbi.1, hmi⟩
        ae_straight; ae_split; rotate_left; · ae_straight; exact hci_exit
        have hci_lt : ci.toNat < ncand.toNat := hc; clear hc; ae_straight
        ae_split; rotate_left; · ae_straight; exact hci_exit
        have hg_room_nat : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat := by bv_omega
        clear hc; ae_straight; ae_split; rotate_left; · ae_straight; exact hci_exit
        clear hc
        have hci_ti : (ci.setWidth 64).toNat < tmpi.length := by rw [bv_zext32_toNat]; omega
        obtain ⟨isel, hisel_lt, hisel_eq⟩ := hcai ci.toNat hci_lt
        have hisel_cv : isel < s.scratch.work_stk2.length := by omega
        let lhs := tmpi[(ci.setWidth 64).toNat]'hci_ti
        have hlhs_ws : lhs = s.scratch.work_stk2[isel]'hisel_cv := by
          have h1 : tmpi[ci.toNat]? = some lhs := by
            rw [← bv_zext32_toNat ci, List.getElem?_eq_getElem hci_ti]
          rw [hisel_eq, List.getElem?_eq_getElem hisel_cv] at h1
          exact Option.some.inj h1.symm
        have hlhs_lt : lhs.toNat < 2 * s.core.cur_vars := by
          rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
          rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
        let not_lhs := lhs ^^^ 1#32
        have hnl_lt : not_lhs.toNat < 2 * s.core.cur_vars := andExtract_not_lt hlhs_lt
        have hnl_lm : (not_lhs.setWidth 64).toNat < lmi.length := by
          rw [bv_zext32_toNat, hlmi]; omega
        obtain ⟨hnl_w0, hnl_w1⟩ := andExtract_wvec_bds hwvl hcv_le hmaxv hnl_lt
        have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by bv_omega
        ae_straight
        refine wp_join_group (ts := [i64, i64, i32])
          (fun (g_nx, tk_nx, sn_nx, ()) mn =>
            aeCiNextInv maxA c F_cur s usz.toNat ncand.toNat g_len g_cap tmpi R g_nx sn_nx mn)
          (fun _ ⟨g_nx, tk_nx, sn_nx, ⟨⟩⟩ mn ⟨hg1, hg2, hsn_n, lmn, mclrn, wsortn, scrn,
              hlmn, hmcn, hwsn, hscn, hpn, hhn, hsqn, hbn, hsvn, hmn⟩ => by
            ae_straight; exact hLc (ncand.toNat - (ci + 1#32).toNat)
              (g_nx, tk_nx, sn_nx, ci + 1#32, ()) mn (by rw [hci1]; omega)
              ⟨rfl, by rw [hci1]; omega, tmpi, lmn, mclrn, wsortn, scrn, hg1, hg2, hsn_n, hti,
                hlmn, hmcn, hwsn, hscn, hpn, hhn, hsqn, hcai, hbn,
                (fun h => by have h' := congrArg BitVec.toNat h; rw [hci1] at h'; cases h'),
                hsvn, hmn⟩) ?_
        intro Jnext hJnext; ae_split
        · have hci_z : ci = 0#32 := hc; have ⟨hsn_z, hlm_all1⟩ := hci0 hci_z; clear hc
          ae_straight
          refine wp_join_group (ts := [i64, i32, i64]) (fun (tkw, snw, _wpb, ()) mw =>
              snw.toNat ≤ usz.toNat - 1 ∧ ∃ lmw mclrw,
                aeScanInv c F_cur s usz.toNat isel not_lhs tmpi mclrw wsorti scri R snw lmw mw)
            ?_ ?_
          · rintro _ ⟨tkw, snw, _, ⟨⟩⟩ mw ⟨hsnw_le, lmw, mclrw, hlwm, hmcm, hbw, hsvw,
                hcntw, hentw, hmw⟩
            ae_straight
            refine wp_join_group (ts := [i64]) (fun (g_nx, ()) mg =>
                aeEmitPost maxA c F_cur s g_len g_cap tmpi lmw mclrw wsorti R g_nx mg)
              (fun _ ⟨g_nx, ⟨⟩⟩ mg ⟨hgna, hgnb, scr3, hscr3, hpre3, hhi3, hseq3, hmg⟩ => by
                ae_straight; exact hJnext (g_nx, tkw, snw, ()) mg ⟨hgna, hgnb, hsnw_le,
                  lmw, mclrw, wsorti, scr3, hlwm, hmcm, hwsi, hscr3, hpre3, hhi3, hseq3, hbw,
                  hsvw, hmg⟩) ?_
            intro Jg hJg; ae_split
            · have hsn_eq : snw.toNat = usz.toNat - 1 := by bv_omega
              rw [hsn_eq] at hcntw
              have hnl_nat : not_lhs.toNat =
                  litNeg (s.scratch.work_stk2[isel]?.getD 0#32).toNat := by
                dsimp only [not_lhs]; rw [hlhs_ws, bv32_xor1_eq_litNeg,
                  List.getElem?_eq_getElem hisel_cv, Option.getD_some]
              have hall_m2 := andExtract_all_good_m2 hisel_lt andExtractMarkGood
                hnl_nat hcntw hentw
              have hemit := ae_emit_gate_wp (Γ := Γ) (Q := Q) (X := X) hdense.1 husz3
                (by omega) hmaxA husz_cv hg_c1 hg_room_nat hg_cap hws2_nd hws2_lt hisel_lt
                hisel_cv hlhs_ws hent hall_m2 hscri hprei hhii hseqi hmw
                (fun g_nx mn hpost => hJg (g_nx, ()) mn hpost)
              dsimp only [aeEmitGateExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd32,
                aeSt32, aeSt32Idx, aeLd8, aeLdWvec, aeByteAndEq] at hemit
              exact hemit
            · clear hc; ae_straight; exact hJg (g_cur, ()) _
                ⟨hg_c1, hg_c2, scri, hscri, hprei, hhii, hseqi, hmw⟩
          · intro Jw hJw
            have hscan := ae_ciz_scan_wp (Γ := Γ) (Q := Q) (X := X) (tick_lim := tick_lim)
              (ticks := tk_i) hdense husz_u31 husz_cv hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws
              hlmi hmci hbi hsn_z hlm_all1 hmi hnl_w0 hnl_w1
              (fun tkw snw wpb mw hpost => by ae_straight; exact hJw (tkw, snw, wpb, ()) mw hpost)
            dsimp only [ae_cizScanExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd32,
              aeSt32, aeSt32Idx, aeLd8, aeLdWvec, aeByteAndEq, lhs, not_lhs] at hscan
            have hsh : ∀ x : BitVec 64, x <<< (1#64 : BitVec 64) = x <<< (1 : Nat) := fun _ => rfl
            simp only [hsh] at hscan
            exact hscan
        · have hci_nz := hc; clear hc; ae_straight; ae_split
          · clear hc; ae_straight; exact hci_exit
          clear hc
          have hcinz := ae_cinz_step_wp (Γ := Γ) (Q := Q) (X := X) (tick_lim := tick_lim)
            (ticks := tk_i) (ncand := ncand) hdense.1
            hdense husz3 husz_maxA hmaxA husz_cv hg_le hg_cap hws2_nd hws2_lt hent hisel_lt
            hlhs_ws hg_c1 hg_c2 hg_room_nat hsn_le hti hlmi hmci hwsi hscri hprei hhii hseqi hbi
            (fun r hr => let ⟨k, hk, heq⟩ := hsurvi r hr
              ⟨k, hk, BitVec.eq_of_toNat_eq (by rw [heq, bv32_xor1_eq_litNeg])⟩)
            hmi (fun g_nx tk_nx sn_nx mn hinv => by
              ae_straight; exact hJnext (g_nx, tk_nx, sn_nx, ()) mn hinv)
          dsimp only [ae_cinzStepExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd32,
            aeSt32, aeSt32Idx, aeLd8, aeLdWvec, aeByteAndEq, aeEmitGateExpr, lhs] at hcinz
          have hsh : ∀ x : BitVec 64, x <<< (1#64 : BitVec 64) = x <<< (1 : Nat) := fun _ => rfl
          simp only [show (1 : BitVec 32) = 1#32 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
            hsh] at hcinz
          exact hcinz
      · intro _ Lc _ hLc; ae_straight; exact hLc ncand.toNat (g_len, s.scratch.res_sz, 0#32,
          0#32, ()) ms ⟨rfl, Nat.zero_le _, tmps, lm1, mclrs, s.scratch.wsort,
          s.scratch.scratch_buf, Nat.le_refl _, hg_le, Nat.zero_le _, hts, hlml1, hmcs, hwsortl,
          hsl, fun _ _ => rfl, fun _ _ => rfl, hseq, hcas, hbit0_ok,
          fun _ => ⟨rfl, fun k hk => hpre1.1 k hk⟩, fun _ h => absurd h (Nat.not_lt_zero _), hms⟩
    · clear hc; ae_straight; exact hJp (g_len, s.scratch.res_sz, ()) m1 ⟨Nat.le_refl _, hg_le,
        tmp1, lm1, mclr1, s.scratch.wsort, s.scratch.scratch_buf, htl1, hlml1, hmclrl1,
        hwsortl, hsl, fun _ _ => rfl, fun _ _ => rfl, hseq, hmk1, hm1⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Congruence
