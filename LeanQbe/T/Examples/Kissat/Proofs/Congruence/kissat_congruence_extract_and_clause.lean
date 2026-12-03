/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndSteps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndSteps2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_extract_and_clause`
(`Proofs.Congruence.kissat_congruence_extract_and_clause`)

Certifies `Src.Congruence.kissat_congruence_extract_and_clause` against canonical
`Spec.Congruence.congExtractAndClauseSpec` using pure `ArrSet` (`9` arrays, `0` `FullMem`,
`0` `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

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

private abbrev aePhase1StepExpr {V : Ty → Type} {L : List Ty → Type}
    (addr : V i64) (mi ncand arity : V i32) (lm ws1 tmp mclr wvec : V i64)
    (J1 : L [i32, i32]) : Expr V L [i64] :=
  .load (t := i32) (.var addr) fun bm =>
  aeL2 (.xor i32) (.var bm) (.imm (1 : BitVec 32)) fun nbm =>
  aeL1 (.zext 32 64) (.var nbm) fun n64 =>
  aeL2 (.add i64) (.var lm) (.var n64) fun p =>
  aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
  .store (t := i8) (.var u1) (.var p) (
    .group (sig := [[i32]]) (fun (_J2, ()) => .cons (fun (q, ()) =>
      aeL2 (.add i32) (.var mi) (.imm (1 : BitVec 32)) fun m1 =>
      .jump J1 (.var q, (.var m1, ()))) .nil) fun (J2, ()) =>
    aeLd32 ws1 bm fun deg =>
    aeCmp32 .uge (.var deg) (.var arity) fun hd => .jnz (.var hd) (
      aeSt32 tmp ncand (.var bm) (
        aeL1 (.zext 32 64) (.var ncand) fun nc64 =>
        aeL2 (.mul i64) (.var nc64) (.imm (4 : BitVec 64)) fun ncoff =>
        aeL2 (.add i64) (.var mclr) (.var ncoff) fun dp =>
        aeL1 (.zext 32 64) (.var nbm) fun a =>
        aeL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
        aeL2 (.shl i64) (.var a) (.var b) fun sh =>
        aeL2 (.add i64) (.var sh) (.imm (1 : BitVec 64)) fun d =>
        aeLd32Idx wvec d fun d32 =>
        .store (t := i32) (.var d32) (.var dp) (
          aeL2 (.add i32) (.var ncand) (.imm (1 : BitVec 32)) fun nc1 =>
          .jump J2 (.var nc1, ())))
    ) (.jump J2 (.var ncand, ())))

private theorem ae_phase1_step_wp {Γ : Env} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {usz ncand mi : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64} {J1 : Cont [i32, i32]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_lt : ∀ i < usz.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv : aePhase1Inv hp h vs usz R mi ncand m1) (hm_lt : mi.toNat < usz.toNat)
    (ih1 : ∀ ncand' mi' m', usz.toNat - mi'.toNat < usz.toNat - mi.toNat →
      aePhase1Inv hp h vs usz R mi' ncand' m' →
      wp Γ Q X (.jump J1 (.var ncand', (.var mi', ()))) m') :
    wp Γ Q X (aePhase1StepExpr (V := Val) (L := Cont)
      (h.work_stk2 + BitVec.setWidth 64 mi * 4#64) mi ncand (usz - 1#32)
      h.lit_mark h.work_stk1 h.tmp_lits h.min_clr h.watch_vec J1) m1 := by
  obtain ⟨hm_le, hnc_le, tmp1, lm1, mclr1, htl1, hlml1, hmclrl1, hmk1, hpre1, hca1, hm1⟩ := hinv
  have hmxs := hwb.max_vars_lt
  unfold dimacsBound at hmxs
  have hcv_le := hwb.cur_vars_le
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hm_ws2 : mi.toNat < vs.work_stk2.length := by omega
  have hbm_lt : (vs.work_stk2[mi.toNat]'hm_ws2).toNat < 2 * h.cur_vars.toNat := by
    have q := hws2_lt mi.toNat hm_lt
    rwa [List.getElem?_eq_getElem hm_ws2, Option.getD_some] at q
  obtain ⟨hnot_lt2, hnot_lt, hnot_eq⟩ := ae_not_idx hws2_lt hcv_le hlml1 hm_lt hm_ws2
  have hnot_wv : ((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat <
      vs.watch_vec.length := by
    have hnl2 : (vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).toNat < 2 * h.cur_vars.toNat :=
      hnot_lt2
    have h0 : ((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< 1#64).toNat =
        2 * (vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).toNat := by
      change ((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< (1 : Nat)).toNat = _
      rw [ae_bv64_shl1_nat_eq (by rw [ae_bv32_zext64_toNat]; omega), ae_bv32_zext64_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), hwvl]
    omega
  have hbm_ws1 : (vs.work_stk2[mi.toNat]'hm_ws2).toNat < vs.work_stk1.length := by omega
  obtain ⟨hmk1', hpre1'⟩ := ae_phase1_mark hlml1 hmk1 hpre1 hm_lt hnot_eq hnot_lt
  have hm1_n : (mi + 1 : BitVec 32).toNat = mi.toNat + 1 := by bv_omega
  have hm_ws2_4 : (BitVec.setWidth 64 mi * 4#64).toNat / 4 = mi.toNat := by
    have h4 : 4 * mi.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_mul, ae_bv32_zext64_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
  have hm_ws2_4_lt : (BitVec.setWidth 64 mi * 4#64).toNat / 4 < vs.work_stk2.length := by
    rw [hm_ws2_4]; exact hm_ws2
  let nbm_s := vs.work_stk2[(BitVec.setWidth 64 mi * 4#64).toNat / 4]'hm_ws2_4_lt ^^^ 1#32
  have hnbm_eq : nbm_s = vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32 := by
    dsimp only [nbm_s]
    rw [aeListGetElemCongr hm_ws2_4 hm_ws2_4_lt hm_ws2]
  dsimp only [aePhase1StepExpr, aeL1, aeL2, aeCmp32, aeLd32, aeLd32Idx, aeSt32]
  rw [ae_mem_eq_scan] at hm1
  unfold ae_scan_mem at hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_pk0 pk0 pk0_h hpk0 hm_pk0
        rw [pk0_h] at hm_pk0
        refine wp_join_group (ts := [i32]) (fun (nc', ()) mn =>
            nc'.toNat ≤ mi.toNat + 1 ∧ ∃ t' c', t'.length = h.max_vars.toNat ∧
              c'.length = h.max_vars.toNat ∧ aeCandsOk vs.work_stk2 t' usz.toNat nc'.toNat ∧
              (Eq (h.At hp) ⋆ ae_mem h vs t' c' vs.wsort vs.scratch_buf
                (lm1.set (vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).toNat 1#8) ⋆ R) mn) ?_ ?_
        · rintro _ ⟨nc', ⟨⟩⟩ mn ⟨hnc', t', c', htl', hmclrl', hca', hmn⟩
          rw [Blocks.get_here]
          sym =>
            fsteps
            ftactic =>
              refine ih1 nc' (mi + 1) mn (by rw [hm1_n]; omega)
                ⟨by rw [hm1_n]; omega, by rw [hm1_n]; exact hnc', t', _, c', htl',
                  by simp [hlml1], hmclrl', hmk1',
                  by rw [hm1_n]; simpa only [← ae_bv32_zext64_toNat _] using hpre1',
                  hca', by simpa only [← ae_bv32_zext64_toNat _] using hmn⟩
        · intro Jn hJn
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk0_h _ _ pk1_h _ _ m_pk _ pk2_h _ hm_pk
                have hnc_lt : ncand.toNat < h.max_vars.toNat := by omega
                have hnc_tl : ncand.toNat < tmp1.length := by omega
                have hnc_mc : ncand.toNat < mclr1.length := by omega
                have hnc1 : (ncand + 1 : BitVec 32).toNat = ncand.toNat + 1 := by bv_omega
                have hnot_wv_idx :
                    (((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< 1 + 1#64) *
                      4#64).toNat / 4 =
                    ((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< 1#64 +
                      1#64).toNat := by
                  change (((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< (1 : Nat) +
                    1#64) * 4#64).toNat / 4 = _
                  have hlt4 : 4 * ((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<<
                      (1 : Nat) + 1#64).toNat < 2 ^ 64 := by
                    change 4 * ((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<<
                      1#64 + 1#64).toNat < 2 ^ 64
                    rw [hwvl] at hnot_wv; omega
                  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt (by rwa [Nat.mul_comm]), Nat.mul_div_cancel _ (by decide)]
                  rfl
                have hnot_wv4 :
                    (((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<< 1 + 1#64) *
                      4#64).toNat / 4 < vs.watch_vec.length := by
                  rw [hnot_wv_idx]; exact hnot_wv
                let deg_v := vs.watch_vec[(((vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).setWidth 64 <<<
                  1 + 1#64) * 4#64).toNat / 4]'hnot_wv4
                rw [pk0_h, pk1_h, pk2_h] at hm_pk
                have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs
                    (tmp1.set ncand.toNat (vs.work_stk2[mi.toNat]'hm_ws2))
                    (mclr1.set ncand.toNat deg_v) vs.wsort vs.scratch_buf
                    (lm1.set (vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).toNat 1#8) ⋆ R) m_pk := by
                  rw [ae_mem_eq_scan]; unfold ae_scan_mem
                  simpa only [sep_assoc, deg_v, hnbm_eq, ae_bv32_zext64_toNat, BitVec.toNat_xor,
                    show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                      (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                exact ⟨by rw [hnc1]; omega,
                  tmp1.set ncand.toNat (vs.work_stk2[mi.toNat]'hm_ws2), mclr1.set ncand.toNat deg_v,
                  by simp [htl1], by simp [hmclrl1], fun q hq => by
                    rw [hnc1] at hq; by_cases hqn : q = ncand.toNat
                    · subst hqn
                      rw [List.getElem?_set_self hnc_tl]
                      exact ⟨mi.toNat, hm_lt, by
                        rw [List.getElem?_eq_getElem hm_ws2, Option.getD_some]⟩
                    · rw [List.getElem?_set_ne (Ne.symm hqn)]; exact hca1 q (by omega),
                  hm_pk'⟩
            · ftactic =>
                have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf
                    (lm1.set (vs.work_stk2[mi.toNat]'hm_ws2 ^^^ 1#32).toNat 1#8) ⋆ R) m_pk0 := by
                  rw [ae_mem_eq_scan]; unfold ae_scan_mem
                  simpa only [sep_assoc, hnbm_eq, ae_bv32_zext64_toNat, BitVec.toNat_xor,
                    show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                      (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk0
                exact ⟨Nat.le_trans hnc_le (Nat.le_succ _), tmp1, mclr1, htl1, hmclrl1, hca1,
                  hm_pk'⟩

private def aeShellSortBody {V : Ty → Type} {L : List Ty → Type}
    (n3 ncand : V i32) (tmp mclr : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun (J2, ()) => .cons (fun (gap, ()) =>
    aeCmp32 .ult (.var gap) (.var n3) fun hlt => .jnz (.var hlt) (
      aeL2 (.mul i32) (.imm (3 : BitVec 32)) (.var gap) fun g3 =>
      aeL2 (.add i32) (.var g3) (.imm (1 : BitVec 32)) fun g31 => .jump J2 (.var g31, ())
    ) (.group (sig := [[i32]]) (fun (J3, ()) => .cons (fun (gap, ()) =>
      aeCmp32 .ugt (.var gap) (.imm (0 : BitVec 32)) fun hpos => .jnz (.var hpos) (
        .group (sig := [[i32]]) (fun (J4, ()) => .cons (fun (si, ()) =>
          aeCmp32 .ult (.var si) (.var ncand) fun hsi => .jnz (.var hsi) (
            aeLd32 tmp si fun vc => aeLd32 mclr si fun vd =>
            .group (sig := [[i32]]) (fun (_J5, ()) => .cons (fun (sj, ()) =>
              aeSt32 tmp sj (.var vc) (aeSt32 mclr sj (.var vd) (
              aeL2 (.add i32) (.var si) (.imm (1 : BitVec 32)) fun si1 => .jump J4 (.var si1, ()))))
              .nil) fun (J5, ()) =>
            .group (sig := [[i32]]) (fun (J6, ()) => .cons (fun (sj, ()) =>
              aeCmp32 .uge (.var sj) (.var gap) fun hsj => .jnz (.var hsj) (
                aeL2 (.sub i32) (.var sj) (.var gap) fun pj =>
                aeLd32 mclr pj fun pd => aeLd32 tmp pj fun pc =>
                aeCmp32 .ult (.var pd) (.var vd) fun hpd =>
                  .jnz (.var hpd) (.jump J5 (.var sj, ())) (
                .group (sig := [[]]) (fun (_J7, ()) => .cons (fun () =>
                  aeSt32 tmp sj (.var pc) (aeSt32 mclr sj (.var pd) (.jump J6 (.var pj, ()))))
                  .nil) fun (J7, ()) =>
                aeCmp32 .eq (.var pd) (.var vd) fun heq => .jnz (.var heq) (
                  aeCmp32 .ule (.var pc) (.var vc) fun hle => .jnz (.var hle)
                    (.jump J5 (.var sj, ())) (.jump J7 ())) (.jump J7 ()))
              ) (.jump J5 (.var sj, ()))) .nil) fun (J6, ()) => .jump J6 (.var si, ())
          ) (aeL2 (.udiv 32) (.var gap) (.imm (3 : BitVec 32)) fun g' => .jump J3 (.var g', ())))
          .nil) fun (J4, ()) => .jump J4 (.var gap, ())
      ) k) .nil) fun (J3, ()) => .jump J3 (.var gap, ()))) .nil) fun (J2, ()) =>
  .jump J2 (.imm (1 : BitVec 32), ())

private theorem ae_shell_sort_body_wp {Γ : Env} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {usz ncand : BitVec 32} {tmp1 mclr1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (htl : tmp1.length = h.max_vars.toNat) (hmclrl : mclr1.length = h.max_vars.toNat)
    (hnc_pos : 0 < ncand.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hca1 : aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat)
    (hm1 : (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1)
    (hk : ∀ tmp' mclr' m', tmp'.length = h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
      aeCandsOk vs.work_stk2 tmp' usz.toNat ncand.toNat →
      (Eq (h.At hp) ⋆ ae_mem h vs tmp' mclr' vs.wsort vs.scratch_buf lm1 ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (aeShellSortBody (V := Val) (L := Cont) (ncand / 3#32) ncand
      h.tmp_lits h.min_clr k) m1 := by
  have hs := ae_shell_sort_wp hwb husz_cv htl hmclrl hnc_pos hnc_le hca1 hm1 hk
  dsimp only [aeShellSortExpr, aeL2] at hs
  rw [wp_let_mk2] at hs
  simp only [OpCode.wp, Arg.val] at hs
  exact hs.2

private def aeCleanAndRetExpr {V : Ty → Type} {L : List Ty → Type}
    (hp ret ticks base lm : V i64) (usz : V i32) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun (Jc, ()) =>
    .cons (fun (m, ()) =>
      aeCmp32 .ult (.var m) (.var usz) fun hm =>
      .jnz (.var hm) (
        aeL1 (.zext 32 64) (.var m) fun m64 =>
        aeLd32Idx base m64 fun lit =>
        aeL2 (.xor i32) (.var lit) (.imm (1 : BitVec 32)) fun nl =>
        aeL1 (.zext 32 64) (.var nl) fun nl64 =>
        aeL2 (.add i64) (.var lm) (.var nl64) fun p =>
        aeL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun z8 =>
        .store (t := i8) (.var z8) (.var p) (
          aeL2 (.add i32) (.var m) (.imm (1 : BitVec 32)) fun m1 =>
          .jump Jc (.var m1, ())))
      (aeL2 (.add i64) (.var hp) (.imm (1144 : BitVec 64)) fun pr =>
        .store (t := i64) (.var ticks) (.var pr) (.ret (.var ret, ())))) .nil) fun (Jc, ()) =>
  .jump Jc (.imm (0 : BitVec 32), ())

private theorem ae_clean_and_ret_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {hp usz} {g_len g_cap ret ticks : BitVec 64} {R : Mem 64 → Prop}
    {tmpc mclrc wsortc scrc : List (BitVec 32)} {lmc8 : List (BitVec 8)} {mp : Mem 64}
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hrl : g_len.toNat ≤ ret.toNat) (hrg : ret.toNat ≤ g_cap.toNat)
    (htc : tmpc.length = h.max_vars.toNat) (hlmc : lmc8.length = 2 * h.max_vars.toNat)
    (hmcc : mclrc.length = h.max_vars.toNat) (hwsc : wsortc.length = 2 * h.max_vars.toNat)
    (hscrc : scrc.length = h.scratch_cap.toNat)
    (hpre_c : ∀ idx, idx < g_len.toNat → scrc[idx]? = vs.scratch_buf[idx]?)
    (hhi_c : ∀ idx, g_cap.toNat ≤ idx → scrc[idx]? = vs.scratch_buf[idx]?)
    (hseqc : CongGateSeqOk maxA F_cur h.cur_vars.toNat scrc ret.toNat 0)
    (hmkc : aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat lmc8)
    (hmc : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆
      ae_mem h vs tmpc mclrc wsortc scrc lmc8 ⋆ R) mp)
    (hQ : ∀ ret rsz' tmp' lm' mclr' wsort' scr' m',
      let h' := h.set_res_sz rsz'
      let vs' := ((((vs.set .tmp_lits tmp').set .lit_mark lm').set .min_clr mclr').set
        .wsort wsort').set .scratch_buf scr'
      ArrLensOk h' congExtractAndArrs vs' → CongLitMarksClear h'.max_vars.toNat lm' →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx, idx < g_len.toNat → scr'[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractAndArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (aeCleanAndRetExpr hp ret ticks h.work_stk2 h.lit_mark usz) mp := by
  have hmxs := hwb.max_vars_lt
  unfold dimacsBound at hmxs
  have hcv_le := hwb.cur_vars_le
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have h_id : h.set_res_sz h.res_sz = h := by cases h; rfl
  unfold aeCleanAndRetExpr
  dsimp only [aeCmp32, aeL1, aeL2, aeLd32Idx]
  refine wp_loop_inv (ts := [i32]) (fun (kc, ()) mk =>
      aeCleanInv hp h vs usz.toNat h.res_sz tmpc mclrc wsortc scrc R kc mk)
    (fun (kc, ()) _ => usz.toNat - kc.toNat) ?_ ?_
  · intro Jc hJc
    sym =>
      fsteps
      ftactic =>
        exact ⟨Nat.zero_le _, lmc8, hlmc, fun _ h => absurd h (Nat.not_lt_zero _), hmkc, hmc⟩
  · rintro _ ⟨kc, ⟨⟩⟩ mk ⟨hkc_le, lmk, hlmk, hclr_k, hinv_k, hmk⟩ ihc
    rw [Blocks.get_here]
    rw [h_id, ae_mem_eq_scan] at hmk
    unfold ae_scan_mem at hmk
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkc_lt : kc.toNat < usz.toNat := by assumption
          have hk_ws2 : kc.toNat < vs.work_stk2.length := by omega
          obtain ⟨_, hnot_lt, hnot_eq⟩ := ae_not_idx hws2_lt hcv_le hlmk hkc_lt hk_ws2
          have hnot_lt' : (vs.work_stk2[kc.toNat]'hk_ws2 ^^^ 1#32).toNat < lmk.length := by
            simpa only [ae_bv32_zext64_toNat] using hnot_lt
          have hstep := ae_clear_step hkc_lt hws2_nd hnot_eq hnot_lt hclr_k hinv_k
          have hkcn : (kc + 1 : BitVec 32).toNat = kc.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            · ftactic => rw [hkcn]; omega
            · ftactic =>
                rename_i m_pk pk1 pk1_h _ hm_pk
                rw [pk1_h] at hm_pk
                have hm_pk' : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆ ae_mem h vs tmpc mclrc wsortc
                    scrc (lmk.set (vs.work_stk2[kc.toNat]'hk_ws2 ^^^ 1#32).toNat 0#8) ⋆ R)
                    m_pk := by
                  rw [h_id, ae_mem_eq_scan]; unfold ae_scan_mem
                  simpa only [sep_assoc, ae_bv32_zext64_toNat, BitVec.toNat_xor,
                    show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                      (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                exact ⟨by rw [hkcn]; omega, lmk.set _ 0#8, by simp [hlmk],
                  by rw [hkcn]; exact hstep.1, hstep.2, hm_pk'⟩
      · ftactic =>
          have hkc_eq : kc.toNat = usz.toNat := by bv_omega
          rw [hkc_eq] at hclr_k
          sym =>
            fsteps
            ftactic =>
              rename_i m_fin hm_fin
              have hm_fin' : (Eq ((h.set_res_sz ticks).At hp) ⋆
                  ae_mem h vs tmpc mclrc wsortc scrc lmk ⋆ R) m_fin := by
                rw [ae_mem_eq_scan]; unfold ae_scan_mem; simpa only [sep_assoc] using hm_fin
              have hcfg : (h.set_res_sz ticks).CfgEq h := rfl
              rw [ae_mem, ← ArrSet.congr_hdr hcfg] at hm_fin'
              exact hQ ret ticks tmpc lmk mclrc wsortc scrc m_fin
                (ae_arrLens_out hlen htc hlmk hmcc hwsc hscrc)
                (ae_cleanup_clear hinv_k hclr_k) hrl hrg hpre_c hhi_c hseqc hm_fin'

private def aeCiBranchExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur tk_i : V i64) (sn ci lhs not_lhs : V i32)
    (nlits : V i64) (arity : V i32) (tick_lim : V i64) (usz : V i32)
    (scr base mclr wsort wvec wstk lm : V i64)
    (Bc : L [i64, i64, i32, i32]) (Jnext : L [i64, i64, i32]) : Expr V L [i64] :=
  aeCmp32 .eq (.var ci) (.imm (0 : BitVec 32)) fun c0 =>
  .jnz (.var c0) (
    aeLdWvec wvec not_lhs false fun off64 => aeLdWvec wvec not_lhs true fun wlen64 =>
    aeL2 (.add i64) (.var off64) (.var wlen64) fun wend64 =>
    .group (sig := [[i64, i32, i64]]) (fun (_Jw, ()) =>
      .cons (fun (tkw, (snw, (_wpb, ()))) =>
        .group (sig := [[i64]]) (fun (_Jg, ()) =>
          .cons (fun (g_nx, ()) =>
            .jump Jnext (.var g_nx, (.var tkw, (.var snw, ())))) .nil) fun (Jg, ()) =>
        aeCmp32 .eq (.var snw) (.var arity) fun hs =>
        .jnz (.var hs) (aeEmitGateExpr g_cur lhs arity usz scr base Jg)
          (.jump Jg (.var g_cur, ()))) .nil) fun (Jw, ()) =>
    aeCizScanExpr tk_i tick_lim nlits off64 wend64 sn not_lhs wstk lm mclr Jw
  ) (
    aeCmp32 .eq (.var sn) (.imm (0 : BitVec 32)) fun csn =>
    .jnz (.var csn)
      (.jump Bc (.var g_cur, (.var tk_i, (.var sn, (.var ci, ())))))
      (aeCinzStepExpr g_cur tk_i sn lhs not_lhs nlits arity tick_lim usz
        scr base mclr wsort wvec wstk lm Jnext))

private theorem ae_ci_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA alen : Nat} {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {hp tick_lim g_len g_cap g_cur tk_i : BitVec 64}
    {usz sn ci lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)}
    {R : Mem 64 → Prop} {mi : Mem 64}
    {Bc : Cont [i64, i64, i32, i32]} {Jnext : Cont [i64, i64, i32]}
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_c2 : g_cur.toNat ≤ g_cap.toNat)
    (hg_room_nat : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hsn_le : sn.toNat ≤ usz.toNat - 1)
    (hti : tmpi.length = h.max_vars.toNat) (hlmi : lmi.length = 2 * h.max_vars.toNat)
    (hmci : mclri.length = h.max_vars.toNat) (hwsi : wsorti.length = 2 * h.max_vars.toNat)
    (hscri : scri.length = h.scratch_cap.toNat)
    (hprei : ∀ idx, idx < g_len.toNat → scri[idx]? = vs.scratch_buf[idx]?)
    (hhii : ∀ idx, g_cap.toNat ≤ idx → scri[idx]? = vs.scratch_buf[idx]?)
    (hseqi : CongGateSeqOk maxA F_cur h.cur_vars.toNat scri g_cur.toNat 0)
    (hbi : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lmi)
    (hci0 : ci = 0#32 → sn = 0#32 ∧ ∀ k, k < usz.toNat →
      lmi[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hsurvi : aeSurvOk vs.work_stk2 mclri usz.toNat sn.toNat)
    (hmi : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi)
    (hci_exit : Bc (g_cur, tk_i, sn, ci, ()) mi)
    (hJnext : ∀ xs m,
      (match xs with
       | (g_nx, _tk_nx, sn_nx, ()) =>
         aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R g_nx sn_nx m) →
      Jnext xs m) :
    wp Γ Q X (aeCiBranchExpr g_cur tk_i sn ci lhs (lhs ^^^ 1#32)
      (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat)) (usz - 1#32) tick_lim usz
      h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec h.watch_stk h.lit_mark
      Bc Jnext) mi := by
  have hmxs := hwb.max_vars_lt
  unfold dimacsBound at hmxs
  have hcv_le := hwb.cur_vars_le
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have husz_u31 : usz.toNat < 2 ^ 31 := by have : congAndArityMax = 1000000 := rfl; omega
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat := by
    rw [hlhs_ws]
    have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * h.cur_vars.toNat := ae_not_lt hlhs_lt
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
  unfold aeCiBranchExpr
  dsimp only [aeCmp32, aeLdWvec, aeL1, aeL2, aeLd32Idx]
  have hm_t : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi := hmi
  rw [ae_mem_eq_scan] at hm_t; unfold ae_scan_mem at hm_t
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hci_z : ci = 0#32 := by assumption
        have ⟨hsn_z, hlm_all1⟩ := hci0 hci_z
        refine wp_join_group (ts := [i64, i32, i64])
          (fun (tkw, snw, _wpb, ()) mw =>
            snw.toNat ≤ usz.toNat - 1 ∧ ∃ lmw mclrw,
              aeScanInv hp F_cur h vs usz.toNat isel not_lhs tmpi mclrw wsorti scri R snw lmw
                mw) ?_ ?_
        · rintro _ ⟨tkw, snw, _, ⟨⟩⟩ mw
              ⟨hsnw_le, lmw, mclrw, hlwm, hmcm, hbw, hsvw, hcntw, hentw, hmw⟩
          rw [Blocks.get_here]
          refine wp_join_group (ts := [i64]) (fun (g_nx, ()) mg =>
              aeEmitPost maxA hp F_cur h vs g_len g_cap tmpi lmw mclrw wsorti R g_nx mg) ?_ ?_
          · rintro _ ⟨g_nx, ⟨⟩⟩ mg ⟨hgna, hgnb, scr3, hscr3, hpre3, hhi3, hseq3, hmg⟩
            rw [Blocks.get_here]
            exact hJnext (g_nx, tkw, snw, ()) mg
              ⟨hgna, hgnb, hsnw_le, lmw, mclrw, wsorti, scr3, hlwm, hmcm, hwsi, hscr3, hpre3,
                hhi3, hseq3, hbw, hsvw, hmg⟩
          · intro Jg hJg
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hsn_eq : snw.toNat = usz.toNat - 1 := by bv_omega
                  rw [hsn_eq] at hcntw
                  have hnl_nat : not_lhs.toNat =
                      litNeg (vs.work_stk2[isel]?.getD 0#32).toNat := by
                    dsimp only [not_lhs]
                    rw [hlhs_ws, cg_bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hisel_cv,
                      Option.getD_some]
                  have hall_m2 := ae_all_good_m2 hisel_lt aeMarkGood hnl_nat hcntw hentw
                  exact ae_emit_gate_wp hwb hcb hlen husz3 hmaxA husz_maxA husz_cv hg_c1
                    hg_room_nat hg_cap hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws hent hall_m2
                    hscri hprei hhii hseqi hmw (fun g_nx mn hpost => hJg (g_nx, ()) mn hpost)
              · ftactic =>
                  exact ⟨hg_c1, hg_c2, scri, hscri, hprei, hhii, hseqi, hmw⟩
        · intro Jw hJw
          have hidx_s0 : ((not_lhs.setWidth 64) <<< (1 : Nat) * 4#64).toNat / 4 =
              2 * not_lhs.toNat := by
            have : (not_lhs.setWidth 64 <<< (1 : Nat)).toNat = 2 * not_lhs.toNat := hnl_i0
            bv_omega
          have hidx_s1 : (((not_lhs.setWidth 64) <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 =
              2 * not_lhs.toNat + 1 := by
            have : (not_lhs.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * not_lhs.toNat + 1 :=
              hnl_i1
            bv_omega
          have hw_s0 : ((not_lhs.setWidth 64) <<< (1 : Nat) * 4#64).toNat / 4 <
              vs.watch_vec.length := by rw [hidx_s0, hwvl]; omega
          have hw_s1 : (((not_lhs.setWidth 64) <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 <
              vs.watch_vec.length := by rw [hidx_s1, hwvl]; omega
          have hoff_s_eq : BitVec.setWidth 64
              (vs.watch_vec[((not_lhs.setWidth 64) <<< (1 : Nat) * 4#64).toNat / 4]'hw_s0) =
              BitVec.setWidth 64 (vs.watch_vec[((not_lhs.setWidth 64) <<<
                1#64).toNat]'hnl_w0) := by
            congr 1; exact aeListGetElemCongr (by rw [hidx_s0, hnl_i0]) hw_s0 hnl_w0
          have hwend_s_eq : BitVec.setWidth 64
                (vs.watch_vec[((not_lhs.setWidth 64) <<< (1 : Nat) * 4#64).toNat / 4]'hw_s0) +
              BitVec.setWidth 64 (vs.watch_vec[(((not_lhs.setWidth 64) <<< (1 : Nat) + 1#64) *
                4#64).toNat / 4]'hw_s1) =
              BitVec.setWidth 64 (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64).toNat]'hnl_w0) +
              BitVec.setWidth 64 (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 +
                1#64).toNat]'hnl_w1) := by
            rw [hoff_s_eq]; congr 2
            exact aeListGetElemCongr (by rw [hidx_s1, hnl_i1]) hw_s1 hnl_w1
          have hscan := ae_ciz_scan_wp (Γ := Γ) (Q := Q) (X := X) (ticks := tk_i)
            (tick_lim := tick_lim) hwb hcb hlen hwt husz_u31 husz_cv hws2_nd hws2_lt hisel_lt
            hisel_cv hlhs_ws hlmi hmci hbi hsn_z hlm_all1 hmi hnl_w0 hnl_w1
            (fun tkw snw wpb mw hpost => hJw (tkw, snw, wpb, ()) mw hpost)
          rw [show (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat) : BitVec 64) =
            BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64 from rfl]
          dsimp only at hscan ⊢
          rw [hwend_s_eq, hoff_s_eq]
          exact hscan
    · ftactic =>
        rw [show (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat) : BitVec 64) =
          BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64 from rfl]
        exact ae_cinz_step_wp (ticks := tk_i) hwb hcb hlen hwt husz3 husz_maxA hmaxA husz_cv
          hg_le hg_cap hws2_nd hws2_lt hent hisel_lt hisel_cv hlhs_ws hg_c1 hg_c2 hg_room_nat
          hsn_le hti hlmi hmci hwsi hscri hprei hhii hseqi hbi hsurvi hmi
          (fun g_nx tk_nx sn_nx mn hinv => hJnext (g_nx, tk_nx, sn_nx, ()) mn hinv)

private def aeCiLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (scr base mclr wsort wvec wstk lm tmpl nlits g_cap tick_lim : V i64)
    (ncand usz arity : V i32) (g_len rsz : V i64)
    (Jp : L [i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i32, i32]]) (fun (_Bc, ()) =>
    .cons (fun (g_cur, (tk_i, (_, (_, ())))) => .jump Jp (.var g_cur, (.var tk_i, ()))) .nil)
    fun (Bc, ()) =>
  .group (sig := [[i64, i64, i32, i32]]) (fun (Lc, ()) =>
    .cons (fun (g_cur, (tk_i, (sn, (ci, ())))) =>
      aeCmp32 .ult (.var ci) (.var ncand) fun hci => .jnz (.var hci) (
        aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
        aeL1 (.zext 32 64) (.var arity) fun ar64 =>
        aeL2 (.add i64) (.var g2) (.var ar64) fun req =>
        aeCmp64 .ule (.var req) (.var g_cap) fun hrm => .jnz (.var hrm) (
          aeCmp64 .ult (.var tk_i) (.var tick_lim) fun htk => .jnz (.var htk) (
            aeLd32 tmpl ci fun lhs =>
            aeL2 (.xor i32) (.var lhs) (.imm (1 : BitVec 32)) fun not_lhs =>
            .group (sig := [[i64, i64, i32]]) (fun (_Jnext, ()) =>
              .cons (fun (g_nx, (tk_nx, (sn_nx, ()))) =>
                aeL2 (.add i32) (.var ci) (.imm (1 : BitVec 32)) fun ci1 =>
                .jump Lc (.var g_nx, (.var tk_nx, (.var sn_nx, (.var ci1, ()))))) .nil)
              fun (Jnext, ()) =>
            aeCiBranchExpr g_cur tk_i sn ci lhs not_lhs nlits arity tick_lim usz
              scr base mclr wsort wvec wstk lm Bc Jnext
          ) (.jump Bc (.var g_cur, (.var tk_i, (.var sn, (.var ci, ())))))
        ) (.jump Bc (.var g_cur, (.var tk_i, (.var sn, (.var ci, ())))))
      ) (.jump Bc (.var g_cur, (.var tk_i, (.var sn, (.var ci, ())))))
    ) .nil) fun (Lc, ()) =>
  .jump Lc (.var g_len, (.var rsz, (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ()))))

private theorem ae_ci_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA alen : Nat} {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {hp tick_lim g_len g_cap nlits : BitVec 64} {usz ncand arity : BitVec 32}
    {tmps mclrs : List (BitVec 32)} {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {ms : Mem 64}
    {Jp : Cont [i64, i64]}
    (hnlits : nlits = BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat))
    (harity : arity = usz - 1#32)
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hwsortl : vs.wsort.length = 2 * h.max_vars.toNat)
    (hts : tmps.length = h.max_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hmcs : mclrs.length = h.max_vars.toNat)
    (hcas : aeCandsOk vs.work_stk2 tmps usz.toNat ncand.toNat)
    (hbit0_ok : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1)
    (hpre1 : ∀ k, k < usz.toNat → lm1[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hms : (Eq (h.At hp) ⋆ ae_mem h vs tmps mclrs vs.wsort vs.scratch_buf lm1 ⋆ R) ms)
    (hJp : ∀ xs m,
      (match xs with
       | (ret, _tk, ()) => aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R ret h.res_sz m) →
      Jp xs m) :
    wp Γ Q X (aeCiLoopExpr h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec h.watch_stk
      h.lit_mark h.tmp_lits nlits g_cap tick_lim ncand usz arity g_len h.res_sz Jp) ms := by
  subst hnlits; subst harity
  have hmxs := hwb.max_vars_lt
  have hscr_lt := hcb.scratch_cap_lt
  unfold dimacsBound at hmxs hscr_lt
  have hcv_le := hwb.cur_vars_le
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  unfold aeCiLoopExpr
  dsimp only [aeCmp32, aeCmp64, aeL1, aeL2, aeLd32, aeLd32Idx]
  refine wp_loop_break_group (brkTs := [i64, i64, i32, i32])
    (lpTs := [i64, i64, i32, i32])
    (fun (g_cur, _tk, _, _, ()) mb =>
      aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R g_cur h.res_sz mb)
    (fun rem (g_cur, _tk, sn, ci, ()) mi =>
      rem = ncand.toNat - ci.toNat ∧ ci.toNat ≤ ncand.toNat ∧
      ∃ tmpi lmi mclri wsorti scri,
        aeStateInv maxA hp F_cur h vs usz.toNat ncand.toNat g_len g_cap R
          g_cur sn ci tmpi lmi mclri wsorti scri mi) ?_ ?_ ?_
  · rintro _ ⟨ret, tk_b, _, _, ⟨⟩⟩ mb hmb
    rw [Blocks.get_here]
    exact hJp (ret, tk_b, ()) mb hmb
  · rintro Bc Lc rem ⟨g_cur, tk_i, sn, ci, ⟨⟩⟩ mi hBc hLc
      ⟨rfl, hci_le, tmpi, lmi, mclri, wsorti, scri, hg_c1, hg_c2, hsn_le,
        hti, hlmi, hmci, hwsi, hscri, hprei, hhii, hseqi, hcai, hbi, hci0, hsurvi, hmi⟩
    have hci_exit : Bc (g_cur, tk_i, sn, ci, ()) mi :=
      hBc (g_cur, tk_i, sn, ci, ()) mi
        ⟨hg_c1, hg_c2, tmpi, lmi, mclri, wsorti, scri, hti, hlmi, hmci, hwsi, hscri, hprei,
          hhii, hseqi, hbi.1, hmi⟩
    have hm_read := hmi
    rw [ae_mem_eq_scan] at hm_read; unfold ae_scan_mem at hm_read
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < ncand.toNat := by assumption
          have hg_room_nat : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat := by bv_omega
          have hci_ti : ci.toNat < tmpi.length := by omega
          obtain ⟨isel, hisel_lt, hisel_eq⟩ := hcai ci.toNat hci_lt
          have hisel_cv : isel < vs.work_stk2.length := by omega
          let lhs := tmpi[ci.toNat]'hci_ti
          have hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv := by
            have h1 : tmpi[ci.toNat]? = some lhs := List.getElem?_eq_getElem hci_ti
            rw [hisel_eq, List.getElem?_eq_getElem hisel_cv] at h1
            exact Option.some.inj h1.symm
          have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by bv_omega
          refine wp_join_group (ts := [i64, i64, i32])
            (fun (g_nx, tk_nx, sn_nx, ()) mn =>
              aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R g_nx sn_nx mn)
            (fun _ ⟨g_nx, tk_nx, sn_nx, ⟨⟩⟩ mn ⟨hg1, hg2, hsn_n, lmn, mclrn, wsortn, scrn,
                hlmn, hmcn, hwsn, hscn, hpn, hhn, hsqn, hbn, hsvn, hmn⟩ => by
              rw [Blocks.get_here]
              sym =>
                fsteps
                ftactic =>
                  refine hLc (ncand.toNat - (ci + 1#32).toNat)
                    (g_nx, tk_nx, sn_nx, ci + 1#32, ()) mn (by rw [hci1]; omega) ?_
                  exact ⟨rfl, by rw [hci1]; omega, tmpi, lmn, mclrn, wsortn, scrn, hg1, hg2, hsn_n,
                    hti, hlmn, hmcn, hwsn, hscn, hpn, hhn, hsqn, hcai, hbn,
                    (fun h => by
                      have h' := congrArg BitVec.toNat h; rw [hci1] at h'; cases h'),
                    hsvn, hmn⟩) ?_
          · intro Jnext hJnext
            exact ae_ci_branch_wp (tick_lim := tick_lim) (tk_i := tk_i) hwb hcb hlen hwt husz3
              husz_maxA hmaxA husz_cv hg_le hg_cap hws2_nd hws2_lt hent hisel_lt hisel_cv hlhs_ws
              hg_c1 hg_c2 hg_room_nat hsn_le hti hlmi hmci hwsi hscri hprei hhii hseqi hbi hci0
              hsurvi hmi hci_exit hJnext
      · ftactic => exact hci_exit
      · ftactic => exact hci_exit
      · ftactic => exact hci_exit
  · intro _ Lc _ hLc
    sym =>
      fsteps
      ftactic =>
        exact hLc ncand.toNat (g_len, h.res_sz, 0#32, 0#32, ()) ms
          ⟨rfl, Nat.zero_le _, tmps, lm1, mclrs, vs.wsort, vs.scratch_buf, Nat.le_refl _, hg_le,
            Nat.zero_le _, hts, hlml1, hmcs, hwsortl, hsl, fun _ _ => rfl, fun _ _ => rfl, hseq,
            hcas, hbit0_ok, fun _ => ⟨rfl, fun k hk => hpre1 k hk⟩,
            fun _ h => absurd h (Nat.not_lt_zero _), hms⟩

private def aePostSortExpr {V : Ty → Type} {L : List Ty → Type}
    (scr base mclr wsort wvec wstk lm tmpl nlits g_cap tick_lim : V i64)
    (ncand usz arity : V i32) (g_len rsz : V i64) (Jp : L [i64, i64]) : Expr V L [i64] :=
  aeCmp32 .ugt (.var ncand) (.imm (0 : BitVec 32)) fun hpos =>
  .jnz (.var hpos) (
    aeL2 (.udiv 32) (.var ncand) (.imm (3 : BitVec 32)) fun g3 =>
    aeShellSortBody g3 ncand tmpl mclr (
      aeCiLoopExpr scr base mclr wsort wvec wstk lm tmpl nlits g_cap tick_lim ncand usz
        arity g_len rsz Jp)
  ) (.jump Jp (.var g_len, (.var rsz, ())))

private theorem ae_post_sort_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA alen : Nat} {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {hp tick_lim g_len g_cap nlits : BitVec 64} {usz ncand arity : BitVec 32}
    {tmp1 mclr1 : List (BitVec 32)} {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Jp : Cont [i64, i64]}
    (hnlits : nlits = BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat))
    (harity : arity = usz - 1#32)
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hwsortl : vs.wsort.length = 2 * h.max_vars.toNat)
    (htl1 : tmp1.length = h.max_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hmclrl1 : mclr1.length = h.max_vars.toNat)
    (hca1 : aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat)
    (hmk1 : aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat lm1)
    (hbit0_ok : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1)
    (hpre1 : ∀ k, k < usz.toNat → lm1[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hm1 : (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1)
    (hJp : ∀ xs m,
      (match xs with
       | (ret, _tk, ()) => aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R ret h.res_sz m) →
      Jp xs m) :
    wp Γ Q X (aePostSortExpr h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec h.watch_stk
      h.lit_mark h.tmp_lits nlits g_cap tick_lim ncand usz arity g_len h.res_sz Jp) m1 := by
  unfold aePostSortExpr
  dsimp only [aeCmp32, aeL2]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnc_pos : 0 < ncand.toNat := by bv_omega
        refine ae_shell_sort_body_wp hwb husz_cv htl1 hmclrl1 hnc_pos hnc_le hca1 hm1 ?_
        intro tmps mclrs ms hts hmcs hcas hms
        exact ae_ci_loop_wp (g_cap := g_cap) (tick_lim := tick_lim) hnlits harity hwb hcb hlen
          hwt husz3 husz_maxA hmaxA husz_cv hnc_le hg_le hg_cap hws2_nd hws2_lt hent hseq hsl
          hwsortl hts hlml1 hmcs hcas hbit0_ok hpre1 hms hJp
    · ftactic =>
        exact ⟨Nat.le_refl _, hg_le, tmp1, lm1, mclr1, vs.wsort, vs.scratch_buf, htl1, hlml1,
          hmclrl1, hwsortl, hsl, fun _ _ => rfl, fun _ _ => rfl, hseq, hmk1, hm1⟩

private theorem ae_after_phase1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {maxA alen : Nat} {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {vs : ArrVals} {hp tick_lim g_len g_cap nlits : BitVec 64} {usz ncand arity : BitVec 32}
    {tmp1 mclr1 : List (BitVec 32)} {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hnlits : nlits = BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat))
    (harity : arity = usz - 1#32)
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hwsortl : vs.wsort.length = 2 * h.max_vars.toNat)
    (htl1 : tmp1.length = h.max_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hmclrl1 : mclr1.length = h.max_vars.toNat)
    (hca1 : aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat)
    (hmk1 : aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat lm1)
    (hbit0_ok : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1)
    (hpre1 : ∀ k, k < usz.toNat → lm1[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hm1 : (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1)
    (hQ : ∀ ret rsz' tmp' lm' mclr' wsort' scr' m',
      let h' := h.set_res_sz rsz'
      let vs' := ((((vs.set .tmp_lits tmp').set .lit_mark lm').set .min_clr mclr').set
        .wsort wsort').set .scratch_buf scr'
      ArrLensOk h' congExtractAndArrs vs' → CongLitMarksClear h'.max_vars.toNat lm' →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx, idx < g_len.toNat → scr'[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractAndArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun (_Jp, ()) =>
        .cons (fun (ret, (ticks, ())) =>
          aeCleanAndRetExpr hp ret ticks h.work_stk2 h.lit_mark usz) .nil)
      fun (Jp, ()) =>
        aePostSortExpr h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec h.watch_stk
          h.lit_mark h.tmp_lits nlits g_cap tick_lim ncand usz arity g_len h.res_sz Jp) m1 := by
  refine wp_join_group (ts := [i64, i64]) (fun (ret, ticks, ()) mp =>
      aeCiOut maxA hp F_cur h vs usz.toNat g_len g_cap R ret h.res_sz mp) ?_ ?_
  · rintro _ ⟨ret, ticks, ⟨⟩⟩ mp ⟨hrl, hrg, tmpc, lmc, mclrc, wsortc, scrc,
        htc, hlmc, hmcc, hwsc, hscrc, hpre_c, hhi_c, hseqc, hmkc, hmc⟩
    rw [Blocks.get_here]
    exact ae_clean_and_ret_wp (Γ := Γ) (Q := Q) (X := X) (ticks := ticks) hwb hlen husz_cv
      hws2_lt hws2_nd hrl hrg htc hlmc hmcc hwsc hscrc hpre_c hhi_c hseqc hmkc hmc hQ
  · intro Jp hJp
    exact ae_post_sort_wp (Γ := Γ) (Q := Q) (X := X) (g_cap := g_cap) (tick_lim := tick_lim)
      hnlits harity hwb hcb hlen hwt husz3 husz_maxA hmaxA husz_cv hnc_le hg_le hg_cap hws2_nd
      hws2_lt hent hseq hsl hwsortl htl1 hlml1 hmclrl1 hca1 hmk1 hbit0_ok hpre1 hm1 hJp

public theorem kissat_congruence_extract_and_clause_wp {Γ : Env} :
    ∀ args m Q X, congExtractAndClauseSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_and_clause_body args m Q X := by
  rintro ⟨hp, usz, g_len, g_cap, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨maxA, F_cur, h, alen, ar, vs, R, hmaxA, hwb, hcb, hlen, hwt, hlm_clr, husz3, husz_maxA,
      husz_cv, hg_le, hg_cap, hseq, hws2_lt, hws2_nd, hent, hm0, hQ⟩
  have hmxs := hwb.max_vars_lt
  have hscr_lt := hcb.scratch_cap_lt
  unfold dimacsBound at hmxs hscr_lt
  have hcv_le := hwb.cur_vars_le
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hwsortl : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have htl0 : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hmclrl0 : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have h_id : h.set_res_sz h.res_sz = h := by cases h; rfl
  have hvs_id : (((((vs.set .tmp_lits vs.tmp_lits).set .lit_mark vs.lit_mark).set
      .min_clr vs.min_clr).set .wsort vs.wsort).set .scratch_buf vs.scratch_buf) = vs := by
    cases vs; rfl
  have hret_early : Q (g_len, ()) m0 := by
    have hq := hQ g_len h.res_sz vs.tmp_lits vs.lit_mark vs.min_clr vs.wsort vs.scratch_buf m0
      (by rw [h_id, hvs_id]; exact hlen) (by rw [h_id]; exact hlm_clr)
      (Nat.le_refl _) hg_le (fun _ _ => rfl) (fun _ _ => rfl) hseq
      (by rw [h_id, hvs_id]; exact hm0)
    exact hq
  dsimp only [Func.wp, kissat_congruence_extract_and_clause_body]
  sym =>
    fsteps_nogrp
    · ftactic => exfalso; have : congAndArityMax = 1000000 := rfl; bv_omega
    · ftactic => exact hret_early
    · ftactic =>
        have husz_u31 : usz.toNat < 2 ^ 31 := by have : congAndArityMax = 1000000 := rfl; omega
        have hsub1 : (2 ^ 64 - g_len.toNat + g_cap.toNat) % 2 ^ 64 = g_cap.toNat - g_len.toNat := by
          omega
        have hsub2 :
            (BitVec.toNat (2 : BitVec 64) +
              (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + usz.toNat) % 2 ^ 32) % 2 ^ 64 =
            2 + (usz.toNat - 1) := by
          have : BitVec.toNat (2 : BitVec 64) = 2 := rfl
          have : BitVec.toNat (1 : BitVec 32) = 1 := rfl
          omega
        rw [hsub1, hsub2] at hc
        have hg_room : g_len.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat := by omega
        have hnot_inv0 : aeMarkInv h.max_vars.toNat vs.work_stk2 usz.toNat vs.lit_mark ∧
            aeBit1Pre h.max_vars.toNat vs.work_stk2 0 vs.lit_mark :=
          ⟨fun l hl hne => absurd (hlm_clr l hl) hne, fun _ h => absurd h (Nat.not_lt_zero _),
            fun l hl => Or.inl (hlm_clr l hl)⟩
        refine wp_loop_inv (ts := [i32, i32]) (fun (ncand, mi, ()) m1 =>
            aePhase1Inv hp h vs usz R mi ncand m1)
          (fun (_, mi, ()) _ => usz.toNat - mi.toNat) ?_ ?_
        · intro J1 hJ1
          sym =>
            fsteps
            ftactic =>
              exact ⟨Nat.zero_le _, Nat.zero_le _, vs.tmp_lits, vs.lit_mark, vs.min_clr, htl0,
                hlml, hmclrl0, hnot_inv0.1, hnot_inv0.2, fun _ h => absurd h (Nat.not_lt_zero _),
                by rwa [← ae_mem_init]⟩
        · rintro J1 ⟨ncand, mi, ⟨⟩⟩ m1 hinv ih1
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp1 := ae_phase1_step_wp (Γ := Γ) (Q := Q) (X := X) hwb hlen husz_cv
                  hws2_lt hinv (by assumption)
                  (fun ncand' mi' m' hdec hinv' => ih1 (ncand', mi', ()) m' hdec hinv')
                rw [show (usz - 1 : BitVec 32) = usz - 1#32 from rfl] at *
                dsimp only [aePhase1StepExpr, aeL1, aeL2, aeCmp32, aeLd32, aeLd32Idx,
                  aeSt32] at hp1
                dsimp only
                exact hp1
            · ftactic =>
                obtain ⟨hm_le, hnc_le, tmp1, lm1, mclr1, htl1, hlml1, hmclrl1, hmk1, hpre1, hca1,
                  hm1⟩ := hinv
                have hm_eq : mi = usz := BitVec.eq_of_toNat_eq (by bv_omega)
                subst mi
                have hbit0_ok : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lm1 :=
                  ⟨hmk1, fun k hk => by rw [hpre1.1 k hk]; decide, fun l hl => by
                    rcases hpre1.2 l hl with h | h <;> rw [h] <;> decide⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hap := ae_after_phase1_wp (Γ := Γ) (Q := Q) (X := X) (g_cap := g_cap)
                      (tick_lim := tick_lim)
                      (nlits := h.cur_vars <<< 1#64) (arity := usz - 1#32)
                      (by rw [BitVec.ofNat_toNat]; rfl)
                      rfl
                      hwb hcb hlen hwt husz3 husz_maxA hmaxA husz_cv
                      hnc_le hg_le hg_cap hws2_nd hws2_lt hent hseq hsl hwsortl htl1 hlml1
                      hmclrl1 hca1 hmk1 hbit0_ok (fun k hk => hpre1.1 k hk) hm1 hQ
                    dsimp only [aeCleanAndRetExpr, aePostSortExpr, aeShellSortBody, aeCiLoopExpr,
                      aeCiBranchExpr, aeLdWvec, aeEmitGateExpr, aeCizScanExpr, aeCinzStepExpr,
                      aeCinzScanKExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd32, aeSt32,
                      aeSt32Idx, aeLd8, aeByteAndEq] at hap
                    have hz : (0 : BitVec 32) = 0#32 := rfl
                    have h1 : (1 : BitVec 32) = 1#32 := rfl
                    simp only [hz, h1] at hap
                    exact hap

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
