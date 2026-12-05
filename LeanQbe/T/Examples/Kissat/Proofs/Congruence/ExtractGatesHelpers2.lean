/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Init & Pass-0 Step Proofs for `kissat_congruence_extract_gates`
(`Proofs.Congruence.ExtractGatesHelpers2`)

Small-footprint FrameCalc proofs (`0` `FullMem`, `0` `Proof.*`) for:
1. `eg_init_wp`: zeroing `tarjan_reach[0 ..< 2 * cur_vars)` and initializing hash table.
2. `eg_pass0_ht_wp`: open-addressed hash-table insertion step.
3. `eg_pass0_cas9_ht_wp`: CAS-9 literal sorting, `tarjan_reach` counts, and HT insert.
4. `eg_pass0_c5_step_wp` and `eg_pass0_wp`: full Pass-0 arena scan loop.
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

/-! ## 1. Shared Compact IR Builders -/

@[expose] public def egL1 {V : Ty → Type} {L : List Ty → Type} {r s : Ty}
    (c : OpCode [r] [s]) (a : Arg V r) (k : V s → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [r], code := c, args := (a, ()) } fun (x, ()) => k x

@[expose] public def egL2 {V : Ty → Type} {L : List Ty → Type} {r1 r2 s : Ty}
    (c : OpCode [r1, r2] [s]) (a : Arg V r1) (b : Arg V r2)
    (k : V s → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [r1, r2], code := c, args := (a, (b, ())) } fun (x, ()) => k x

@[expose] public def egCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (a b : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [i32, i32], code := .cmp op i32 .bool (by decide), args := (a, (b, ())) }
    fun (x, ()) => k x

@[expose] public def egCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (a b : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ { sig := [i64, i64], code := .cmp op i64 .bool (by decide), args := (a, (b, ())) }
    fun (x, ()) => k x

private theorem eg_arrset_rest_set_tr (h : FullHdr) (vs : ArrVals) (tr : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .tarjan_reach tr) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_arrset_rest_set_scr (h : FullHdr) (vs : ArrVals) (scr : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .scratch_buf scr) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_scan_set_tr (h : FullHdr) (vs : ArrVals) (tr : List (BitVec 32)) :
    eg_scan_mem h (vs.set .tarjan_reach tr) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      array (t := i32) h.tarjan_reach tr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem
  rw [eg_arrset_rest_set_tr]
  rfl

private theorem eg_scan_set_scr (h : FullHdr) (vs : ArrVals) (scr : List (BitVec 32)) :
    eg_scan_mem h (vs.set .scratch_buf scr) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf scr ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem
  rw [eg_arrset_rest_set_scr]
  rfl

@[expose] public def egLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (base idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  egL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun off =>
  egL2 (.add i64) (.var base) (.var off) fun ptr => .load i32 (.var ptr) k

@[expose] public def egLd8 {V : Ty → Type} {L : List Ty → Type}
    (base : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.zext 32 64) (.var idx) fun i64v =>
  egL2 (.add i64) (.var base) (.var i64v) fun ptr => .load i8 (.var ptr) k

@[expose] public def egSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  egL1 (.sext 8 32) (.var x) fun b =>
  egL1 (.sext 8 32) (.var a) fun c => egCmp32 op (.var b) (.var c) k

/-! ## 2. Initialization (`eg_init_wp`) -/

@[expose] public def egInitExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g_cap lcnt scr nlits : V i64)
    (k : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun (Jl, ()) => .cons (fun (li, ()) =>
    egCmp64 .ult (.var li) (.var nlits) fun cl => .jnz (.var cl) (
      egL2 (.mul i64) (.var li) (.imm (4 : BitVec 64)) fun off =>
      egL2 (.add i64) (.var lcnt) (.var off) fun ptr =>
      .store (t := i32) (.imm (0 : BitVec 32)) (.var ptr) (
      egL2 (.add i64) (.var li) (.imm (1 : BitVec 64)) fun li1 => .jump Jl (.var li1, ()))) (
    .group (sig := [[i64]]) (fun (_Jm, ()) => .cons (fun (ht_max, ()) =>
      .group (sig := [[i64, i64]]) (fun (_Jsz, ()) => .cons k .nil) fun (Js, ()) =>
      egCmp64 .uge (.var ht_max) (.imm (64 : BitVec 64)) fun c64 => .jnz (.var c64) (
        egL2 (.add i64) (.var hp) (.imm (488 : BitVec 64)) fun pnir =>
        .load i64 (.var pnir) fun nir =>
        egL2 (.add i64) (.var nir) (.imm (16 : BitVec 64)) fun n16 =>
        egL2 (.mul i64) (.var n16) (.imm (3 : BitVec 64)) fun tgt =>
        .group (sig := [[i64]]) (fun (Jd, ()) => .cons (fun (ht_sz, ()) =>
          .group (sig := [[]]) (fun (_Jh, ()) => .cons (fun () =>
            egL2 (.mul i64) (.var ht_sz) (.imm (3 : BitVec 64)) fun sz3 =>
            egL1 (.sext 32 64) (.imm (2 : BitVec 32)) fun s2 =>
            egL2 (.lshr i64) (.var sz3) (.var s2) fun ht_lim =>
            .group (sig := [[i64]]) (fun (Jhi, ()) => .cons (fun (hi, ()) =>
              egCmp64 .ult (.var hi) (.var ht_sz) fun chi => .jnz (.var chi) (
                egL2 (.add i64) (.var g_cap) (.var hi) fun hidx =>
                egL2 (.mul i64) (.var hidx) (.imm (4 : BitVec 64)) fun hoff =>
                egL2 (.add i64) (.var scr) (.var hoff) fun hptr =>
                .store (t := i32) (.imm (4294967295 : BitVec 32)) (.var hptr) (
                egL2 (.add i64) (.var hi) (.imm (1 : BitVec 64)) fun hi1 =>
                .jump Jhi (.var hi1, ()))) (
              .jump Js (.var ht_sz, (.var ht_lim, ())))) .nil) fun (Jhi, ()) =>
            .jump Jhi (.imm (0 : BitVec 64), ())) .nil) fun (Jh, ()) =>
          egL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun s1 =>
          egL2 (.shl i64) (.var ht_sz) (.var s1) fun sz2 =>
          egCmp64 .ule (.var sz2) (.var ht_max) fun c1 => .jnz (.var c1) (
            egCmp64 .ult (.var ht_sz) (.var tgt) fun c2 => .jnz (.var c2) (
              egL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun s1' =>
              egL2 (.shl i64) (.var ht_sz) (.var s1') fun sz2' =>
              .jump Jd (.var sz2', ())) (
            .jump Jh ())) (.jump Jh ())) .nil) fun (Jd, ()) =>
        .jump Jd (.imm (64 : BitVec 64), ())) (
      .jump Js (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), ())))) .nil) fun (Jm, ()) =>
    egL2 (.add i64) (.var hp) (.imm (928 : BitVec 64)) fun psc =>
    .load i64 (.var psc) fun scap =>
    egCmp64 .ugt (.var scap) (.var g_cap) fun cgt => .jnz (.var cgt) (
      egL2 (.add i64) (.var hp) (.imm (928 : BitVec 64)) fun psc' =>
      .load i64 (.var psc') fun scap' =>
      egL2 (.sub i64) (.var scap') (.var g_cap) fun df =>
      .jump Jm (.var df, ())) (
    .jump Jm (.imm (0 : BitVec 64), ())))) .nil) fun (Jl, ()) =>
  .jump Jl (.imm (0 : BitVec 64), ())

public theorem eg_init_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 : ArrVals} {hp g_start g_cap nlits : BitVec 64}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (inv1 : EgInv F0 F_cur h vs1)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hnl : nlits.toNat = 2 * h.cur_vars.toNat)
    (hseq0 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs1.scratch_buf g_start.toNat 0)
    (hm1 : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs1 ⋆ R) m1)
    (hK : ∀ vs2 (p_sz : Tup Val [i64, i64]) m2,
      EgInv F0 F_cur h vs2 →
      vs2.arena = vs1.arena → vs2.values = vs1.values →
      vs2.watch_vec = vs1.watch_vec → vs2.watch_stk = vs1.watch_stk →
      vs2.work_stk1 = vs1.work_stk1 → vs2.work_stk2 = vs1.work_stk2 →
      vs2.red_refs = vs1.red_refs →
      CongClHtInv h vs2 g_cap.toNat p_sz.1.toNat →
      (64 ≤ p_sz.1.toNat →
        p_sz.2.1.toNat < p_sz.1.toNat ∧
        p_sz.1.toNat ≤ egHtEmptyCnt vs2.scratch_buf g_cap.toNat p_sz.1.toNat) →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs2.scratch_buf g_start.toNat 0 →
      (∀ idx < g_start.toNat, vs2.scratch_buf[idx]? = vs1.scratch_buf[idx]?) →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs2 ⋆ R) m2 →
      wp Γ Q X (k p_sz) m2) :
    wp Γ Q X (egInitExpr hp g_cap h.tarjan_reach h.scratch_buf nlits k) m1 := by
  have hmx := inv1.bounds.max_vars_lt; have hsc := inv1.caps.scratch_cap_lt
  unfold dimacsBound at hmx hsc
  have hcv_le := inv1.bounds.cur_vars_le
  have htrl : vs1.tarjan_reach.length = 2 * h.max_vars.toNat :=
    inv1.arr_lens .tarjan_reach (by decide)
  have hscrl : vs1.scratch_buf.length = h.scratch_cap.toNat :=
    inv1.arr_lens .scratch_buf (by decide)
  unfold egInitExpr; dsimp only [egL1, egL2, egCmp64]
  refine wp_loop_inv (ts := [i64])
    (fun (li, ()) ml => li.toNat ≤ 2 * h.cur_vars.toNat ∧ ∃ tr' : List (BitVec 32),
      tr'.length = 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs (vs1.set .tarjan_reach tr') ⋆ R) ml)
    (fun (li, ()) _ => 2 * h.cur_vars.toNat - li.toNat) ?_ ?_
  · intro Jl hJl
    sym =>
      fsteps
      ftactic =>
        exact ⟨Nat.zero_le _, vs1.tarjan_reach, htrl, by
          rwa [show vs1.set .tarjan_reach vs1.tarjan_reach = vs1 by cases vs1; rfl]⟩
  · rintro Jl ⟨li, ⟨⟩⟩ ml ⟨hli_le, tr', htrl', hml⟩ ihl
    rw [Blocks.get_here]
    have hml_s := hml
    rw [eg_mem_eq_scan, eg_scan_set_tr] at hml_s
    have hli_lt_or : li.toNat < 2 * h.cur_vars.toNat → li.toNat < tr'.length := fun _ => by omega
    have hidx_tr : (li * 4#64).toNat / 4 = li.toNat := idx_mul4_div4 (by omega)
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hli_lt : li.toNat < 2 * h.cur_vars.toNat := by bv_omega
          have hli1 : (li + 1 : BitVec 64).toNat = li.toNat + 1 := eg_bv64_add1_lt (by omega)
          rw [hli1]; omega
      · ftactic =>
          have hli_lt : li.toNat < 2 * h.cur_vars.toNat := by bv_omega
          have hli1 : (li + 1 : BitVec 64).toNat = li.toNat + 1 := eg_bv64_add1_lt (by omega)
          rename_i m_pk pk1 pk1_h _ hm_pk
          rw [pk1_h] at hm_pk
          have hset_eq : tr'.set ((li * 4#64).toNat / 4) 0#32 = tr'.set li.toNat 0#32 := by
            rw [hidx_tr]
          refine ⟨by rw [hli1]; omega, tr'.set li.toNat 0#32, by simp [htrl'], ?_⟩
          rw [eg_mem_eq_scan, eg_scan_set_tr]
          simpa only [sep_assoc, hset_eq] using hm_pk
      · ftactic =>
          clear hml_s
          have hli_ge : ¬ li.toNat < 2 * h.cur_vars.toNat := by bv_omega
          let vs_tr := vs1.set .tarjan_reach tr'
          have inv_tr : EgInv F0 F_cur h vs_tr := egInv_with_tr inv1 htrl'
          refine wp_join_group (ts := [i64])
            (fun (ht_max, ()) mm => mm = ml ∧ ht_max.toNat = h.scratch_cap.toNat - g_cap.toNat)
            ?_ ?_
          · rintro _ ⟨ht_max, ⟨⟩⟩ mm ⟨hmm, hmax_eq⟩; subst mm
            rw [Blocks.get_here]
            refine wp_join_group (ts := [i64, i64])
              (fun (ht_sz, ht_lim, ()) m2 => ∃ scr' : List (BitVec 32),
                scr'.length = h.scratch_cap.toNat ∧
                CongClHtInv h (vs_tr.set .scratch_buf scr') g_cap.toNat ht_sz.toNat ∧
                (64 ≤ ht_sz.toNat →
                  ht_lim.toNat < ht_sz.toNat ∧
                  ht_sz.toNat ≤ egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat) ∧
                CongGateSeqOk 64 F_cur h.cur_vars.toNat scr' g_start.toNat 0 ∧
                (∀ idx < g_start.toNat, scr'[idx]? = vs_tr.scratch_buf[idx]?) ∧
                (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs (vs_tr.set .scratch_buf scr') ⋆ R)
                  m2) ?_ ?_
            · rintro _ ⟨ht_sz, ht_lim, ⟨⟩⟩ m2 ⟨scr', hscrl', hcl', hlim', hseq', hpref', hm2⟩
              rw [Blocks.get_here]
              let vs2 := vs_tr.set .scratch_buf scr'
              exact hK vs2 (ht_sz, ht_lim, ()) m2 (egInv_with_scr inv_tr hscrl')
                rfl rfl rfl rfl rfl rfl rfl hcl' hlim' hseq' hpref' hm2
            · intro Jsz hJsz
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hm64 : 64 ≤ ht_max.toNat := by assumption
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_loop_inv (ts := [i64])
                          (fun (ht_sz, ()) md => md = ml ∧ 64 ≤ ht_sz.toNat ∧
                            ht_sz.toNat ≤ ht_max.toNat ∧ ∃ p : Nat, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p)
                          (fun (ht_sz, ()) _ => ht_max.toNat - ht_sz.toNat) ?_ ?_
                        · intro Jd hJd
                          sym =>
                            fsteps
                            ftactic => exact ⟨rfl, by decide, hm64, 6, by decide, rfl⟩
                        · rintro Jd ⟨ht_sz, ⟨⟩⟩ md ⟨hmd, h64, hle, p, hp6, hp_eq⟩ ihd
                          subst md; rw [Blocks.get_here]
                          refine wp_join_group (ts := []) (fun () mh => ml = mh) ?_ ?_
                          · rintro _ ⟨⟩ mh hmh; subst mh; rw [Blocks.get_here]
                            obtain ⟨hlim_eq, hlim_lt⟩ := eg_ht_lim_lt h64 (by omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_loop_inv (ts := [i64])
                                  (fun (hi, ()) mh => hi.toNat ≤ ht_sz.toNat ∧
                                    ∃ scr_h : List (BitVec 32),
                                      scr_h.length = h.scratch_cap.toNat ∧
                                      (∀ idx < g_start.toNat,
                                        scr_h[idx]? = vs_tr.scratch_buf[idx]?) ∧
                                      (∀ idx < hi.toNat,
                                        scr_h[g_cap.toNat + idx]? = some 0xFFFFFFFF#32) ∧
                                      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs
                                        (vs_tr.set .scratch_buf scr_h) ⋆ R) mh)
                                  (fun (hi, ()) _ => ht_sz.toNat - hi.toNat) ?_ ?_
                                · intro Jhi hJhi
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact ⟨Nat.zero_le _, vs_tr.scratch_buf, hscrl,
                                        (fun _ _ => rfl), (fun _ h => absurd h (Nat.not_lt_zero _)),
                                        by rwa [show vs_tr.set .scratch_buf vs_tr.scratch_buf =
                                          vs_tr by cases vs_tr; rfl]⟩
                                · rintro Jhi ⟨hi, ⟨⟩⟩ mh
                                    ⟨hhi_le, scr_h, hshl, hpref_h, hfill_h, hmh⟩ ihhi
                                  rw [Blocks.get_here]
                                  have hmh_s := hmh
                                  rw [eg_mem_eq_scan, eg_scan_set_scr] at hmh_s
                                  dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hhi_lt : hi.toNat < ht_sz.toNat := by assumption
                                        have hhi1 : (hi + 1 : BitVec 64).toNat = hi.toNat + 1 :=
                                          eg_bv64_add1_lt (by omega)
                                        rw [hhi1]; omega
                                    · ftactic =>
                                        have hhi_lt : hi.toNat < ht_sz.toNat := by assumption
                                        have hidx_eq :
                                            (g_cap + hi).toNat = g_cap.toNat + hi.toNat := by
                                          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                        have hhi1 : (hi + 1 : BitVec 64).toNat = hi.toNat + 1 :=
                                          eg_bv64_add1_lt (by omega)
                                        have hidx4 : ((g_cap + hi) * 4#64).toNat / 4 =
                                            g_cap.toNat + hi.toNat := by
                                          rw [BitVec.toNat_mul,
                                            show (4#64 : BitVec 64).toNat = 4 from rfl,
                                            hidx_eq, Nat.mod_eq_of_lt (by omega)]
                                          omega
                                        rename_i m_pk pk1 pk1_h _ hm_pk
                                        rw [pk1_h] at hm_pk
                                        let scr' := scr_h.set (g_cap.toNat + hi.toNat)
                                          0xFFFFFFFF#32
                                        have hset_eq :
                                            scr_h.set (((g_cap + hi) * 4#64).toNat / 4)
                                              0xFFFFFFFF#32 = scr' := by rw [hidx4]
                                        refine ⟨by rw [hhi1]; omega, scr',
                                          by simp [scr', hshl],
                                          fun idx hidx => by
                                            rw [List.getElem?_set_ne (by omega)]
                                            exact hpref_h idx hidx,
                                          fun idx hidx => by
                                            by_cases hcur : idx = hi.toNat
                                            · subst hcur; rw [List.getElem?_set_self (by omega)]
                                            · rw [List.getElem?_set_ne (by omega)]
                                              exact hfill_h idx (by omega), ?_⟩
                                        rw [eg_mem_eq_scan, eg_scan_set_scr]
                                        simpa only [sep_assoc, hset_eq] using hm_pk
                                    · ftactic =>
                                        clear hmh_s
                                        have hhi_eq : hi.toNat = ht_sz.toNat := by bv_omega
                                        have hfill_all : ∀ idx < ht_sz.toNat,
                                            scr_h[g_cap.toNat + idx]? = some 0xFFFFFFFF#32 :=
                                          fun idx hidx => hfill_h idx (hhi_eq ▸ hidx)
                                        have hcnt_all : egHtEmptyCnt scr_h g_cap.toNat ht_sz.toNat =
                                            ht_sz.toNat := eg_ht_empty_init hfill_all
                                        have hcl_ok : CongClHtInv h (vs_tr.set .scratch_buf scr_h)
                                            g_cap.toNat ht_sz.toNat := fun _ =>
                                          ⟨by omega, ⟨p, hp6, hp_eq⟩,
                                            ⟨0, by omega, hfill_all 0 (by omega)⟩,
                                            fun idx hidx => by
                                              dsimp only [ArrVals.set]
                                              rw [hfill_all idx hidx, Option.getD_some]
                                              exact Or.inl rfl⟩
                                        have hseq' : CongGateSeqOk 64 F_cur h.cur_vars.toNat scr_h
                                            g_start.toNat 0 :=
                                          congGateSeqOk_frame_slice (fun idx _ h => hpref_h idx h)
                                            hseq0
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            exact ⟨scr_h, hshl, hcl_ok,
                                              fun _ => ⟨hlim_lt, by omega⟩, hseq', hpref_h, hmh⟩
                          · intro Jh hJh
                            dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hc_le : (ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat := by
                                    assumption
                                  have hsh1 : (ht_sz <<< (1 : Nat)).toNat = 2 * ht_sz.toNat :=
                                    bv64_shl1_toNat (by omega)
                                  rw [hsh1] at hc_le ⊢; omega
                              · ftactic =>
                                  have h2le_bv : (ht_sz <<< (1 : Nat)).toNat ≤ ht_max.toNat := by
                                    assumption
                                  have hsh1 : (ht_sz <<< (1 : Nat)).toNat = 2 * ht_sz.toNat :=
                                    bv64_shl1_toNat (by omega)
                                  have h2le : 2 * ht_sz.toNat ≤ ht_max.toNat := by
                                    rwa [hsh1] at h2le_bv
                                  exact ⟨rfl, by rw [hsh1]; omega, by rw [hsh1]; exact h2le,
                                    p + 1, by omega, by rw [hsh1, hp_eq, Nat.pow_succ]; omega⟩
                              · ftactic => exact rfl
                              · ftactic => exact rfl
                · ftactic =>
                    exact ⟨vs_tr.scratch_buf, hscrl, fun h => absurd h (by decide),
                      fun h => absurd h (by decide), hseq0, (fun _ _ => rfl), by
                        rwa [show vs_tr.set .scratch_buf vs_tr.scratch_buf =
                          vs_tr by cases vs_tr; rfl]⟩
          · intro Jm hJm
            dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hdf :
                      (h.scratch_cap - g_cap).toNat = h.scratch_cap.toNat - g_cap.toNat := by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hgcap)]
                  exact ⟨rfl, hdf⟩
              · ftactic =>
                  have hle : h.scratch_cap.toNat ≤ g_cap.toNat := by bv_omega
                  exact ⟨rfl, by change 0 = _; omega⟩

/-! ## 3. Hash-Table Insert, CAS-9 Sort & Pass-0 Step (`eg_pass0_ht_wp`, `eg_pass0_cas9_ht_wp`) -/

@[expose] public def egPass0HtExpr {V : Ty → Type} {L : List Ty → Type}
    (ht_off ht_sz p slot0 ht_cnt scr : V i64) (J : L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun (Js, ()) => .cons (fun (slot, ()) =>
    egL2 (.add i64) (.var ht_off) (.var slot) fun v1 =>
    egLd32Idx scr v1 fun ld =>
    egCmp32 .ne (.var ld) (.imm (4294967295 : BitVec 32)) fun v4 =>
    .jnz (.var v4) (
      egL2 (.add i64) (.var slot) (.imm (1 : BitVec 64)) fun v5 =>
      egL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun v6 =>
      egL2 (.and i64) (.var v5) (.var v6) fun v7 =>
      .jump Js (.var v7, ())) (
      egL2 (.add i64) (.var ht_off) (.var slot) fun w1 =>
      egL2 (.mul i64) (.var w1) (.imm (4 : BitVec 64)) fun w2 =>
      egL2 (.add i64) (.var scr) (.var w2) fun w3 =>
      egL1 (.trunc 64 32) (.var p) fun p32 =>
      .store (t := i32) (.var p32) (.var w3) (
      egL2 (.add i64) (.var ht_cnt) (.imm (1 : BitVec 64)) fun hc1 =>
      .jump J (.var hc1, ())))) .nil) fun (Js, ()) => .jump Js (.var slot0, ())

public theorem eg_pass0_ht_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals} {hp g_start g_cap ht_sz p ht_cnt ht_lim slot0 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont [i64]}
    (inv0 : EgInv F0 F_cur h vs0)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (h64 : 64 ≤ ht_sz.toNat) (hcnt_lim : ht_cnt.toNat < ht_lim.toNat)
    (hlim_sz : ht_lim.toNat < ht_sz.toNat) (hslot0 : slot0.toNat < ht_sz.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hht : CongClHtInv h vs0 g_cap.toNat ht_sz.toNat)
    (hemp : ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp)
    (hJ : ∀ scr' m',
      scr'.length = h.scratch_cap.toNat →
      (∀ idx < g_start.toNat, scr'[idx]? = vs0.scratch_buf[idx]?) →
      CongClHtInv h (vs0.set .scratch_buf scr') g_cap.toNat ht_sz.toNat →
      ht_sz.toNat ≤ (ht_cnt + 1#64).toNat + egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs (vs0.set .scratch_buf scr') ⋆ R) m' →
      J (ht_cnt + 1#64, ()) m') :
    wp Γ Q X (egPass0HtExpr g_cap ht_sz p slot0 ht_cnt h.scratch_buf J) mp := by
  have hsc := inv0.caps.scratch_cap_lt; have hac := inv0.bounds.arena_cap_lt
  unfold dimacsBound at hsc hac
  have hscrl : vs0.scratch_buf.length = h.scratch_cap.toNat :=
    inv0.arr_lens .scratch_buf (by decide)
  have hale := inv0.bounds.arena_len_le
  obtain ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, ⟨e, he_lt, he_empty⟩, hrefs⟩ := hht h64
  have hcnt1 : (ht_cnt + 1#64).toNat = ht_cnt.toNat + 1 := eg_bv64_add1_lt (by omega)
  have hwf := (inv0.arena_inv.refs_wf p.toNat hp_ref).1
  have hp_tr : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
  unfold egPass0HtExpr; dsimp only [egL1, egL2, egCmp32, egLd32Idx]
  refine wp_loop_inv (ts := [i64])
    (fun (slot, ()) ms => ms = mp ∧ slot.toNat < ht_sz.toNat)
    (fun (slot, ()) _ => (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat) ?_ ?_
  · intro Js hJs
    sym => fsteps; ftactic => exact ⟨rfl, hslot0⟩
  · rintro Js ⟨slot, ⟨⟩⟩ ms ⟨hms, hsl_lt⟩ ihs
    subst ms; rw [Blocks.get_here]; dsimp only
    have hidx_raw : (g_cap.toNat + slot.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
        g_cap.toNat + slot.toNat := by
      rw [Nat.mod_eq_of_lt (by omega), show (4 : Nat) % 2 ^ 64 = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hidx_arr : g_cap.toNat + slot.toNat < vs0.scratch_buf.length := by omega
    have hmp_s := hmp
    rw [eg_mem_eq_scan] at hmp_s; unfold eg_scan_mem at hmp_s
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne_e : slot.toNat ≠ e := fun heq => by
            have hget := he_empty
            rw [← heq, List.getElem?_eq_getElem hidx_arr] at hget
            have heq_ld :
                vs0.scratch_buf[(g_cap.toNat + slot.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                  4]'(by rw [hidx_raw]; exact hidx_arr) =
                vs0.scratch_buf[g_cap.toNat + slot.toNat]'hidx_arr :=
              eg_list_getElem_congr hidx_raw (by rw [hidx_raw]; exact hidx_arr) hidx_arr
            rw [heq_ld] at hc
            exact hc (Option.some.inj hget)
          obtain ⟨_, hst_dec⟩ :=
            eg_ht_probe_step_ok hp6 hp_eq (by omega) he_lt hsl_lt hne_e
          exact hst_dec
      · ftactic =>
          have hne_e : slot.toNat ≠ e := fun heq => by
            have hget := he_empty
            rw [← heq, List.getElem?_eq_getElem hidx_arr] at hget
            have heq_ld :
                vs0.scratch_buf[(g_cap.toNat + slot.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                  4]'(by rw [hidx_raw]; exact hidx_arr) =
                vs0.scratch_buf[g_cap.toNat + slot.toNat]'hidx_arr :=
              eg_list_getElem_congr hidx_raw (by rw [hidx_raw]; exact hidx_arr) hidx_arr
            rw [heq_ld] at hc
            exact hc (Option.some.inj hget)
          obtain ⟨hst_lt, _⟩ :=
            eg_ht_probe_step_ok hp6 hp_eq (by omega) he_lt hsl_lt hne_e
          exact ⟨rfl, hst_lt⟩
      · ftactic =>
          let scr' := vs0.scratch_buf.set (g_cap.toNat + slot.toNat) (p.setWidth 32)
          have hscrl' : scr'.length = h.scratch_cap.toNat := by simp [scr', hscrl]
          have hpref' : ∀ idx < g_start.toNat, scr'[idx]? = vs0.scratch_buf[idx]? :=
            fun idx hidx => List.getElem?_set_ne (by omega)
          have hemp' : ht_sz.toNat ≤
              (ht_cnt + 1#64).toNat + egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat := by
            have hs := eg_ht_empty_set (scr := vs0.scratch_buf) (ht_off := g_cap.toNat)
              (v := p.setWidth 32) hsl_lt
            change _ ≤ egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat + 1 at hs; omega
          have hpos' : 0 < egHtEmptyCnt scr' g_cap.toNat ht_sz.toNat := by omega
          have hht' : CongClHtInv h (vs0.set .scratch_buf scr') g_cap.toNat ht_sz.toNat := by
            intro _
            refine ⟨hbd, ⟨p_ht, hp6, hp_eq⟩, eg_ht_empty_pos hpos', fun idx hidx => ?_⟩
            change (let cr := scr'[g_cap.toNat + idx]?.getD 0xFFFFFFFF#32;
              cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
            dsimp only [scr']
            by_cases hi : idx = slot.toNat
            · subst hi; rw [List.getElem?_set_self (by omega), Option.getD_some, hp_tr]
              exact Or.inr hp_ref
            · rw [List.getElem?_set_ne (by omega)]; exact hrefs idx hidx
          have hidx4 : ((g_cap + slot) * 4#64).toNat / 4 = g_cap.toNat + slot.toNat := by
            have hidx_eq : (g_cap + slot).toNat = g_cap.toNat + slot.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
              hidx_eq, Nat.mod_eq_of_lt (by omega)]
            omega
          rename_i m_pk pk1 pk1_h _ hm_pk
          rw [pk1_h] at hm_pk
          have hset_eq : vs0.scratch_buf.set (((g_cap + slot) * 4#64).toNat / 4)
              (p.setWidth 32) = scr' := by rw [hidx4]
          have hm_pk' : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs
              (vs0.set .scratch_buf scr') ⋆ R) m_pk := by
            rw [eg_mem_eq_scan, eg_scan_set_scr]
            simpa only [sep_assoc, hset_eq] using hm_pk
          rw [show (ht_cnt + 1 : BitVec 64) = ht_cnt + 1#64 from rfl]
          exact hJ scr' m_pk hscrl' hpref' hht' hemp' hm_pk'

/-! ## 4. CAS-2, `tarjan_reach` Increment & Pass-0 CAS-9 + HT (`eg_pass0_cas9_ht_wp`) -/

private theorem eg_hdr_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

@[expose] public def egCas2Expr {V : Ty → Type} {L : List Ty → Type}
    (sw : Arg V i32) (x y : V i32) (k : Tup V [i32, i32, i32] → Expr V L [i64]) :
    Expr V L [i64] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J, ()) => .cons k .nil) fun (Jc, ()) =>
  egCmp32 .ugt (.var x) (.var y) fun cg => .jnz (.var cg)
    (.jump Jc (.var y, (.var x, (.var x, ()))))
    (.jump Jc (.var x, (.var y, (sw, ()))))

public theorem eg_cas2_wp {Γ : Env} {x y : BitVec 32} {sw : Arg Val i32} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hk : ∀ x' y' sw', (x', y') = egCas2 x y → (x' = x ∨ x' = y) → (y' = x ∨ y' = y) →
      wp Γ Q X (k (x', (y', (sw', ())))) m) :
    wp Γ Q X (egCas2Expr sw x y k) m := by
  unfold egCas2Expr; dsimp only [egCmp32]
  refine wp_join_group (ts := [i32, i32, i32])
    (fun (x', y', _, ()) mc =>
      mc = m ∧ (x', y') = egCas2 x y ∧ (x' = x ∨ x' = y) ∧ (y' = x ∨ y' = y))
    (fun _ ⟨x', y', sw', ⟨⟩⟩ mc ⟨hmc, hxy, hx', hy'⟩ => by
      subst hmc; rw [Blocks.get_here]; exact hk x' y' sw' hxy hx' hy')
    fun Jc hJc => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : y < x := by assumption
            exact ⟨rfl, by simp [egCas2, hlt], Or.inr rfl, Or.inl rfl⟩
        · ftactic =>
            have hnlt : ¬ y < x := by bv_omega
            exact ⟨rfl, by simp [egCas2, hnlt], Or.inl rfl, Or.inr rfl⟩

@[expose] public def egTrIncExpr {V : Ty → Type} {L : List Ty → Type}
    (lcnt : V i64) (x : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.zext 32 64) (.var x) fun x64' =>
  egL2 (.mul i64) (.var x64') (.imm (4 : BitVec 64)) fun off =>
  egL2 (.add i64) (.var lcnt) (.var off) fun ptr =>
  egL1 (.zext 32 64) (.var x) fun x64 =>
  egLd32Idx lcnt x64 fun old =>
  egL2 (.add i32) (.var old) (.imm (1 : BitVec 32)) fun nxt =>
  .store (t := i32) (.var nxt) (.var ptr) k

public theorem eg_tr_inc_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {x : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hx_lt : (x.setWidth 64).toNat < vs.tarjan_reach.length)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ tr' m', tr'.length = 2 * h.max_vars.toNat →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs (vs.set .tarjan_reach tr') ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (egTrIncExpr h.tarjan_reach x k) m := by
  have hmx := inv.bounds.max_vars_lt; unfold dimacsBound at hmx
  have htrl : vs.tarjan_reach.length = 2 * h.max_vars.toNat :=
    inv.arr_lens .tarjan_reach (by decide)
  have hx_lt_raw : (x.setWidth 64 * 4#64).toNat / 4 < vs.tarjan_reach.length := by
    have hx64 : (x.setWidth 64).toNat < 2 * h.max_vars.toNat := by rwa [← htrl]
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
    exact hx_lt
  have hm_tr : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs
      (vs.set .tarjan_reach vs.tarjan_reach) ⋆ R) m := by
    rwa [show vs.set .tarjan_reach vs.tarjan_reach = vs by cases vs; rfl]
  rw [eg_mem_eq_scan, eg_scan_set_tr] at hm_tr
  clear hm
  unfold egTrIncExpr; dsimp only [egL1, egL2, egLd32Idx]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_pk pk1 pk1_h _ hm_pk
      have hlen_pk1 : pk1.length = 2 * h.max_vars.toNat := by
        rw [pk1_h, List.length_set, htrl]
      have hm_pk' : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs
          (vs.set .tarjan_reach pk1) ⋆ R) m_pk := by
        rw [eg_mem_eq_scan, eg_scan_set_tr]
        simpa only [sep_assoc, pk1_h] using hm_pk
      exact hk pk1 m_pk hlen_pk1 hm_pk'

@[expose] public def egPass0Cas9HtExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cap ht_sz ht_cnt ht_lim lcnt scr p : V i64)
    (c0 c1 c2 c3 c4 usz : V i32)
    (J0c : L [i64, i32, i32, i32, i32, i32]) : Expr V L [i64] :=
  egCas2Expr (.imm (0 : BitVec 32)) c0 c1 fun (a0, (a1, (sw1, ()))) =>
  egCas2Expr (.var sw1) c3 c4 fun (b3, (b4, (sw2, ()))) =>
  egCas2Expr (.var sw2) c2 b4 fun (c2', (c4', (sw3, ()))) =>
  egCas2Expr (.var sw3) c2' b3 fun (d2, (d3, (sw4, ()))) =>
  egCas2Expr (.var sw4) a1 c4' fun (e1, (e4, (sw5, ()))) =>
  egCas2Expr (.var sw5) a0 d3 fun (f0, (f3, (sw6, ()))) =>
  egCas2Expr (.var sw6) f0 d2 fun (g0, (g2, (sw7, ()))) =>
  egCas2Expr (.var sw7) e1 f3 fun (h1, (h3, (sw8, ()))) =>
  egCas2Expr (.var sw8) h1 g2 fun (i1, (i2, (_sw9, ()))) =>
  egTrIncExpr lcnt g0 (egTrIncExpr lcnt i1 (egTrIncExpr lcnt i2 (
    .group (sig := [[]]) (fun (_J4, ()) => .cons (fun () =>
      .group (sig := [[]]) (fun (_J5, ()) => .cons (fun () =>
        .group (sig := [[i64]]) (fun (_Jht, ()) => .cons (fun (ht', ()) =>
          .jump J0c (.var ht', (.var g0, (.var i1, (.var i2,
            (.var h3, (.var e4, ()))))))) .nil) fun (Jht, ()) =>
        egCmp64 .uge (.var ht_sz) (.imm (64 : BitVec 64)) fun c_ht64 =>
        .jnz (.var c_ht64) (
          egCmp64 .ult (.var ht_cnt) (.var ht_lim) fun c_lim =>
          .jnz (.var c_lim) (
            egL1 (.zext 32 64) (.var usz) fun u64 =>
            egL2 (.mul i64) (.var u64) (.imm (2654435761 : BitVec 64)) fun hv0 =>
            egL1 (.zext 32 64) (.var g0) fun x0 =>
            egL2 (.xor i64) (.var hv0) (.var x0) fun hx0 =>
            egL2 (.mul i64) (.var hx0) (.imm (2246822519 : BitVec 64)) fun hv1 =>
            egL1 (.zext 32 64) (.var i1) fun x1 =>
            egL2 (.xor i64) (.var hv1) (.var x1) fun hx1 =>
            egL2 (.mul i64) (.var hx1) (.imm (2246822519 : BitVec 64)) fun hv2 =>
            egL1 (.zext 32 64) (.var i2) fun x2 =>
            egL2 (.xor i64) (.var hv2) (.var x2) fun hx2 =>
            egL2 (.mul i64) (.var hx2) (.imm (2246822519 : BitVec 64)) fun hv3 =>
            .group (sig := [[i64]]) (fun (_Jhv4, ()) => .cons (fun (hv4, ()) =>
              .group (sig := [[i64]]) (fun (_Jhv5, ()) => .cons (fun (hv5, ()) =>
                egL1 (.sext 32 64) (.imm (16 : BitVec 32)) fun s16 =>
                egL2 (.lshr i64) (.var hv5) (.var s16) fun shr =>
                egL2 (.xor i64) (.var hv5) (.var shr) fun hv6 =>
                egL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun mask =>
                egL2 (.and i64) (.var hv6) (.var mask) fun slot0 =>
                egPass0HtExpr g_cap ht_sz p slot0 ht_cnt scr Jht) .nil)
                fun (Jhv5, ()) =>
              egCmp32 .uge (.var usz) (.imm (5 : BitVec 32)) fun c5 => .jnz (.var c5) (
                egL1 (.zext 32 64) (.var e4) fun x4 =>
                egL2 (.xor i64) (.var hv4) (.var x4) fun hx4 =>
                egL2 (.mul i64) (.var hx4) (.imm (2246822519 : BitVec 64)) fun hv5' =>
                .jump Jhv5 (.var hv5', ())) (.jump Jhv5 (.var hv4, ()))) .nil)
              fun (Jhv4, ()) =>
            egCmp32 .uge (.var usz) (.imm (4 : BitVec 32)) fun c4 => .jnz (.var c4) (
              egL1 (.zext 32 64) (.var h3) fun x3 =>
              egL2 (.xor i64) (.var hv3) (.var x3) fun hx3 =>
              egL2 (.mul i64) (.var hx3) (.imm (2246822519 : BitVec 64)) fun hv4' =>
              .jump Jhv4 (.var hv4', ())) (.jump Jhv4 (.var hv3, ())))
          (.jump Jht (.var ht_cnt, ())))
        (.jump Jht (.var ht_cnt, ()))) .nil) fun (J5, ()) =>
      egCmp32 .uge (.var usz) (.imm (5 : BitVec 32)) fun c5' =>
      .jnz (.var c5') (egTrIncExpr lcnt e4 (.jump J5 ())) (.jump J5 ())) .nil)
      fun (J4, ()) =>
    egCmp32 .uge (.var usz) (.imm (4 : BitVec 32)) fun c4' =>
    .jnz (.var c4') (egTrIncExpr lcnt h3 (.jump J4 ())) (.jump J4 ()))))

public theorem eg_pass0_cas9_ht_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals}
    {hp g_start g_cap ht_sz ht_cnt ht_lim p : BitVec 64}
    {c0 c1 c2 c3 c4 usz : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {J0c : Cont [i64, i32, i32, i32, i32, i32]}
    (inv0 : EgInv F0 F_cur h vs0)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hu3 : 3 ≤ usz.toNat) (hu5 : usz.toNat ≤ 5) (_hucv : usz.toNat ≤ h.cur_vars.toNat)
    (hc5 : egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hht : CongClHtInv h vs0 g_cap.toNat ht_sz.toNat)
    (hlim : 64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat)
    (hlim_sz : 64 ≤ ht_sz.toNat → ht_lim.toNat < ht_sz.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp)
    (hJ0c : ∀ ht_cnt' a0 a1 a2 a3 a4 vs' m',
      EgInv F0 F_cur h vs' →
      vs'.arena = vs0.arena → vs'.values = vs0.values →
      vs'.watch_vec = vs0.watch_vec → vs'.watch_stk = vs0.watch_stk →
      vs'.work_stk1 = vs0.work_stk1 → vs'.red_refs = vs0.red_refs →
      (∀ idx < g_start.toNat, vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      CongClHtInv h vs' g_cap.toNat ht_sz.toNat →
      (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
        ht_sz.toNat ≤ ht_cnt'.toNat + egHtEmptyCnt vs'.scratch_buf g_cap.toNat ht_sz.toNat) →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      J0c (ht_cnt', (a0, (a1, (a2, (a3, (a4, ())))))) m') :
    wp Γ Q X (egPass0Cas9HtExpr g_cap ht_sz ht_cnt ht_lim h.tarjan_reach h.scratch_buf p
      c0 c1 c2 c3 c4 usz J0c) mp := by
  have hmx := inv0.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := inv0.bounds.cur_vars_le
  have htrl0 : vs0.tarjan_reach.length = 2 * h.max_vars.toNat :=
    inv0.arr_lens .tarjan_reach (by decide)
  have hscrl0 : vs0.scratch_buf.length = h.scratch_cap.toNat :=
    inv0.arr_lens .scratch_buf (by decide)
  obtain ⟨hlt5, hc3_ff, hc4_ff⟩ := hc5 hu5
  unfold egPass0Cas9HtExpr
  refine eg_cas2_wp fun a0 a1 _ ha _ _ =>
  eg_cas2_wp fun b3 b4 _ hb _ _ =>
  eg_cas2_wp fun c2' c4' _ hc _ _ =>
  eg_cas2_wp fun d2 d3 _ hd _ _ =>
  eg_cas2_wp fun e1 e4 _ he _ _ =>
  eg_cas2_wp fun f0 f3 _ hf _ _ =>
  eg_cas2_wp fun g0 g2 _ hg _ _ =>
  eg_cas2_wp fun h1 h3 _ hh _ _ =>
  eg_cas2_wp fun i1 i2 _ hi _ _ => ?_
  have hcas9 : (g0, i1, i2, h3, e4) = egCas9 c0 c1 c2 c3 c4 := by
    simp only [egCas9, ← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hg, ← hh, ← hi]
  obtain ⟨hg0, hi1, hi2, hh3, he4⟩ :=
    eg_cas9_u32_ok (by omega) hu3 hu5 hlt5 hc3_ff hc4_ff
  rw [← hcas9] at hg0 hi1 hi2 hh3 he4; dsimp only at hg0 hi1 hi2 hh3 he4
  refine eg_tr_inc_wp inv0 (by rw [Dense.bv32_setWidth64_toNat, htrl0]; omega) hmp
    fun tr1 m1 htr1 hm1 => ?_
  let vs1 := vs0.set .tarjan_reach tr1
  have inv1 : EgInv F0 F_cur h vs1 := egInv_with_tr inv0 htr1
  refine eg_tr_inc_wp inv1 (by
      rw [Dense.bv32_setWidth64_toNat]; change _ < tr1.length; rw [htr1]; omega) hm1
    fun tr2 m2 htr2 hm2 => ?_
  let vs2 := vs0.set .tarjan_reach tr2
  have hvs2_eq : vs1.set .tarjan_reach tr2 = vs2 := by cases vs0; rfl
  rw [hvs2_eq] at hm2
  have inv2 : EgInv F0 F_cur h vs2 := egInv_with_tr inv0 htr2
  refine eg_tr_inc_wp inv2 (by
      rw [Dense.bv32_setWidth64_toNat]; change _ < tr2.length; rw [htr2]; omega) hm2
    fun tr3 m3 htr3 hm3 => ?_
  let vs3 := vs0.set .tarjan_reach tr3
  have hvs3_eq : vs2.set .tarjan_reach tr3 = vs3 := by cases vs0; rfl
  rw [hvs3_eq] at hm3
  have inv3 : EgInv F0 F_cur h vs3 := egInv_with_tr inv0 htr3
  refine wp_join_group (ts := []) (fun () m4 =>
    ∃ vs4 : ArrVals, EgInv F0 F_cur h vs4 ∧
      vs4.arena = vs0.arena ∧ vs4.values = vs0.values ∧
      vs4.watch_vec = vs0.watch_vec ∧ vs4.watch_stk = vs0.watch_stk ∧
      vs4.work_stk1 = vs0.work_stk1 ∧ vs4.red_refs = vs0.red_refs ∧
      vs4.scratch_buf = vs0.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs4 ⋆ R) m4) ?_ ?_
  · rintro _ ⟨⟩ m4 ⟨vs4, inv4, ha4, hv4, hwv4, hws4, hws14, hrr4, hscr4, hm4⟩
    rw [Blocks.get_here]
    refine wp_join_group (ts := []) (fun () m5 =>
      ∃ vs5 : ArrVals, EgInv F0 F_cur h vs5 ∧
        vs5.arena = vs0.arena ∧ vs5.values = vs0.values ∧
        vs5.watch_vec = vs0.watch_vec ∧ vs5.watch_stk = vs0.watch_stk ∧
        vs5.work_stk1 = vs0.work_stk1 ∧ vs5.red_refs = vs0.red_refs ∧
        vs5.scratch_buf = vs0.scratch_buf ∧
        (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs5 ⋆ R) m5) ?_ ?_
    · rintro _ ⟨⟩ m5 ⟨vs5, inv5, ha5, hv5, hwv5, hws5, hws15, hrr5, hscr5, hm5⟩
      rw [Blocks.get_here]
      refine wp_join_group (ts := [i64])
        (fun (ht_cnt', ()) mht => ∃ vs6 : ArrVals, EgInv F0 F_cur h vs6 ∧
          vs6.arena = vs0.arena ∧ vs6.values = vs0.values ∧
          vs6.watch_vec = vs0.watch_vec ∧ vs6.watch_stk = vs0.watch_stk ∧
          vs6.work_stk1 = vs0.work_stk1 ∧ vs6.red_refs = vs0.red_refs ∧
          (∀ idx < g_start.toNat, vs6.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
          CongClHtInv h vs6 g_cap.toNat ht_sz.toNat ∧
          (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
            ht_sz.toNat ≤ ht_cnt'.toNat + egHtEmptyCnt vs6.scratch_buf g_cap.toNat ht_sz.toNat) ∧
          (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs6 ⋆ R) mht) ?_ ?_
      · rintro _ ⟨ht_cnt', ⟨⟩⟩ mht
          ⟨vs6, inv6, ha6, hv6, hwv6, hws6, hws16, hrr6, hpref6, hht6, hlim6, hmht⟩
        rw [Blocks.get_here]
        exact hJ0c ht_cnt' g0 i1 i2 h3 e4 vs6 mht inv6 ha6 hv6 hwv6 hws6 hws16 hrr6
          hpref6 hht6 hlim6 hmht
      · intro Jht hJht
        have hht5 : CongClHtInv h vs5 g_cap.toNat ht_sz.toNat := by
          intro h64; obtain ⟨b1, b2, hemp, href⟩ := hht h64
          exact ⟨b1, b2, by rwa [hscr5], fun idx hidx => by
            dsimp only; rw [hscr5, ha5]; exact href idx hidx⟩
        have hlim5 : 64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
            ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs5.scratch_buf g_cap.toNat ht_sz.toNat := by
          intro h64; rw [hscr5]; exact hlim h64
        dsimp only [egL1, egL2, egCmp64, egCmp32]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h64 : 64 ≤ ht_sz.toNat := by assumption
              have hcnt_lim : ht_cnt.toNat < ht_lim.toNat := by assumption
              obtain ⟨_, ⟨p_ht, hp6, hp_eq⟩, _, _⟩ := hht5 h64
              refine wp_join_group (ts := [i64]) (fun _ mh => mh = m5) ?_ ?_
              · rintro _ ⟨_hash4, ⟨⟩⟩ mh hmh; rw [hmh]; rw [Blocks.get_here]
                refine wp_join_group (ts := [i64]) (fun _ mh' => mh' = m5) ?_ ?_
                · rintro _ ⟨hash5, ⟨⟩⟩ mh' hmh'; rw [hmh']; rw [Blocks.get_here]
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hslot_lt : ((hash5 ^^^ (hash5 >>> BitVec.signExtend 64 16#32)) &&&
                          (ht_sz - 1#64)).toNat < ht_sz.toNat := eg_ht_slot_lt hp6 hp_eq
                      exact eg_pass0_ht_wp inv5 hgs hgcap h64 hcnt_lim (hlim_sz h64) hslot_lt
                        (ha5 ▸ hp_ref) hht5 (hlim5 h64).2 hm5 fun scr' m' hscrl' hpref' hht'
                        hemp' hm' => by
                          let vs' := vs5.set .scratch_buf scr'
                          have hcnt1 : (ht_cnt + 1#64).toNat = ht_cnt.toNat + 1 :=
                            eg_bv64_add1_lt (by have := hlim_sz h64; omega)
                          exact hJht (ht_cnt + 1#64, ()) m' ⟨vs', egInv_with_scr inv5 hscrl',
                            ha5, hv5, hwv5, hws5, hws15, hrr5,
                            (fun idx hidx => by
                              change scr'[idx]? = vs0.scratch_buf[idx]?
                              rw [← hscr5]; exact hpref' idx hidx),
                            hht', (fun _ => ⟨by omega, hemp'⟩), hm'⟩
                · intro Jhv5 hJhv5; dsimp only
                  sym => fsteps_nogrp <;> (ftactic => exact rfl)
              · intro Jhv4 hJhv4; dsimp only
                sym => fsteps_nogrp <;> (ftactic => exact rfl)
          · ftactic =>
              exact ⟨vs5, inv5, ha5, hv5, hwv5, hws5, hws15, hrr5,
                (fun idx hidx => by rw [hscr5]), hht5, hlim5, hm5⟩
          · ftactic =>
              exact ⟨vs5, inv5, ha5, hv5, hwv5, hws5, hws15, hrr5,
                (fun idx hidx => by rw [hscr5]), hht5, hlim5, hm5⟩
    · intro J5 hJ5; dsimp only [egCmp32]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hge5 : 5 ≤ usz.toNat := by assumption
            have htrl4 : vs4.tarjan_reach.length = 2 * h.max_vars.toNat :=
              inv4.arr_lens .tarjan_reach (by decide)
            have he4_tr : (e4.setWidth 64).toNat < vs4.tarjan_reach.length := by
              rw [Dense.bv32_setWidth64_toNat, htrl4]
              exact Nat.lt_of_lt_of_le (he4 hge5) (by omega)
            exact eg_tr_inc_wp inv4 he4_tr hm4 fun tr5 m5 htr5 hm5 =>
              hJ5 () m5 ⟨vs4.set .tarjan_reach tr5, egInv_with_tr inv4 htr5,
                ha4, hv4, hwv4, hws4, hws14, hrr4, hscr4, hm5⟩
        · ftactic => exact ⟨vs4, inv4, ha4, hv4, hwv4, hws4, hws14, hrr4, hscr4, hm4⟩
  · intro J4 hJ4; dsimp only [egCmp32]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hge4 : 4 ≤ usz.toNat := by assumption
          have htrl3 : vs3.tarjan_reach.length = 2 * h.max_vars.toNat :=
            inv3.arr_lens .tarjan_reach (by decide)
          have hh3_tr : (h3.setWidth 64).toNat < vs3.tarjan_reach.length := by
            rw [Dense.bv32_setWidth64_toNat, htrl3]
            exact Nat.lt_of_lt_of_le (hh3 hge4) (by omega)
          exact eg_tr_inc_wp inv3 hh3_tr hm3 fun tr4 m4 htr4 hm4 =>
            hJ4 () m4 ⟨vs0.set .tarjan_reach tr4, egInv_with_tr inv0 htr4,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
                rwa [show vs3.set .tarjan_reach tr4 = vs0.set .tarjan_reach tr4 by
                  cases vs0; rfl] at hm4⟩
      · ftactic => exact ⟨vs3, inv3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩

/-! ## 5. Pass-0 Collect Loop & Full Pass-0 Proof (`eg_pass0_c5_collect_wp`, `eg_pass0_wp`) -/

@[expose] public def egPass0C5CollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar vals p : V i64) (sz32 : V i32)
    (k : Tup V [i32, i32, i32, i32, i32, i32, .bool, .bool, i32] → Expr V L [i64]) :
    Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, i32, i32, i32, .bool, .bool, i32]]) (fun (_B0, ()) =>
    .cons k .nil) fun (B0, ()) =>
  .group (sig := [[i32, i32, i32, i32, i32, i32, i32]]) (fun (L0, ()) =>
    .cons (fun (c0, (c1, (c2, (c3, (c4, (usz, (kk, ()))))))) =>
      egCmp32 .ult (.var kk) (.var sz32) fun ck => .jnz (.var ck) (
        egL2 (.add i64) (.var p) (.imm (3 : BitVec 64)) fun p3 =>
        egL1 (.zext 32 64) (.var kk) fun k64 =>
        egL2 (.add i64) (.var p3) (.var k64) fun pk =>
        egLd32Idx ar pk fun l => egLd8 vals l fun lv =>
        egSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump B0 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
            (.var usz, (.imm (true : Bool), (.imm (false : Bool), (.var kk, ())))))))))) (
        egSgn0 .slt lv fun hn => .jnz (.var hn) (
          .jump B0 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
            (.var usz, (.imm (false : Bool), (.imm (true : Bool), (.var kk, ())))))))))) (
        .group (sig := [[i32, i32, i32, i32, i32, i32]]) (fun (_Jl, ()) =>
          .cons (fun (a0, (a1, (a2, (a3, (a4, (u', ())))))) =>
            egL2 (.add i32) (.var kk) (.imm (1 : BitVec 32)) fun kk1 =>
            .jump L0 (.var a0, (.var a1, (.var a2, (.var a3, (.var a4,
              (.var u', (.var kk1, ())))))))) .nil) fun (Jl, ()) =>
        egSgn0 .eq lv fun hz => .jnz (.var hz) (
          .group (sig := [[i32, i32, i32, i32, i32]]) (fun (_J5, ()) =>
            .cons (fun (a0, (a1, (a2, (a3, (a4, ()))))) =>
              egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
              egCmp32 .ugt (.var u1) (.imm (5 : BitVec 32)) fun c5 => .jnz (.var c5)
                (.jump B0 (.var a0, (.var a1, (.var a2, (.var a3, (.var a4,
                  (.var u1, (.imm (false : Bool), (.imm (false : Bool),
                    (.var kk, ()))))))))))
                (.jump Jl (.var a0, (.var a1, (.var a2, (.var a3, (.var a4,
                  (.var u1, ())))))))) .nil) fun (J5, ()) =>
          egCmp32 .eq (.var usz) (.imm (0 : BitVec 32)) fun c0e => .jnz (.var c0e)
            (.jump J5 (.var l, (.var c1, (.var c2, (.var c3, (.var c4, ())))))) (
          .group (sig := [[i32, i32, i32, i32]]) (fun (_J4, ()) =>
            .cons (fun (a1, (a2, (a3, (a4, ())))) =>
              .jump J5 (.var c0, (.var a1, (.var a2, (.var a3, (.var a4, ())))))) .nil)
            fun (J4, ()) =>
          egCmp32 .eq (.var usz) (.imm (1 : BitVec 32)) fun c1e => .jnz (.var c1e)
            (.jump J4 (.var l, (.var c2, (.var c3, (.var c4, ()))))) (
          .group (sig := [[i32, i32, i32]]) (fun (_J3, ()) =>
            .cons (fun (a2, (a3, (a4, ()))) =>
              .jump J4 (.var c1, (.var a2, (.var a3, (.var a4, ()))))) .nil) fun (J3, ()) =>
          egCmp32 .eq (.var usz) (.imm (2 : BitVec 32)) fun c2e => .jnz (.var c2e)
            (.jump J3 (.var l, (.var c3, (.var c4, ())))) (
          .group (sig := [[i32, i32]]) (fun (_J2, ()) =>
            .cons (fun (a3, (a4, ())) =>
              .jump J3 (.var c2, (.var a3, (.var a4, ())))) .nil) fun (J2, ()) =>
          egCmp32 .eq (.var usz) (.imm (3 : BitVec 32)) fun c3e => .jnz (.var c3e)
            (.jump J2 (.var l, (.var c4, ()))) (
          .group (sig := [[i32]]) (fun (_J1, ()) =>
            .cons (fun (a4, ()) => .jump J2 (.var c3, (.var a4, ()))) .nil) fun (J1, ()) =>
          egCmp32 .eq (.var usz) (.imm (4 : BitVec 32)) fun c4e => .jnz (.var c4e)
            (.jump J1 (.var l, ())) (.jump J1 (.var c4, ())))))))
        (.jump Jl (.var c0, (.var c1, (.var c2, (.var c3, (.var c4, (.var usz, ()))))))))))
      (.jump B0 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
        (.var usz, (.imm (false : Bool), (.imm (false : Bool), (.var kk, ()))))))))))) .nil)
    fun (L0, ()) =>
  .jump L0 (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (4294967295 : BitVec 32), (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))))))

public theorem eg_pass0_c5_collect_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals} {hp p : BitVec 64} {sz_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i32, i32, i32, i32, i32, i32, .bool, .bool, i32] → Expr Val Cont [i64]}
    (inv0 : EgInv F0 F_cur h vs0)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs0.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs0.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs0.arena.length)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp)
    (hk : ∀ c0 c1 c2 c3 c4 usz sat has_false kk,
      (sat = false → has_false = false → egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4) →
      wp Γ Q X (k (c0, (c1, (c2, (c3, (c4, (usz, (sat, (has_false, (kk, ())))))))))) mp) :
    wp Γ Q X (egPass0C5CollectExpr h.arena h.values p sz_bv k) mp := by
  have hac := inv0.bounds.arena_cap_lt; have hmx := inv0.bounds.max_vars_lt
  unfold dimacsBound at hac hmx
  have hale := inv0.bounds.arena_len_le
  have hcv_le := inv0.bounds.cur_vars_le
  have harl : vs0.arena.length = h.arena_cap.toNat := inv0.arr_lens .arena (by decide)
  have hvalsl : vs0.values.length = 2 * h.max_vars.toNat := inv0.arr_lens .values (by decide)
  have hwf := inv0.arena_inv.refs_wf p.toNat hp_ref
  unfold egPass0C5CollectExpr
  dsimp only [egL1, egL2, egCmp32, egLd32Idx, egLd8, egSgn0]
  refine wp_loop_break_group (brkTs := [i32, i32, i32, i32, i32, i32, .bool, .bool, i32])
    (lpTs := [i32, i32, i32, i32, i32, i32, i32])
    (fun (c0, c1, c2, c3, c4, usz, sat, hf, _, ()) mb =>
      mb = mp ∧ (sat = false → hf = false → egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4))
    (fun rem (c0, c1, c2, c3, c4, usz, kk, ()) mk =>
      mk = mp ∧ rem = sz_bv.toNat - kk.toNat ∧ kk.toNat ≤ sz_bv.toNat ∧
      usz.toNat ≤ kk.toNat ∧ usz.toNat ≤ 5 ∧ egPass0C5Ok h.cur_vars.toNat usz c0 c1 c2 c3 c4)
    ?_ ?_ ?_
  · rintro _ ⟨c0, c1, c2, c3, c4, usz, sat, hf, kk, ⟨⟩⟩ mb ⟨rfl, hc5⟩
    rw [Blocks.get_here]; exact hk c0 c1 c2 c3 c4 usz sat hf kk hc5
  · rintro B0 L0 rem0 ⟨c0, c1, c2, c3, c4, usz, kk, ⟨⟩⟩ mk hB0 hL0
      ⟨hmk, rfl, hkk_le, hu_k, hu_le5, hc5⟩
    rw [hmk]; rw [Blocks.get_here]; dsimp only
    rw [eg_mem_eq_scan] at hmp; unfold eg_scan_mem at hmp
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkk_lt : kk.toNat < sz_bv.toNat := by assumption
          have hkk1_n : (kk + 1#32).toNat = kk.toNat + 1 := by bv_omega
          have hp3k_n : (p + 3#64 + kk.setWidth 64).toNat = p.toNat + 3 + kk.toNat :=
            eg_bv64_add_zext32 (k := 3) (by omega)
          have hp3k_arr : (p + 3#64 + kk.setWidth 64).toNat < vs0.arena.length := by omega
          obtain ⟨_, hlk_lt, hlk_v, _⟩ :=
            eg_arena_lit_ok inv0 hp_ref hng hsz_eq hbd_sz hkk_lt hp3k_n hp3k_arr
          have h4_p3k : ((p + 3#64 + kk.setWidth 64) * 4#64).toNat / 4 =
              p.toNat + 3 + kk.toNat := by
            rw [BitVec.toNat_mul, hp3k_n, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          let lk := vs0.arena[((p + 3#64 + kk.setWidth 64) * 4#64).toNat / 4]'(by
            rw [h4_p3k]; omega)
          have hlk_eq2 : lk = vs0.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
            eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
          have hlk_lt' : lk.toNat < 2 * h.cur_vars.toNat := by rw [hlk_eq2]; exact hlk_lt
          have hlk_v' : (lk.setWidth 64).toNat < vs0.values.length := by rw [hlk_eq2]; exact hlk_v
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ⟨rfl, fun hf => by cases hf⟩
            · ftactic =>
                exact ⟨rfl, fun _ hf => by cases hf⟩
            · ftactic =>
                refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32])
                  (fun (a0, a1, a2, a3, a4, usz', ()) mj =>
                    mj = mp ∧ usz'.toNat ≤ kk.toNat + 1 ∧ usz'.toNat ≤ 5 ∧
                    egPass0C5Ok h.cur_vars.toNat usz' a0 a1 a2 a3 a4)
                  (fun _ ⟨a0, a1, a2, a3, a4, usz', ⟨⟩⟩ mj ⟨hmj, hu', hu5', hc5'⟩ => by
                    rw [hmj, Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [show (kk + 1 : BitVec 32) = kk + 1#32 from rfl]
                        exact hL0 (sz_bv.toNat - (kk + 1#32).toNat)
                          (a0, a1, a2, a3, a4, usz', kk + 1#32, ()) mp
                          (by rw [hkk1_n]; omega)
                          ⟨rfl, rfl, by omega, by rw [hkk1_n]; exact hu', hu5', hc5'⟩)
                  fun Jl hJl => by
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ :=
                            eg_pass0_c5_step_upd (cv := h.cur_vars.toNat) (usz := usz)
                              (lk := lk) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
                              (by omega)
                          let C5J := fun a0 a1 a2 a3 a4 mj =>
                            mj = mp ∧ egPass0C5Ok h.cur_vars.toNat (usz + 1#32) a0 a1 a2 a3 a4
                          refine wp_join_group (ts := [i32, i32, i32, i32, i32])
                            (fun (a0, a1, a2, a3, a4, ()) mj => C5J a0 a1 a2 a3 a4 mj)
                            (fun _ ⟨a0, a1, a2, a3, a4, ⟨⟩⟩ mj ⟨hmj, hc5'⟩ => by
                              rw [hmj, Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact ⟨rfl, fun _ _ => hc5'⟩
                                · ftactic =>
                                    exact ⟨rfl, by bv_omega, by bv_omega, hc5'⟩)
                            fun J5 hJ5 => by
                              dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact ⟨rfl, hs0 (by assumption) ⟨hlk_lt', hc5⟩⟩
                                · ftactic =>
                                    have hne0 : usz ≠ 0#32 := by assumption
                                    refine wp_join_group (ts := [i32, i32, i32, i32])
                                      (fun (a1, a2, a3, a4, ()) mj => C5J c0 a1 a2 a3 a4 mj)
                                      (fun _ ⟨a1, a2, a3, a4, ⟨⟩⟩ mj h =>
                                        hJ5 (c0, a1, a2, a3, a4, ()) mj h)
                                      fun J4 hJ4 => by
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact ⟨rfl, hs1 (by assumption) ⟨hlk_lt', hc5⟩⟩
                                          · ftactic =>
                                              have hne1 : usz ≠ 1#32 := by assumption
                                              refine wp_join_group (ts := [i32, i32, i32])
                                                (fun (a2, a3, a4, ()) mj =>
                                                  C5J c0 c1 a2 a3 a4 mj)
                                                (fun _ ⟨a2, a3, a4, ⟨⟩⟩ mj h =>
                                                  hJ4 (c1, a2, a3, a4, ()) mj h)
                                                fun J3 hJ3 => by
                                                  dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact ⟨rfl, hs2 (by assumption)
                                                          ⟨hlk_lt', hc5⟩⟩
                                                    · ftactic =>
                                                        have hne2 : usz ≠ 2#32 := by assumption
                                                        refine wp_join_group (ts := [i32, i32])
                                                          (fun (a3, a4, ()) mj =>
                                                            C5J c0 c1 c2 a3 a4 mj)
                                                          (fun _ ⟨a3, a4, ⟨⟩⟩ mj h =>
                                                            hJ3 (c2, a3, a4, ()) mj h)
                                                          fun J2 hJ2 => by
                                                            dsimp only
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  exact ⟨rfl, hs3 (by assumption)
                                                                    ⟨hlk_lt', hc5⟩⟩
                                                              · ftactic =>
                                                                  have hne3 : usz ≠ 3#32 := by
                                                                    assumption
                                                                  refine wp_join_group (ts := [i32])
                                                                    (fun (a4, ()) mj =>
                                                                      C5J c0 c1 c2 c3 a4 mj)
                                                                    (fun _ ⟨a4, ⟨⟩⟩ mj h =>
                                                                      hJ2 (c3, a4, ()) mj h)
                                                                    fun J1 hJ1 => by
                                                                      dsimp only
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · ftactic =>
                                                                            exact ⟨rfl, hs4
                                                                              (by assumption)
                                                                              ⟨hlk_lt', hc5⟩⟩
                                                                        · ftactic =>
                                                                            have hne4 :
                                                                                usz ≠ 4#32 := by
                                                                              assumption
                                                                            exact ⟨rfl, hs5
                                                                              (eg_p0_gt4_of_ne
                                                                                hne0 hne1 hne2
                                                                                hne3 hne4)
                                                                              ⟨hlk_lt', hc5⟩⟩
                      · ftactic =>
                          exact ⟨rfl, by omega, hu_le5, hc5⟩
      · ftactic =>
          exact ⟨rfl, fun _ _ => hc5⟩
  · intro _ L0 _ hL0
    sym =>
      fsteps
      ftactic =>
        exact hL0 sz_bv.toNat _ mp ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, by decide,
          eg_pass0_c5_init_ok _⟩

@[expose] public def egPass0Expr {V : Ty → Type} {L : List Ty → Type}
    (hp tick_lim g_cap ht_sz ht_lim cv ar vals lcnt scr : V i64)
    (k : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun (J0, ()) =>
    .cons (fun (ht_cnt, (p0, (tk0, ()))) =>
      .group (sig := [[]]) (fun (_J0ex, ()) =>
        .cons (fun () => k (ht_cnt, (p0, (tk0, ())))) .nil) fun (J0ex, ()) =>
      egL2 (.add i64) (.var hp) (.imm (48 : BitVec 64)) fun pal =>
      .load i64 (.var pal) fun alen =>
      egCmp64 .ult (.var p0) (.var alen) fun cp => .jnz (.var cp) (
        egCmp64 .ult (.var tk0) (.var tick_lim) fun ct => .jnz (.var ct) (
          egLd32Idx ar p0 fun hdr =>
          egL2 (.add i64) (.var p0) (.imm (2 : BitVec 64)) fun p2 =>
          egLd32Idx ar p2 fun sz =>
          egL1 (.trunc 64 32) (.var p0) fun p32 =>
          .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
            (.var hp, (.var p32, ())) fun (np32, ()) =>
          egL1 (.zext 32 64) (.var np32) fun np =>
          egL2 (.add i64) (.var tk0) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64]]) (fun (_J0h, ()) => .cons (fun (ht_cnt', ()) =>
            .jump J0 (.var ht_cnt', (.var np, (.var tk1, ())))) .nil) fun (J0h, ()) =>
          egL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          egL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          egCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            egCmp32 .uge (.var sz) (.imm (3 : BitVec 32)) fun cs => .jnz (.var cs) (
              egPass0C5CollectExpr ar vals p0 sz fun (c0, (c1, (c2, (c3, (c4, (usz, (sat,
                  (has_false, (_kk, ()))))))))) =>
              .group (sig := [[i64, i32, i32, i32, i32, i32]]) (fun (_J0c, ()) => .cons
                (fun (ht', _) => .jump J0h (.var ht', ())) .nil) fun (J0c, ()) =>
              .jnz (.var sat)
                (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                  (.var c3, (.var c4, ()))))))) (
              .jnz (.var has_false)
                (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                  (.var c3, (.var c4, ()))))))) (
                egCmp32 .uge (.var usz) (.imm (3 : BitVec 32)) fun cu3 => .jnz (.var cu3) (
                  egCmp32 .ule (.var usz) (.imm (5 : BitVec 32)) fun cu5 => .jnz (.var cu5) (
                    egL1 (.zext 32 64) (.var usz) fun u64 =>
                    egCmp64 .ule (.var u64) (.var cv) fun cucv => .jnz (.var cucv) (
                      egPass0Cas9HtExpr g_cap ht_sz ht_cnt ht_lim lcnt scr p0
                        c0 c1 c2 c3 c4 usz J0c)
                    (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                      (.var c3, (.var c4, ()))))))))
                  (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                    (.var c3, (.var c4, ()))))))))
                (.jump J0c (.var ht_cnt, (.var c0, (.var c1, (.var c2,
                  (.var c3, (.var c4, ()))))))))))
            (.jump J0h (.var ht_cnt, ())))
          (.jump J0h (.var ht_cnt, ())))
        (.jump J0ex ()))
      (.jump J0ex ())) .nil) fun (J0, ()) =>
  .jump J0 (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), (.imm (0 : BitVec 64), ())))

public theorem eg_pass0_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs1 : ArrVals}
    {hp tick_lim g_start g_cap ht_sz ht_lim cv : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (inv2 : EgInv F0 F_cur h vs1)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hcv_eq : cv = h.cur_vars)
    (hht2 : CongClHtInv h vs1 g_cap.toNat ht_sz.toNat)
    (hlim2 : 64 ≤ ht_sz.toNat → ht_lim.toNat < ht_sz.toNat ∧
      ht_sz.toNat ≤ egHtEmptyCnt vs1.scratch_buf g_cap.toNat ht_sz.toNat)
    (hseq2 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs1.scratch_buf g_start.toNat 0)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs1 ⋆ R) m2)
    (hK : ∀ ht_cnt p0 tk0 vs0 m0,
      EgInv F0 F_cur h vs0 →
      vs0.arena = vs1.arena → vs0.values = vs1.values →
      vs0.watch_vec = vs1.watch_vec → vs0.watch_stk = vs1.watch_stk →
      vs0.work_stk1 = vs1.work_stk1 → vs0.red_refs = vs1.red_refs →
      (∀ idx < g_start.toNat, vs0.scratch_buf[idx]? = vs1.scratch_buf[idx]?) →
      CongClHtInv h vs0 g_cap.toNat ht_sz.toNat →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0 →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) m0 →
      wp Γ Q X (k (ht_cnt, (p0, (tk0, ())))) m0) :
    wp Γ Q X (egPass0Expr hp tick_lim g_cap ht_sz ht_lim cv
      h.arena h.values h.tarjan_reach h.scratch_buf k) m2 := by
  subst hcv_eq
  have hac := inv2.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hale := inv2.bounds.arena_len_le
  have h0_mem := eg_arena0_mem inv2.arena_inv
  unfold egPass0Expr; dsimp only [egL1, egL2, egCmp64, egCmp32, egLd32Idx]
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (ht_cnt, p0, _, ()) mp0 =>
      p0.toNat ≤ h.arena_len.toNat ∧
      (p0.toNat = h.arena_len.toNat ∨ p0.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) ∧
      ∃ vs0 : ArrVals,
        EgInv F0 F_cur h vs0 ∧
        vs0.arena = vs1.arena ∧ vs0.values = vs1.values ∧
        vs0.watch_vec = vs1.watch_vec ∧ vs0.watch_stk = vs1.watch_stk ∧
        vs0.work_stk1 = vs1.work_stk1 ∧ vs0.red_refs = vs1.red_refs ∧
        (∀ idx < g_start.toNat, vs0.scratch_buf[idx]? = vs1.scratch_buf[idx]?) ∧
        CongClHtInv h vs0 g_cap.toNat ht_sz.toNat ∧
        (64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
          ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat) ∧
        CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0 ∧
        (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp0)
    (fun (_, p0, _, ()) _ => h.arena_len.toNat - p0.toNat) ?_ ?_
  · intro J0 hJ0
    sym =>
      fsteps
      ftactic =>
          have hlim0_init : 64 ≤ ht_sz.toNat → (0#64 : BitVec 64).toNat ≤ ht_lim.toNat ∧
              ht_sz.toNat ≤ (0#64 : BitVec 64).toNat +
                egHtEmptyCnt vs1.scratch_buf g_cap.toNat ht_sz.toNat := by
            intro h64
            have hl := hlim2 h64
            change 0 ≤ ht_lim.toNat ∧ ht_sz.toNat ≤ 0 + _
            omega
          exact ⟨Nat.zero_le _, h0_mem, vs1, inv2, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ => rfl),
            hht2, hlim0_init, hseq2, hm2⟩
  · rintro J0 ⟨ht_cnt, p0, tk0, ⟨⟩⟩ mp0
      ⟨hp0_le, hp0_mem, vs0, inv0, ha0, hv0, hwv0, hws0, hws10, hrr0,
       hpref0, hht0, hlim0, hseq0', hmp0⟩ ih0
    rw [Blocks.get_here]
    have har0_l : vs0.arena.length = h.arena_cap.toNat := inv0.arr_lens .arena (by decide)
    refine wp_join_group (ts := []) (fun () m => m = mp0) ?_ ?_
    · rintro _ ⟨⟩ m hm; subst m; rw [Blocks.get_here]
      exact hK ht_cnt p0 tk0 vs0 mp0 inv0 ha0 hv0 hwv0 hws0 hws10 hrr0 hpref0 hht0 hseq0' hmp0
    · intro J0ex hJ0ex
      have hmp0_arr : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp0 := hmp0
      rw [eg_mem_eq_scan] at hmp0; unfold eg_scan_mem at hmp0
      clear hmp0_arr
      dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp0_lt : p0.toNat < h.arena_len.toNat := by assumption
            have hp0_ref : p0.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat := by
              have := hp0_mem.resolve_left (by omega); rwa [ha0]
            have hp0_wf := inv0.arena_inv.refs_wf p0.toNat hp0_ref
            have hp0_arr : p0.toNat < vs0.arena.length := by omega
            have hp02_n : (p0 + 2#64).toNat = p0.toNat + 2 := by bv_omega
            have hp02_arr : (p0 + 2#64).toNat < vs0.arena.length := by omega
            obtain ⟨hp0_tr, hnp0_le, hnp0_mem, _⟩ :=
              eg_arena_next_ok inv0 (by omega) (by rwa [ha0])
            have hnp0_n := eg_arena_np_toNat (ar := vs0.arena) hp0_wf.1 (by omega) hp0_tr
            let np0 := (BitVec.ofNat 32 (arenaNextOff vs0.arena h.arena_len.toNat
              (p0.setWidth 32).toNat)).setWidth 64
            sym =>
              fsteps_nogrp
              ftactic =>
                dsimp only
                have hmp0' : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆
                    ArrSet h congExtractGatesArrs vs0 ⋆ R) mp0 := by
                  rw [eg_hdr_set_res_sz_self, eg_mem_eq_scan]; unfold eg_scan_mem; exact hmp0
                refine eg_call_arenaNext (rsz := h.res_sz) hNext inv0 hmp0' ?_
                dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i64])
                      (fun (ht_cnt', ()) mj => ∃ vs0' : ArrVals, EgInv F0 F_cur h vs0' ∧
                        vs0'.arena = vs1.arena ∧ vs0'.values = vs1.values ∧
                        vs0'.watch_vec = vs1.watch_vec ∧ vs0'.watch_stk = vs1.watch_stk ∧
                        vs0'.work_stk1 = vs1.work_stk1 ∧ vs0'.red_refs = vs1.red_refs ∧
                        (∀ idx < g_start.toNat, vs0'.scratch_buf[idx]? = vs1.scratch_buf[idx]?) ∧
                        CongClHtInv h vs0' g_cap.toNat ht_sz.toNat ∧
                        (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
                          ht_sz.toNat ≤ ht_cnt'.toNat +
                            egHtEmptyCnt vs0'.scratch_buf g_cap.toNat ht_sz.toNat) ∧
                        CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0'.scratch_buf g_start.toNat 0 ∧
                        (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0' ⋆ R) mj) ?_ ?_
                    · rintro _ ⟨ht_cnt', ⟨⟩⟩ mj ⟨vs0', inv0', ha0', hv0', hwv0', hws0', hws10',
                        hrr0', hpref0', hht0', hlim0', hseq0'', hmj⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps
                        · ftactic => rw [hnp0_n]; omega
                        · ftactic =>
                            exact ⟨hnp0_le, by rwa [← ha0], vs0', inv0', ha0', hv0', hwv0', hws0',
                              hws10', hrr0', hpref0', hht0', hlim0', hseq0'', hmj⟩
                    · intro J0h hJ0h
                      have hmp0_arr' : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp0 :=
                        by rw [eg_mem_eq_scan]; unfold eg_scan_mem; exact hmp0
                      have hj0h_same : J0h (ht_cnt, ()) mp0 := hJ0h (ht_cnt, ()) mp0
                        ⟨vs0, inv0, ha0, hv0, hwv0, hws0, hws10, hrr0,
                         hpref0, hht0, hlim0, hseq0', hmp0_arr'⟩
                      clear hmp0_arr' hmp0'
                      dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h4_p0 : (p0 * 4#64).toNat / 4 = p0.toNat :=
                              idx_mul4_div4 (by omega)
                            have hp0_4_arr : (p0 * 4#64).toNat / 4 < vs0.arena.length := by
                              rw [h4_p0]; exact hp0_arr
                            have hng_s : (vs0.arena[(p0 * 4#64).toNat / 4]'hp0_4_arr &&&
                                (524288#32 ||| 4194304#32)) = 0#32 := by assumption
                            have hng_raw : (vs0.arena[p0.toNat]'hp0_arr &&& 0x00480000#32) =
                                0#32 := by
                              rw [← eg_list_getElem_congr h4_p0 hp0_4_arr hp0_arr]
                              simpa only [show (524288#32 ||| 4194304#32 : BitVec 32) =
                                0x00480000#32 from rfl] using hng_s
                            obtain ⟨hng, hsz_eq, hbd_sz⟩ :=
                              eg_clause_hdr_ok inv0 hp0_ref hp0_arr hp02_n hp02_arr hng_raw
                            have h4_p2 : ((p0 + 2#64) * 4#64).toNat / 4 = (p0 + 2#64).toNat :=
                              idx_mul4_div4 (by omega)
                            have hp02_4_arr :
                                ((p0 + 2#64) * 4#64).toNat / 4 < vs0.arena.length := by
                              rw [h4_p2]; exact hp02_arr
                            have hsz_get : vs0.arena[((p0 + 2#64) * 4#64).toNat / 4]'hp02_4_arr =
                                vs0.arena[(p0 + 2#64).toNat]'hp02_arr :=
                              eg_list_getElem_congr h4_p2 hp02_4_arr hp02_arr
                            have hmp0_c : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R)
                                mp0 := by
                              rw [eg_mem_eq_scan]; unfold eg_scan_mem; exact hmp0
                            clear hmp0
                            exact eg_pass0_c5_collect_wp inv0 hp0_ref hng
                              (by rw [hsz_get]; exact hsz_eq)
                              (by rw [hsz_get]; exact hbd_sz) hmp0_c
                              fun c0 c1 c2 c3 c4 usz sat has_false _kk hc5 => by
                                dsimp only
                                refine wp_join_group (ts := [i64, i32, i32, i32, i32, i32])
                                  (fun (ht_cnt', _) mj => ∃ vs0' : ArrVals, EgInv F0 F_cur h vs0' ∧
                                    vs0'.arena = vs1.arena ∧ vs0'.values = vs1.values ∧
                                    vs0'.watch_vec = vs1.watch_vec ∧
                                    vs0'.watch_stk = vs1.watch_stk ∧
                                    vs0'.work_stk1 = vs1.work_stk1 ∧ vs0'.red_refs = vs1.red_refs ∧
                                    (∀ idx < g_start.toNat,
                                      vs0'.scratch_buf[idx]? = vs1.scratch_buf[idx]?) ∧
                                    CongClHtInv h vs0' g_cap.toNat ht_sz.toNat ∧
                                    (64 ≤ ht_sz.toNat → ht_cnt'.toNat ≤ ht_lim.toNat ∧
                                      ht_sz.toNat ≤ ht_cnt'.toNat +
                                        egHtEmptyCnt vs0'.scratch_buf g_cap.toNat ht_sz.toNat) ∧
                                    CongGateSeqOk 64 F_cur h.cur_vars.toNat
                                      vs0'.scratch_buf g_start.toNat 0 ∧
                                    (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs0' ⋆ R) mj)
                                  (fun _ ⟨ht_cnt', _⟩ mj h => by
                                    rw [Blocks.get_here]; exact hJ0h (ht_cnt', ()) mj h)
                                  fun J0c hJ0c => by
                                    have hj0c_same : J0c (ht_cnt, (c0, (c1, (c2, (c3, (c4, ()))))))
                                        mp0 :=
                                      hJ0c (ht_cnt, (c0, (c1, (c2, (c3, (c4, ())))))) mp0
                                        ⟨vs0, inv0, ha0, hv0, hwv0, hws0, hws10, hrr0,
                                          hpref0, hht0, hlim0, hseq0', hmp0_c⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact hj0c_same
                                      · ftactic => exact hj0c_same
                                      · ftactic =>
                                          have hsat_f : sat = false := by assumption
                                          have hhf_f : has_false = false := by assumption
                                          have hu3 : 3 ≤ usz.toNat := by assumption
                                          have hu5 : usz.toNat ≤ 5 := by bv_omega
                                          have hucv_mod :
                                              usz.toNat % 2 ^ 64 ≤ h.cur_vars.toNat := by
                                            assumption
                                          have hucv : usz.toNat ≤ h.cur_vars.toNat := by
                                            rwa [Nat.mod_eq_of_lt (by omega)] at hucv_mod
                                          exact eg_pass0_cas9_ht_wp inv0 hgs hgcap hu3 hu5 hucv
                                            (hc5 hsat_f hhf_f) hp0_ref hht0 hlim0
                                            (fun h64 => (hlim2 h64).1) hmp0_c
                                            fun ht_cnt' a0 a1 a2 a3 a4 vs' m' inv' ha' hv' hwv'
                                              hws' hws1' hrr' hpref' hht' hlim' hm' => by
                                              refine hJ0c (ht_cnt', (a0, (a1, (a2, (a3,
                                                  (a4, ())))))) m'
                                                ⟨vs', inv', ha'.trans ha0, hv'.trans hv0,
                                                  hwv'.trans hwv0, hws'.trans hws0,
                                                  hws1'.trans hws10, hrr'.trans hrr0,
                                                  fun idx hidx => (hpref' idx hidx).trans
                                                    (hpref0 idx hidx),
                                                  hht', hlim',
                                                  congGateSeqOk_frame_slice
                                                    (fun idx _ h => hpref' idx h) hseq0',
                                                  hm'⟩
                                      · ftactic => exact hj0c_same
                                      · ftactic => exact hj0c_same
                                      · ftactic => exact hj0c_same
                        · ftactic => exact hj0h_same
                        · ftactic => exact hj0h_same
        · ftactic => exact rfl
        · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
