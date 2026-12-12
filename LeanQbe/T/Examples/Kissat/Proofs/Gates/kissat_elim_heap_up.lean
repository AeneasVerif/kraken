/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_elim_heap_up`
(`Proofs.Gates.kissat_elim_heap_up`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib

private def HeapUpTailBox (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ R

private theorem heapUp_box {hp : BitVec 64} {h : FullHdr} {ws1 : List (BitVec 32)}
    {ss : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m) :
    (array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ HeapUpTailBox hp h R) m := by
  dsimp only [HeapUpTailBox]
  exact sep_cast hm (by ac_rfl)

private theorem heapUp_unbox {hp : BitVec 64} {h : FullHdr} {ws1 : List (BitVec 32)}
    {ss : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ HeapUpTailBox hp h R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array64 h.sim_sig ss ⋆ R) m := by
  dsimp only [HeapUpTailBox] at hm
  exact sep_cast hm (by ac_rfl)

/-- Canonical FrameCalc WP proof for `kissat_elim_heap_up`. -/
public theorem kissat_elim_heap_up_wp (Γ : Env) :
    ∀ a m Q X, elimHeapUpSpec a m Q X →
      Func.wp Γ kissat_elim_heap_up_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m0 Q X ⟨h, ws1, ss, R, hb, hm0, hQ⟩
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  have hws1 := hb.ws1_len
  have hss := hb.ss_len
  unfold Func.wp kissat_elim_heap_up_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 m0 hws1 hm0
    · ftactic => exact hQ ws1 m0 hws1 hm0
    · ftactic => exact hQ ws1 m0 hws1 hm0
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by bv_arith
        have hlen_le : hlen.toNat ≤ h.cur_vars.toNat := by bv_arith
        have hmv_add : (h.max_vars + v.setWidth 64).toNat = h.max_vars.toNat + v.toNat := by
          rw [BvIndex.bv64_add_toNat (by rw [BvIndex.bv32_zext64_toNat]; pruned_omega),
            BvIndex.bv32_zext64_toNat]
        have hmv_v : ((h.max_vars + v.setWidth 64) * 4#64).toNat / 4 =
            h.max_vars.toNat + v.toNat := by
          rw [BvIndex.bv64_mul4_div4 (by rw [hmv_add]; pruned_omega), hmv_add]
        have hmv_v_lt : ((h.max_vars + v.setWidth 64) * 4#64).toNat / 4 < ws1.length := by
          rw [hmv_v]; pruned_omega
        have hmv_v_nat : h.max_vars.toNat + v.toNat < ws1.length := by pruned_omega
        have hv_ss : v.toNat < ss.length := by pruned_omega
        have hv_ss64 : (v.setWidth 64).toNat < ss.length := by
          rw [bv32_setWidth64_toNat]; exact hv_ss
        let p0 := (ws1[h.max_vars.toNat + v.toNat]'hmv_v_nat).setWidth 64
        have hp0_lt : p0.toNat < hlen.toNat := by dsimp only [p0]; wnf_omega
        have hm0_b := heapUp_box hm0
        clear hm0
        refine wp_loop_break_group (brkTs := [i64]) (lpTs := [i64])
          (fun (pf, _) mf => ∃ ws1f : List (BitVec 32),
            ws1f.length = 2 * h.max_vars.toNat ∧ pf.toNat < hlen.toNat ∧
            (array (t := i32) h.work_stk1 ws1f ⋆ array64 h.sim_sig ss ⋆ HeapUpTailBox hp h R) mf)
          (fun rem (pi, _) mi => ∃ ws1i : List (BitVec 32),
            ws1i.length = 2 * h.max_vars.toNat ∧ pi.toNat < hlen.toNat ∧ rem = pi.toNat ∧
            (array (t := i32) h.work_stk1 ws1i ⋆ array64 h.sim_sig ss ⋆ HeapUpTailBox hp h R) mi)
          ?_ ?_ ?_
        · rintro _ ⟨pf, ⟨⟩⟩ mf ⟨ws1f, hws1f, hpf_lt, hmf⟩
          rw [Blocks.get_here]; dsimp only
          have hpf_mul4 : (pf * 4#64).toNat / 4 = pf.toNat :=
            BvIndex.bv64_mul4_div4 (by pruned_omega)
          have hpf_lt1 : (pf * 4#64).toNat / 4 < ws1f.length := by pruned_omega
          have hmv_v' : ((h.max_vars + v.setWidth 64) * 4#64).toNat / 4 <
              (ws1f.set ((pf * 4#64).toNat / 4) v).length := by
            rw [List.length_set, hws1f, hmv_v]; pruned_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_f pk_f _ hlen_f hm_f
              exact hQ pk_f m_f (by pruned_omega)
                (heapUp_unbox (by rwa [← Std.ExtHashMap.sep_assoc] at hm_f))
        · rintro B L rem ⟨pi, ⟨⟩⟩ mi hB hL ⟨ws1i, hws1i, hpi_lt, rfl, hmi⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨ws1i, hws1i, hpi_lt, hmi⟩
            · ftactic => exact ⟨ws1i, hws1i, hpi_lt, hmi⟩
            · ftactic =>
                rename_i m_n pk_n _ hlen_n hm_n
                have hpi_pos : 0 < pi.toNat := by bv_arith
                have hpar_lt_pi : ((pi - 1#64) >>> 1#64).toNat < pi.toNat := by
                  rw [BvIndex.bv64_lshr1_toNat, BvIndex.bv64_sub1_toNat hpi_pos]
                  pruned_omega
                exact hL ((pi - 1#64) >>> 1#64).toNat (_, ()) m_n hpar_lt_pi
                  ⟨pk_n, by pruned_omega, Nat.lt_trans hpar_lt_pi hpi_lt, rfl,
                    by rwa [← Std.ExtHashMap.sep_assoc] at hm_n⟩
            · ftactic => exact ⟨ws1i, hws1i, hpi_lt, hmi⟩
        · intro B L hB hL
          simp only [wp_jump]
          exact hL p0.toNat (p0, ()) m0 ⟨ws1, hws1, hp0_lt, rfl, hm0_b⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
