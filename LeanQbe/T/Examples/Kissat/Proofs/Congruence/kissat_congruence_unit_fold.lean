/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_mark_trail
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_unit_fold`
(`Proofs.Congruence.kissat_congruence_unit_fold`)

Certifies `Src.Congruence.kissat_congruence_unit_fold` against canonical
`Spec.Congruence.congUnitFoldSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem uf_carve_values (h : FullHdr) (vs : ArrVals) :
    ArrSet h congUnitFoldArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h (congUnitFoldArrs.filter (· ∉ [.values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congUnitFoldArrs) (vs := vs) [.values]
    (by decide) congUnitFoldArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

private theorem uf_carve_assignUnit (h : FullHdr) (vs : ArrVals) :
    ArrSet h congUnitFoldArrs vs =
      (ArrSet h assignUnitArrs vs ⋆
        ArrSet h (congUnitFoldArrs.filter (· ∉ assignUnitArrs)) vs) :=
  ArrSet.carve assignUnitArrs assignUnitArrs_sub_unitFold congUnitFoldArrs_nodup (by decide)

private theorem uf_carve_denseProp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congUnitFoldArrs vs =
      (ArrSet h densePropArrs vs ⋆
        ArrSet h (congUnitFoldArrs.filter (· ∉ densePropArrs)) vs) :=
  ArrSet.carve densePropArrs densePropArrs_sub_unitFold congUnitFoldArrs_nodup (by decide)

private theorem uf_carve_markTrail (h : FullHdr) (vs : ArrVals) :
    ArrSet h congUnitFoldArrs vs =
      (ArrSet h congMarkTrailArrs vs ⋆
        ArrSet h (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs) :=
  ArrSet.carve congMarkTrailArrs congMarkTrailArrs_sub_unitFold
    congUnitFoldArrs_nodup (by decide)

private theorem uf_mark_ret_step (Γ : Env)
    (hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec)
    (Q : Post [i64]) (X : XPost) (hp : BitVec 64) (prev_te : BitVec 64)
    (lit ep : BitVec 32) (r : BitVec 64)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : CongCoreState F0 F_cur congUnitFoldArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congUnitFoldArrs vs ⋆ R) m)
    (hQ_ret : ∀ vs' m', CongCoreState F0 F_cur congUnitFoldArrs h0 h vs0 vs' →
      (Eq (h.At hp) ⋆ ArrSet h congUnitFoldArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons (fun (_ : Tup Val []) => Expr.ret (Arg.imm r, PUnit.unit))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool,
            args := (Arg.var (t := i32) lit, Arg.imm (t := i32) 4294967295#32, PUnit.unit) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.call (as := [i64, i64, i32]) (bs := []) "kissat_congruence_mark_trail"
              (Arg.var (t := i64) hp, Arg.var (t := i64) prev_te, Arg.var (t := i32) ep,
                PUnit.unit)
              fun _ => Expr.jump Js.fst PUnit.unit)
            (Expr.jump Js.fst PUnit.unit)) m := by
  let RetPost : Mem 64 → Prop := fun m' =>
    ∃ vs', CongCoreState F0 F_cur congUnitFoldArrs h0 h vs0 vs' ∧
      (Eq (h.At hp) ⋆ ArrSet h congUnitFoldArrs vs' ⋆ R) m'
  refine wp_join0 RetPost ?_ ?_
  · rintro J_r m_r ⟨vs', hst', hm'⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hQ_ret vs' m_r hst' hm'
  · intro J_r hJr
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm_mt : (Eq (h.At hp) ⋆ ArrSet h congMarkTrailArrs vs ⋆
              (ArrSet h (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs ⋆ R)) m := by
            rw [uf_carve_markTrail] at hm
            framecalc
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hMark
          refine ⟨F_cur, h, vs, _, hst.core.bounds.max_vars_lt, hst.core.bounds.cur_vars_le,
            hst.core.bounds.trail_end_le,
            fun a ha => hst.arr_lens a (congMarkTrailArrs_sub_unitFold ha),
            hst.repr_inv, hm_mt, ?_⟩
          intro repr' tmk' m_mt _ hlen_mt hrepr_mt hm_mt'
          let vs' := (vs.set .repr repr').set .tarjan_mark tmk'
          have hst' := cg_coreState_of_markTrail hst hlen_mt hrepr_mt
          have hm_pack : (Eq (h.At hp) ⋆ ArrSet h congUnitFoldArrs vs' ⋆ R) m_mt := by
            have hrest : ArrSet h (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs' =
                ArrSet h (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs :=
              ArrSet.congr_vals fun a ha => by
                have hf := (List.mem_filter.mp ha).2
                simp only [decide_eq_true_eq] at hf
                have hnr : a ≠ .repr := fun he => hf (he ▸ (by decide))
                have hnt : a ≠ .tarjan_mark := fun he => hf (he ▸ (by decide))
                dsimp only [vs']
                rw [ArrVals.get_set_ne _ hnt tmk', ArrVals.get_set_ne _ hnr repr']
            have hmt_eq : ArrSet h congMarkTrailArrs vs' =
                ArrSet h congMarkTrailArrs ((vs.set .repr repr').set .tarjan_mark tmk') := rfl
            rw [uf_carve_markTrail, hrest, hmt_eq]
            framecalc
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨vs', hst', hm_pack⟩
      · ftactic => exact ⟨vs, hst, hm⟩

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_unit_fold`. -/
public theorem kissat_congruence_unit_fold_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec) :
    ∀ a m Q X, congUnitFoldSpec a m Q X →
      Func.wp Γ kissat_congruence_unit_fold_body a m Q X := by
  rintro ⟨hp, lit, ep, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h, vs, R, hlen, hdc, hrepr, hlit, hm0, hQ⟩
  have hst0 := cg_coreState_init hlen hdc hrepr
  have hfinish : ∀ r h' vs' m', CongCoreState F0 F_cur congUnitFoldArrs h h' vs vs' →
      r = 0#64 ∨ r = 1#64 ∨ r = 2#64 →
      (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congUnitFoldArrs vs' ⋆ R) m' → Q (r, ()) m' := by
    intro r h' vs' m' hst' hr h2 hm'
    exact hQ r h' vs' m' hst'.hdr.cfg hst'.arr_lens hst'.core hst'.hdr.cur_vars hst'.hdr.fuel
      hst'.hdr.arena_len hst'.hdr.tmp_len hst'.hdr.min_clr_len hst'.hdr.extend_len
      hst'.hdr.delayed_len hst'.hdr.d_eq hst'.arena_refs hst'.repr_inv hr h2 hm'
  unfold Func.wp kissat_congruence_unit_fold_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let UnitPost : Mem 64 → Prop := fun m' =>
        ∃ h' vs', CongCoreState F0 F_cur congUnitFoldArrs h h' vs vs' ∧
          (Eq (h'.At hp) ⋆ ArrSet h' congUnitFoldArrs vs' ⋆ R) m'
      refine wp_join0 UnitPost ?_ ?_
      · rintro J_1 m_j ⟨hj, vsj, hstj, hmj⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmj_dp : (Eq (hj.At hp) ⋆ ArrSet hj densePropArrs vsj ⋆
                (ArrSet hj (congUnitFoldArrs.filter (· ∉ densePropArrs)) vsj ⋆ R)) m_j := by
              rw [uf_carve_denseProp] at hmj
              framecalc
            refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hDenseProp
            refine ⟨hj, F0, F_cur, vsj, _, hstj.core.bounds,
              fun a ha => hstj.arr_lens a (densePropArrs_sub_unitFold ha),
              cg_coreDense_to_level0 hstj.core, hstj.core.nodup, hstj.core.dense_nonzero,
              hmj_dp, ?_⟩
            intro dp_ok hd vsd_raw md hd_frame hdb_d hlen_dp hlw_d hnodup_d hte_le
              hdp_ok hdp_false hmd
            let vsd := cgOverlay densePropArrs vsd_raw vsj
            have hst_d := cg_coreState_of_denseProp hstj hd_frame hdb_d hlen_dp hlw_d
              hnodup_d hte_le
            have hmd_pack : (Eq (hd.At hp) ⋆ ArrSet hd congUnitFoldArrs vsd ⋆ R) md := by
              have hrest : ArrSet hj (congUnitFoldArrs.filter (· ∉ densePropArrs)) vsj =
                  ArrSet hd (congUnitFoldArrs.filter (· ∉ densePropArrs)) vsj :=
                ArrSet.congr_hdr hd_frame.hdr.cfg
              rw [cgOverlay_arrSet densePropArrs_sub_unitFold congUnitFoldArrs_nodup (by decide)]
              rw [← hrest]
              framecalc
            clear hmj hmj_dp hmd
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact uf_mark_ret_step Γ hMark Q X hp h.trail_end lit ep 1#64 hst_d hmd_pack
                    fun vs' m' hst' hm' => hfinish 1#64 hd vs' m' hst' (Or.inr (Or.inl rfl))
                      (fun h2 => absurd h2 (by decide)) hm'
              · ftactic =>
                  have hfail := hdp_false (by assumption)
                  exact uf_mark_ret_step Γ hMark Q X hp h.trail_end lit ep 2#64 hst_d hmd_pack
                    fun vs' m' hst' hm' => hfinish 2#64 hd vs' m' hst' (Or.inr (Or.inr rfl))
                      (fun _ => ⟨hfail.2, hfail.1⟩) hm'
      · intro J_1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hne : lit ≠ 4294967295#32 := by assumption
              have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
                rcases hlit with hEq | ⟨hlt, _⟩
                · exact absurd hEq hne
                · exact hlt
              have hent_lit : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
                rcases hlit with hEq | ⟨_, hent⟩
                · exact absurd hEq hne
                · exact hent
              have hmx_bd := hst0.core.bounds.max_vars_lt
              unfold dimacsBound at hmx_bd
              have hcv_le := hst0.core.bounds.cur_vars_le
              have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
              have hlit_len : lit.toNat < vs.values.length := by omega
              rw [uf_carve_values] at hm0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [← uf_carve_values] at hm0
                    exact hfinish 0#64 h vs m0 hst0 (Or.inl rfl) (fun h2 => absurd h2 (by decide))
                      hm0
                · ftactic =>
                    rw [← uf_carve_values] at hm0
                    have hm_au : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆
                        (ArrSet h (congUnitFoldArrs.filter (· ∉ assignUnitArrs)) vs ⋆ R)) m0 := by
                      rw [uf_carve_assignUnit] at hm0
                      framecalc
                    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
                    refine ⟨F0, F_cur, h, vs, _,
                      cg_assignUnitOk_of_core hst0.core.bounds
                        (fun a ha => hlen a (assignUnitArrs_sub_unitFold ha)) hst0.core.witness,
                      fun _ => hent_lit, hm_au, ?_⟩
                    intro ok te1 prop1 cl1 unass1 unfl1 inc1 ta1 ba1 hl1 qsi1 qss1 qf1 ql1
                      vs1 m1 h1 hpost1 hm1
                    clear hm0 hm_au
                    have hst1 := cg_coreState_of_assignUnit hst0 hpost1
                    have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congUnitFoldArrs vs1 ⋆ R) m1 := by
                      have hrest : ArrSet h (congUnitFoldArrs.filter (· ∉ assignUnitArrs)) vs =
                          ArrSet h1 (congUnitFoldArrs.filter (· ∉ assignUnitArrs)) vs1 := by
                        rw [ArrSet.congr_hdr (h := h) (h' := h1) rfl]
                        exact ArrSet.congr_vals fun a ha => by
                          have hf := (List.mem_filter.mp ha).2
                          simp only [decide_eq_true_eq] at hf
                          exact (hpost1.unowned_eq a hf).symm
                      rw [uf_carve_assignUnit, ← hrest]
                      framecalc
                    clear hm1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨h1, vs1, hst1, hm1_pack⟩
                      · ftactic =>
                          have hfail := hpost1.on_false_lt hlit_lt (by assumption)
                          have hm1_mt : (Eq (h1.At hp) ⋆ ArrSet h1 congMarkTrailArrs vs1 ⋆
                              (ArrSet h1 (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs1 ⋆
                                R)) m1 := by
                            rw [uf_carve_markTrail] at hm1_pack
                            framecalc
                          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hMark
                          refine ⟨F_cur, h1, vs1, _, hst1.core.bounds.max_vars_lt,
                            hst1.core.bounds.cur_vars_le, hst1.core.bounds.trail_end_le,
                            fun a ha => hst1.arr_lens a (congMarkTrailArrs_sub_unitFold ha),
                            hst1.repr_inv, hm1_mt, ?_⟩
                          intro repr' tmk' m_mt _ hlen_mt hrepr_mt hm_mt'
                          let vs2 := (vs1.set .repr repr').set .tarjan_mark tmk'
                          have hst2 := cg_coreState_of_markTrail hst1 hlen_mt hrepr_mt
                          have hm2_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congUnitFoldArrs vs2 ⋆ R)
                              m_mt := by
                            have hrest :
                                ArrSet h1 (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs2 =
                                ArrSet h1 (congUnitFoldArrs.filter (· ∉ congMarkTrailArrs)) vs1 :=
                              ArrSet.congr_vals fun a ha => by
                                have hf := (List.mem_filter.mp ha).2
                                simp only [decide_eq_true_eq] at hf
                                have hnr : a ≠ .repr := fun he => hf (he ▸ (by decide))
                                have hnt : a ≠ .tarjan_mark := fun he => hf (he ▸ (by decide))
                                dsimp only [vs2]
                                rw [ArrVals.get_set_ne _ hnt tmk', ArrVals.get_set_ne _ hnr repr']
                            have hmt_eq : ArrSet h1 congMarkTrailArrs vs2 =
                                ArrSet h1 congMarkTrailArrs
                                  ((vs1.set .repr repr').set .tarjan_mark tmk') := rfl
                            rw [uf_carve_markTrail, hrest, hmt_eq]
                            framecalc
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hfinish 2#64 h1 vs2 m_mt hst2 (Or.inr (Or.inr rfl))
                                (fun _ => ⟨hfail.2, hfail.1⟩) hm2_pack
          · ftactic => exact ⟨h, vs, hst0, hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
