/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_bve_get_ternary_clause`
(`Proofs.Gates.kissat_bve_get_ternary_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates

/-- Canonical FrameCalc WP proof for `kissat_bve_get_ternary_clause`. -/
public theorem kissat_bve_get_ternary_clause_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, bveGetTernaryClauseSpec a m Q X →
      Func.wp Γ kissat_bve_get_ternary_clause_body a m Q X := by
  rintro ⟨hp, v_lit, cr, out_off, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hlen, hlay, hout_bd, hout_32, hne0, hne1, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  have hwc := hb.wcap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv := hb.cur_vars_le
  have hal := hb.arena_len_le
  have hwl := hb.wlen_le
  have hscr := hb.scr_min
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hret_false : Q (false, ()) m0 :=
    hQ false h vs m0 (gatesBveHdrRel_refl h) hlen rfl rfl rfl rfl rfl
      (bveFlagsRel_refl vs.values vs.flags) (gateClausesMarkedGarb_refl _ vs.arena)
      rfl (fun _ _ _ _ => rfl) hhidx hm0
  rw [bveElimClauseArrs] at hm0
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hm0
  unfold Func.wp kissat_bve_get_ternary_clause_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_false
    · ftactic => exact hret_false
    · ftactic => exact hret_false
    · ftactic =>
        have hcr_bd : cr.toNat < vs.arena.length := by grind
        have hcr2_lt : cr.toNat + 2 < vs.arena.length := by grind
        let sz := vs.arena[cr.toNat + 2]'hcr2_lt
        have hcr_sz : cr.toNat + 3 + sz.toNat ≤ vs.arena.length := by grind
        refine wp_loop_group (ts := [i32, i32, i32, .bool, .bool, i32])
          (fun rem (l0, l1, l2, sat, too_many, ii, _) mi =>
            m0 = mi ∧ ii.toNat ≤ sz.toNat ∧ rem = sz.toNat - ii.toNat ∧
            ∀ k < ii.toNat, (vs.arena[cr.toNat + 3 + k]?.getD 0#32).toNat <
              2 * h.cur_vars.toNat)
          ?_ ?_
        · rintro J rem ⟨l0, l1, l2, sat, too_many, ii, ⟨⟩⟩ mi hL
            ⟨rfl, hii_le, rfl, hok_k⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => exact hret_false
            · ftactic =>
                refine wp_join_group (ts := [i32, i32, i32, .bool, .bool])
                  (fun (_, _, _, _, _, _) m1 => m1 = m0) ?_ ?_
                · rintro _ ⟨l0', l1', l2', sat', tm', ⟨⟩⟩ m1 hm1
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hL (sz.toNat - (ii + 1#32).toNat)
                        (l0', l1', l2', sat', tm', ii + 1#32, ()) m1
                        (by grind) ⟨hm1.symm, by grind, rfl, fun k hk => by
                          have hii1 : (ii + 1#32).toNat = ii.toNat + 1 := by grind
                          rw [hii1] at hk
                          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
                          · exact hok_k k hlt
                          · have hcr3i : cr.toNat + 3 + ii.toNat < vs.arena.length := by grind
                            rw [List.getElem?_eq_getElem hcr3i, Option.getD_some]
                            grind⟩
                · intro J0 hJ0
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic =>
                        refine wp_join_group (ts := [i32, i32, i32, .bool])
                          (fun (_, _, _, _, _) m1 => m1 = m0) ?_ ?_
                        · rintro _ ⟨l0', l1', l2', tm', ⟨⟩⟩ m1 hm1
                          rw [Blocks.get_here]; dsimp only
                          exact hJ0 (l0', l1', l2', sat, tm', ()) m1 hm1
                        · intro J0a hJ0a
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_group (ts := [i32, i32, i32, .bool])
                                  (fun (_, _, _, _, _) m1 => m1 = m0) ?_ ?_
                                · rintro _ ⟨l0', l1', l2', tm', ⟨⟩⟩ m1 hm1
                                  rw [Blocks.get_here]; dsimp only
                                  exact hJ0a (l0', l1', l2', tm', ()) m1 hm1
                                · intro J0b hJ0b
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact rfl
                                    · ftactic =>
                                        refine wp_join_group (ts := [i32, i32, .bool])
                                          (fun (_, _, _, _) m1 => m1 = m0) ?_ ?_
                                        · rintro _ ⟨l1', l2', tm', ⟨⟩⟩ m1 hm1
                                          rw [Blocks.get_here]; dsimp only
                                          exact hJ0b (l0, l1', l2', tm', ()) m1 hm1
                                        · intro J0c hJ0c
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact rfl
                                            · ftactic =>
                                                refine wp_join_group (ts := [i32, .bool])
                                                  (fun (_, _, _) m1 => m1 = m0) ?_ ?_
                                                · rintro _ ⟨l2', tm', ⟨⟩⟩ m1 hm1
                                                  rw [Blocks.get_here]; dsimp only
                                                  exact hJ0c (l1, l2', tm', ()) m1 hm1
                                                · intro J0d hJ0d
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => exact rfl
                                                    · ftactic => exact rfl
                            · ftactic => exact rfl
            · ftactic =>
                have hii_eq : ii.toNat = sz.toNat := by dsimp only [sz] at *; omega
                have hcr_ok : GateClauseOk vs.arena h.cur_vars.toNat cr.toNat := by
                  refine ⟨?_, ?_⟩
                  · rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
                    exact hcr_sz
                  · intro k hk
                    rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some] at hk
                    exact hok_k k (hii_eq ▸ hk)
                refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
                dsimp only [bveElimClauseSpec, vals, Arg.val]
                refine ⟨h, vs, R, hb, hlen, hcr_ok, hlay, hhidx, ?_,
                  fun h' vs' m' hrel hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb hfr
                    hhidx' hm' => ?_⟩
                · rw [bveElimClauseArrs]
                  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
                  framecalc
                · rw [wp_ret]
                  exact hQ false h' vs' m' hrel hlen' hv' hwv' hws' hqs' hsc'
                    hfl' hgarb
                    (hlen' .scratch_buf (by decide) |>.trans
                      (by rcases hrel with ⟨_, _, _, rfl⟩; exact hscr_len.symm))
                    (fun k hk _ hne => hfr.2 k hk (by omega)) hhidx' hm'
            · ftactic => exact hret_false
            · ftactic => exact hret_false
            · ftactic =>
                have ho0 : out_off.toNat < vs.scratch_buf.length := by omega
                have ho1 : (out_off + 1#32).toNat < vs.scratch_buf.length := by
                  grind
                refine wp_join_group (ts := [i32, i32])
                  (fun (_, _, _) m1 => m0 = m1) ?_ ?_
                · rintro _ ⟨l0a, l1a, ⟨⟩⟩ m1 hm1
                  subst hm1
                  rw [Blocks.get_here]; dsimp only
                  refine wp_join_group (ts := [i32, i32])
                    (fun (_, _, _) m2 => m0 = m2) ?_ ?_
                  · rintro _ ⟨l0b, l2b, ⟨⟩⟩ m2 hm2
                    subst hm2
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hret_false
                      · ftactic =>
                          have ho1_eq : (out_off + 1#32).toNat = out_off.toNat + 1 := by grind
                          let scr' := (vs.scratch_buf.set out_off.toNat l1a).set
                            (out_off + 1#32).toNat l2b
                          let vs' := vs.set .scratch_buf scr'
                          have hlen' : ArrLensOk h bveElimClauseArrs vs' :=
                            arrLensOk_set hlen .scratch_buf scr'
                              (List.length_set.trans (List.length_set.trans hscr_len))
                          have hidx' : (vs'.scratch_buf[bveHeapIdx h]?.getD
                              0#32).toNat ≤ h.cur_vars.toNat := by
                            dsimp only [vs', scr', ArrVals.set]
                            rw [List.getElem?_set_ne (by rw [ho1_eq]; omega),
                              List.getElem?_set_ne (by omega)]
                            exact hhidx
                          refine hQ true h vs' _ (gatesBveHdrRel_refl h)
                            hlen' rfl rfl rfl rfl rfl
                            (bveFlagsRel_refl vs.values vs.flags)
                            (gateClausesMarkedGarb_refl _ vs.arena)
                            (by simp only [vs', scr', arrset_simp, List.length_set])
                            (fun k hk hor _ => ?_) hidx' ?_
                          · dsimp only [vs', scr', ArrVals.set]
                            rw [List.getElem?_set_ne (by rw [ho1_eq]; omega),
                              List.getElem?_set_ne (by omega)]
                          · rw [bveElimClauseArrs]
                            simp only [ArrSet.cons, ArrSet.nil, vs', arrset_simp]
                            framecalc
                  · intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact rfl
                      · ftactic => exact rfl
                · intro J1 hJ1
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic => exact rfl
        · intro J hJ
          simp only [wp_jump]
          exact hJ sz.toNat (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, false, false,
            0#32, ()) m0 ⟨rfl, by simp, rfl, fun _ hk => absurd hk (by simp)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
