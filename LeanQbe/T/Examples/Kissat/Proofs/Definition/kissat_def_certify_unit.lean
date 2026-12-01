/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbPhase2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_def_certify_unit` (`Proofs.Definition.kissat_def_certify_unit`)

Proves:
- `kissat_def_certify_unit_wp_framed`: extra-frame-parameterized WP proof over
  `fbDefCertifyUnitSpecWith F` against `Spec.Kitten.kittenMaxVarsSpec` and `FbCallees.*With F`.
- `kissat_def_certify_unit_wp`: canonical unframed soundness proof against
  `Spec.Definition.defCertifyUnitSpec` and `Proofs.Definition.Deps.assignAtLevel0Spec`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-- Extra-frame-parameterized WP proof of `kissat_def_certify_unit`. -/
public theorem kissat_def_certify_unit_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hOps : FbFrameOps F)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hInit : Γ.Has "kitten_init" (kittenInitUnitSpecWith F))
    (hAdd : Γ.Has "kitten_add_clause" (kittenAddClauseUnitSpecWith F))
    (hSolve : Γ.Has "kitten_solve" (kittenSolveUnitSpecWith F))
    (hAssign : Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith F)) :
    ∀ a m Q X, fbDefCertifyUnitSpecWith F a m Q X →
      Func.wp Γ kissat_def_certify_unit_body a m Q X := by
  rintro ⟨hp, _v, unit, side_off, side_cnt, side_mask, ⟨⟩⟩ m Q X
    ⟨h0, Fg, vs0, R, hb0, hlen0, hvals0, htmk0, h8k, hunit, hcnt, hoff, hmask, hcnt_m7,
      hent, hm0, hQ⟩
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmax_lt : h0.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
  have hscr_lt : h0.scratch_cap.toNat < dimacsBound := hb0.scratch_cap_lt
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.cur_vars_le
  have hvl0 : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have htp0 : vs0.tmp_lits.length = h0.max_vars.toNat := hlen0 .tmp_lits (by decide)
  have har0 : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hws0 : vs0.wsort.length = 2 * h0.max_vars.toNat := hlen0 .wsort (by decide)
  have htm0 : vs0.tarjan_mark.length = 2 * h0.max_vars.toNat := hlen0 .tarjan_mark (by decide)
  have hgu0 : vs0.glue_used.length = 64 := hlen0 .glue_used (by decide)
  have hscr0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  unfold Func.wp kissat_def_certify_unit_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMaxV
      dsimp only [kittenMaxVarsSpec, vals, Arg.val]
      let mv_s : BitVec 32 :=
        BitVec.truncate 32 (BitVec.ofNat 64 (kittenMaxVars h0.scratch_cap.toNat))
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [i32])
            (fun pl m_j => pl.fst.toNat ≤ h0.max_vars.toNat ∧ pl.fst.toNat ≤ 65535 ∧ m_j = m)
            ?_ ?_
          · rintro _ ⟨v24, ⟨⟩⟩ m_j ⟨hv24, hv24_le, rfl⟩
            dsimp only at hv24 hv24_le
            rw [Blocks.get_here]
            apply wp_unroll_group
            intro L25 hL25_raw
            let Rp1 : Mem 64 → Prop :=
              array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
              array (t := i32) h0.glue_used vs0.glue_used ⋆
              ArrSet h0 fbUnitNonWorkArrs vs0 ⋆ F hp h0 ⋆ R
            have hm0_p1 : (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                array (t := i32) h0.arena vs0.arena ⋆ array (t := i32) h0.wsort vs0.wsort ⋆
                array (t := i32) h0.tarjan_mark vs0.tarjan_mark ⋆
                array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆ Rp1) m_j := by
              rw [arrSet_carve_unit_work, arrSet_fbWork_unfold] at hm0
              dsimp only [Rp1]; framecalc
            have hL25 : ∀ (nv' j' : BitVec 32) (ok' ab' : Bool)
                (wsort' tmk' : List (BitVec 32)) (m' : Mem 64),
                wsort'.length = 2 * h0.max_vars.toNat → tmk'.length = 2 * h0.max_vars.toNat →
                nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ h0.cur_vars.toNat →
                FbTmkReg nv'.toNat h0.cur_vars.toNat wsort' tmk' →
                (ok' = true → (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat])) →
                (Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                  array (t := i32) h0.arena vs0.arena ⋆ array (t := i32) h0.wsort wsort' ⋆
                  array (t := i32) h0.tarjan_mark tmk' ⋆
                  array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆ Rp1) m' →
                L25 (nv', ok', ab', j', ()) m' := by
              intro nv' j' ok' ab' wsort' tmk' m' hws' htm' hnv_mv hnv_cv htreg' hent_u hm'
              apply hL25_raw; rw [Blocks.get_here]
              let Rclr : Mem 64 → Prop :=
                Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆
                array (t := i32) h0.arena vs0.arena ⋆
                array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆ Rp1
              have hm'_clr : (array (t := i32) h0.wsort wsort' ⋆
                  array (t := i32) h0.tarjan_mark tmk' ⋆ Rclr) m' := by
                dsimp only [Rclr]; framecalc
              rw [wp_jnz]; simp only [Arg.val]
              constructor
              · intro hok_t
                refine fb_tmk_clear_wp hcv_le hmax_lt hws' htm' hnv_cv htreg' hm'_clr ?_
                intro tmk'' m'' htm'' htmk0'' hm''
                let vs_clr : ArrVals :=
                  { vs0 with tmp_lits := vs0.tmp_lits, wsort := wsort', tarjan_mark := tmk'',
                             glue_used := vs0.glue_used, scratch_buf := vs0.scratch_buf }
                have hm''_u : (Eq (h0.At hp) ⋆ ArrSet h0 defUnitArrs vs_clr ⋆ F hp h0 ⋆ R) m'' := by
                  rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work]
                  dsimp only [Rclr, Rp1] at hm''; framecalc
                have hstep_clr : DefUnitStep Fg false (h0, vs0) (h0, vs_clr) := by
                  have h1 := fb_defUnitStep_work (F := Fg) (h := h0) (vs := vs0)
                    (Nat.le_refl _) htp0 hws' htm'' hgu0 hscr0
                  have hfid : h0.set_fuel h0.fuel = h0 := by cases h0; rfl
                  rwa [hfid] at h1
                exact fb_unit_commit_wp (h0 := h0) (vs0 := vs0) (h1 := h0) (vs1 := vs_clr)
                  hOps hAssign hb0 (fb_defArrLensOk_work hlen0 htp0 hws' htm'' hgu0 hscr0)
                  hvals0 (DefUnitExt.tail (DefUnitExt.refl _) hstep_clr) htmk0''
                  (fun _ _ => rfl) hunit (hent_u hok_t) hm''_u hQ
              · intro _
                refine wp_join_group (ts := [])
                  (fun _ m1 => ∃ tmk1 : List (BitVec 32),
                    tmk1.length = 2 * h0.max_vars.toNat ∧
                    FbTmkReg nv'.toNat h0.cur_vars.toNat wsort' tmk1 ∧
                    (array (t := i32) h0.wsort wsort' ⋆
                      array (t := i32) h0.tarjan_mark tmk1 ⋆ Rclr) m1)
                  ?_ ?_
                · rintro _ _ m1 ⟨tmk1, htm1, htreg1, hm1⟩
                  rw [Blocks.get_here]
                  refine fb_tmk_clear_wp hcv_le hmax_lt hws' htm1 hnv_cv htreg1 hm1 ?_
                  intro tmk'' m'' htm'' htmk0'' hm''
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let vs_ab : ArrVals :=
                        { vs0 with tmp_lits := vs0.tmp_lits, wsort := wsort', tarjan_mark := tmk'',
                                   glue_used := vs0.glue_used, scratch_buf := vs0.scratch_buf }
                      have hm''_u :
                          (Eq (h0.At hp) ⋆ ArrSet h0 defUnitArrs vs_ab ⋆ F hp h0 ⋆ R) m'' := by
                        rw [arrSet_carve_unit_work, arrSet_fbWork_unfold,
                          arrSet_unitNonWork_congr_work]
                        dsimp only [Rclr, Rp1] at hm''; framecalc
                      have hstep_ab : DefUnitStep Fg false (h0, vs0) (h0, vs_ab) := by
                        have h1 := fb_defUnitStep_work (F := Fg) (h := h0) (vs := vs0)
                          (Nat.le_refl _) htp0 hws' htm'' hgu0 hscr0
                        have hfid : h0.set_fuel h0.fuel = h0 := by cases h0; rfl
                        rwa [hfid] at h1
                      exact hQ false h0 vs_ab m'' (DefUnitExt.tail (DefUnitExt.refl _) hstep_ab)
                        htmk0'' (fun _ _ => rfl) hm''_u
                · intro Js_abort hJs_abort
                  have hm'_gu : (Eq (h0.At hp) ⋆ (array (t := i32) h0.glue_used vs0.glue_used ⋆
                      (array (t := i8) h0.values vs0.values ⋆
                       array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
                       array (t := i32) h0.arena vs0.arena ⋆
                       array (t := i32) h0.wsort wsort' ⋆
                       array (t := i32) h0.tarjan_mark tmk' ⋆
                       array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                       ArrSet h0 fbUnitNonWorkArrs vs0 ⋆ F hp h0 ⋆ R))) m' := by
                    dsimp only [Rp1] at hm'; framecalc
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨tmk', htm', htreg', hm'_clr⟩
                    · ftactic => exact ⟨tmk', htm', htreg', hm'_clr⟩
                    · ftactic => exact ⟨tmk', htm', htreg', hm'_clr⟩
                    · ftactic => exact ⟨tmk', htm', htreg', hm'_clr⟩
                    · ftactic =>
                        rename_i hmv_ne
                        have hmv_ne' :
                            BitVec.setWidth 32
                              (BitVec.ofNat 64 (kittenMaxVars h0.scratch_cap.toNat)) ≠ 0#32 :=
                          hmv_ne
                        have hk6_nlt : ¬ ((1280#32 : BitVec 32) +
                            (BitVec.setWidth 32
                              (BitVec.ofNat 64 (kittenMaxVars h0.scratch_cap.toNat)) <<< 1#32) <
                            4192#32) := by
                          have h1 : ¬ ((1280 + (mv_s <<< 1).toNat) % 2 ^ 32 < 4192) := hc
                          intro hlt
                          have hlt_n : (1280#32 + (mv_s <<< 1#32)).toNat < 4192 := hlt
                          rw [BitVec.toNat_add,
                            show (1280#32 : BitVec 32).toNat = 1280 from rfl] at hlt_n
                          exact h1 hlt_n
                        rcases fb_maxv_props hmv_ne' hk6_nlt with
                          ⟨hmin, hmv_nat, _, _, hL_base⟩
                        dsimp only
                        clear hm'_clr hm'
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m_gu pk_gu hpk_gu hlen_gu hm_gu
                            have hgu_len' : pk_gu.length = 64 := hlen_gu.trans hgu0
                            have hgu_33 : pk_gu[33]?.getD 0#32 = 0xFFFFFFFF#32 := by
                              rw [hpk_gu, List.getElem?_set_self (by omega), Option.getD_some]
                            let vs_pre : ArrVals :=
                              { vs0 with tmp_lits := vs0.tmp_lits, wsort := wsort',
                                         tarjan_mark := tmk', glue_used := pk_gu,
                                         scratch_buf := vs0.scratch_buf }
                            have hm_init_pre :
                                (Eq (h0.At hp) ⋆ ArrSet h0 defUnitArrs vs_pre ⋆
                                  F hp h0 ⋆ R) m_gu := by
                              rw [arrSet_carve_unit_work, arrSet_fbWork_unfold,
                                arrSet_unitNonWork_congr_work]
                              framecalc
                            apply wp_call_of_spec; apply hInit
                            refine ⟨h0, vs_pre, R, hb0,
                              fb_defArrLensOk_work hlen0 htp0 hws' htm' hgu_len' hscr0,
                              hmin, by rw [← hmv_nat]; exact hnv_mv,
                              Or.inl hgu_33, hm_init_pre, ?_⟩
                            intro gu_init scr_init m_init
                            dsimp only
                            intro hgu_i hscr_i hpre_i hhwm_i hkinv_i hts_i hlvl_i hnv_i hnas_i hm_i
                            apply wp_unroll_group
                            intro L241 hL241_raw
                            have hL241 : ∀ (j'' : BitVec 32) (ab'' : Bool)
                                (tmp'' gu'' scr'' : List (BitVec 32)) (m'' : Mem 64),
                                tmp''.length = h0.max_vars.toNat → gu''.length = 64 →
                                scr''.length = h0.scratch_cap.toNat →
                                (∀ i < (kittenLayoutOfCap h0.scratch_cap.toNat).k6Base,
                                  scr''[i]? = scr_init[i]?) →
                                KittenInv (kittenLayoutOfCap h0.scratch_cap.toNat)
                                  (fbCertP Fg wsort' nv'.toNat unit.toNat)
                                  (kittenStateOfScratch
                                    (kittenLayoutOfCap h0.scratch_cap.toNat) scr'') →
                                (kittenStateOfScratch
                                  (kittenLayoutOfCap h0.scratch_cap.toNat) scr'').nassump =
                                  0#32 →
                                (Eq (h0.At hp) ⋆ ArrSet h0 defUnitArrs
                                  { vs0 with
                                    tmp_lits := tmp'', wsort := wsort', tarjan_mark := tmk',
                                    glue_used := gu'', scratch_buf := scr'' } ⋆
                                  F hp h0 ⋆ R) m'' →
                                L241 (j'', ab'', ()) m'' := by
                              intro j'' ab'' tmp'' gu'' scr'' m'' ht'' hg'' hs'' hp''
                                hk'' hna'' hm''
                              apply hL241_raw; rw [Blocks.get_here]
                              have hscr_pre' : ∀ i < fidK6Base, scr''[i]? = vs0.scratch_buf[i]? :=
                                fun i hi => by
                                  rw [hp'' i (Nat.lt_of_lt_of_le hi hL_base),
                                    hpre_i i (Nat.lt_of_lt_of_le hi hL_base)]
                              exact fb_tail_wp (all_ok := ab'') hOps hSolve hAssign hb0 hlen0 hvals0
                                ht'' hws' htm' hg'' hs'' hmin hL_base hscr_pre' hunit hnv_cv htreg'
                                hk'' hna'' hm'' hQ
                            clear hL241_raw
                            have hmax_pos : 0 < h0.max_vars.toNat := by omega
                            exact fb_phase2_wp hAdd hb0 hlen0 htp0 hws' htm' hgu_i hscr_i
                              hvals0 hmin
                              (hL_base := hL_base)
                              (fun i hi => hpre_i i (Nat.lt_of_lt_of_le hi hL_base))
                              h8k hcnt hoff hmask hcnt_m7 hent hv24 hv24_le hnv_cv hmax_pos htreg'
                              hhwm_i (hkinv_i (fbCertP Fg wsort' nv'.toNat unit.toNat)) hts_i hlvl_i
                              hnv_i hnas_i hm_i hL241
            clear hL25_raw
            exact fb_phase1_wp (v24 := v24) hb0 hvl0 har0 hws0 htm0 hscr0 hvals0 htmk0 h8k
              hcnt hoff hmask hcnt_m7 hent hm0_p1 hL25
          · intro J33 hJ33
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hmv_lt65 : h0.max_vars.toNat < 65535 := by
                    have h1 : h0.max_vars.toNat < 65535 := hc
                    exact h1
                  have htr : (BitVec.truncate 32 h0.max_vars).toNat = h0.max_vars.toNat := by
                    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by omega)]
                  exact ⟨by rw [htr]; exact Nat.le_refl _, by rw [htr]; omega, rfl⟩
              · ftactic =>
                  have hmv_ge : 65535 ≤ h0.max_vars.toNat := by
                    have h1 : ¬ h0.max_vars.toNat < 65535 := hc
                    omega
                  exact ⟨by change 65535 ≤ h0.max_vars.toNat; exact hmv_ge, by decide, rfl⟩

/-- Canonical unframed WP proof of `kissat_def_certify_unit` against
`Spec.Definition.defCertifyUnitSpec` and `Proofs.Definition.Deps.assignAtLevel0Spec`. -/
public theorem kissat_def_certify_unit_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hInit : Γ.Has "kitten_init" kittenInitUnitSpec)
    (hAdd : Γ.Has "kitten_add_clause" kittenAddClauseUnitSpec)
    (hSolve : Γ.Has "kitten_solve" kittenSolveUnitSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec) :
    ∀ a m Q X, defCertifyUnitSpec a m Q X →
      Func.wp Γ kissat_def_certify_unit_body a m Q X := by
  rintro ⟨hp, v, unit, side_off, side_cnt, side_mask, ⟨⟩⟩ m Q X
    ⟨h0, Fg, vs0, R, hb0, hlen0, hvals0, htmk0, h8k, hunit, hcnt, hoff, hmask, hcnt_m7,
      hent, hm0, hQ⟩
  refine kissat_def_certify_unit_wp_framed Γ defUnitEmpFrame defUnitEmpFrame_fbOps
    hMaxV hInit hAdd hSolve (adapt_assignAtLevel0_emp hAssign)
    (hp, v, unit, side_off, side_cnt, side_mask, ()) m Q X
    ⟨h0, Fg, vs0, R, hb0, hlen0, hvals0, htmk0, h8k, hunit, hcnt, hoff, hmask, hcnt_m7,
      hent, ?_, ?_⟩
  · unfold defUnitEmpFrame; simpa only [sep_emp, emp_sep, sep_assoc] using hm0
  · intro ok h' vs' m' hext htmk' hpre' hm'
    refine hQ ok h' vs' m' hext htmk' hpre' ?_
    unfold defUnitEmpFrame at hm'; simpa only [sep_emp, emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
