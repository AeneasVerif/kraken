/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_on_the_fly_subsume
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_on_the_fly_subsume`
(`Proofs.Deduce.kissat_on_the_fly_subsume`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem otfsSubsume_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsSubsumeArrs vs = array (t := i32) h.arena vs.arena := by
  simp only [otfsSubsumeArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]

private theorem setGlue_preserves_cutCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h h' : FullHdr} {vs : ArrVals} {cref : Nat} {ng : BitVec 32}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (hcv : h'.cur_vars = h.cur_vars) (hal_eq : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (href : cref ∈ arenaClauseRefs h vs.arena) (hng : ng.toNat < 2 ^ 19)
    (hoom : h'.oom = h.oom := by rfl) :
    let hdr' := (arenaHdr vs.arena cref &&& ~~~phGlueMask) ||| ng
    let ar' := vs.arena.set cref hdr'
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut h' vs' ∧
    arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena ∧
    ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
  have hbits := bv32_setGlue_bits (arenaHdr vs.arena cref) ng hng
  have hres := arenaHdr_upd_preserves_cutCore hw hal hcv hal_eq hwl hte hcl hdm hinc href
    hbits.2 (Or.inl hbits.1) hoom
  exact ⟨hres.1, hres.2.1, fun r hr =>
    ⟨(hres.2.2 r hr).1, (hres.2.2 r hr).2.1, (hres.2.2 r hr).2.2.2 hbits.1⟩⟩

private theorem clearRed_preserves_cutCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h h' : FullHdr} {vs : ArrVals} {cref : Nat}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (hcv : h'.cur_vars = h.cur_vars) (hal_eq : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (href : cref ∈ arenaClauseRefs h vs.arena)
    (hoom : h'.oom = h.oom := by rfl) :
    let hdr' := arenaHdr vs.arena cref &&& ~~~phRed
    let ar' := vs.arena.set cref hdr'
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut h' vs' ∧
    arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena ∧
    ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
  have hbits := bv32_clear_red_bits (arenaHdr vs.arena cref)
  have hres := arenaHdr_upd_preserves_cutCore hw hal hcv hal_eq hwl hte hcl hdm hinc href
    hbits.2.1 (Or.inl hbits.1) hoom
  exact ⟨hres.1, hres.2.1, fun r hr =>
    ⟨(hres.2.2 r hr).1, (hres.2.2 r hr).2.1, (hres.2.2 r hr).2.2.2 hbits.1⟩⟩

private theorem list_idx_congr {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem list_set_congr {α : Type _} {xs : List α} {i j : Nat} {a b : α}
    (hij : i = j) (hab : a = b) : xs.set i a = xs.set j b := by
  subst hij; subst hab; rfl

private theorem otfsSubsumeOk_upd {h : FullHdr} {vs : ArrVals} {ag nr ni : BitVec 64}
    {ar' : List (BitVec 32)} (hok : OtfsSubsumeOk h vs) (har : ar'.length = h.arena_cap.toNat) :
    OtfsSubsumeOk (otfsSubsumeHdr h ag nr ni) { vs with arena := ar' } := by
  cases h; exact { hok with arena_len_arr := har }

/-- Canonical `Func.wp` proof for `kissat_on_the_fly_subsume` (`deduce`). -/
public theorem kissat_on_the_fly_subsume_wp (Γ : Env) :
    ∀ a m Q X, otfsSubsumeSpec a m Q X →
      Func.wp Γ kissat_on_the_fly_subsume_body a m Q X := by
  rintro ⟨hp, new_confl, old_ctype, old_cref, to_bin, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, cut, h, vs, R, hok, hw, hpre, hm, hQ⟩
  have hself : otfsSubsumeHdr h h.arena_garbage h.num_redundant h.num_irred = h := by cases h; rfl
  have hsame : Q () m := hQ vs.arena h.arena_garbage h.num_irred h.num_redundant m
    (by rw [hself]; exact hok)
    (by rw [hself]; exact hw)
    (by rw [hself])
    (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (by rw [hself]; exact hm)
  rw [otfsSubsume_arrSet_eq] at hm
  by_cases hct : old_ctype = 2#64
  · subst hct
    by_cases hcr : old_cref = 0xFFFFFFFF#64
    · subst hcr
      unfold kissat_on_the_fly_subsume_body Func.wp
      sym =>
        fsteps_nogrp
        · ftactic => exact hsame
    · obtain ⟨hold_ref, hnew_ref, hnonact⟩ := hpre rfl hcr
      have hmv32 := hok.max_vars_lt; have hac32 := hok.arena_cap_lt
      unfold dimacsBound at hmv32 hac32
      have hwf := hw.arena.refs_wf old_cref.toNat hold_ref
      have har_len := hok.arena_len_arr; have har_le := hok.arena_len_le
      have hcr_bd : old_cref.toNat + 2 < vs.arena.length := by omega
      have hcr_mul4 : (old_cref * 4#64).toNat / 4 = old_cref.toNat := by
        rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hcr2_mul4 : ((old_cref + 2#64) * 4#64).toNat / 4 = old_cref.toNat + 2 := by
        rw [BitVec.toNat_mul, BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
          show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      let dhdr := vs.arena[old_cref.toNat]'(by omega)
      let ar1 := vs.arena.set old_cref.toNat (dhdr ||| phGarb)
      have har1_len : ar1.length = h.arena_cap.toNat := by simp [ar1, har_len]
      let ag1 : BitVec 64 :=
        h.arena_garbage + 3#64 + (vs.arena[old_cref.toNat + 2]'(by omega)).setWidth 64
      have har_hdr_c : arenaHdr vs.arena old_cref.toNat = dhdr := by
        unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have har1_def :
          ar1 = vs.arena.set old_cref.toNat (arenaHdr vs.arena old_cref.toNat ||| phGarb) := by
        rw [har_hdr_c]
      let h1 : FullHdr := otfsSubsumeHdr h ag1 h.num_redundant h.num_irred
      let vs1 : ArrVals := { vs with arena := ar1 }
      have hmg1 := markGarb_preserves_cutCore (h' := h1) hw (by omega) rfl rfl rfl rfl rfl rfl rfl
        hold_ref fun idx hidx hcond hne hlg => hnonact idx hidx hcond hne hlg
      dsimp only at hmg1
      rw [← har1_def] at hmg1
      obtain ⟨hw1, hrefs1, hprops1⟩ := hmg1
      have hok1 : OtfsSubsumeOk h1 vs1 :=
        { hok with arena_len_arr := har1_len }
      have hdone (ni1 nr1 : BitVec 64) (ml : Mem 64)
          (hml : (Eq ((otfsSubsumeHdr h ag1 nr1 ni1).At hp) ⋆
            array (t := i32) h.arena ar1 ⋆ R) ml) : Q () ml := by
        let h_fin := otfsSubsumeHdr h ag1 nr1 ni1
        let vs_fin := { vs with arena := ar1 }
        refine hQ ar1 ag1 ni1 nr1 ml { hok1 with }
          (deduceCutCoreInvW_with_hdr hw1 rfl rfl rfl rfl rfl rfl rfl)
          (by unfold arenaClauseRefs; exact hrefs1)
          (fun r hr => ⟨(hprops1 r hr).2.1, fun hne => (hprops1 r hr).2.2 (hne rfl)⟩) ?_
        rw [otfsSubsume_arrSet_eq]
        exact hml
      unfold kissat_on_the_fly_subsume_body Func.wp
      sym =>
        fsteps_nogrp
        · ftactic => exact hsame
        · ftactic =>
            rename_i pk_ag hpk_ag _ _ _ hmem_ag
            subst pk_ag
            have hpk_ne : (old_cref * 4#64).toNat / 4 ≠
                ((old_cref + 2#64) * 4#64).toNat / 4 := by omega
            have hval_ag : (vs.arena.set ((old_cref * 4#64).toNat / 4)
                (vs.arena[(old_cref * 4#64).toNat / 4]'(by rw [har_len]; omega) ||| 524288#32))[
                ((old_cref + 2#64) * 4#64).toNat / 4]'(by
                  rw [List.length_set, har_len]; omega) =
                vs.arena[old_cref.toNat + 2]'(by omega) := by
              rw [List.getElem_set_ne hpk_ne (by rw [List.length_set, har_len]; omega)]
              exact list_idx_congr (by rw [har_len]; omega) (by omega) hcr2_mul4
            have har_pk : vs.arena.set ((old_cref * 4#64).toNat / 4)
                (vs.arena[(old_cref * 4#64).toNat / 4]'(by rw [har_len]; omega) ||| 524288#32) =
                ar1 := by
              dsimp only [ar1, dhdr, phGarb]
              exact list_set_congr hcr_mul4 (congrArg (· ||| 524288#32)
                (list_idx_congr (by rw [har_len]; omega) (by omega) hcr_mul4))
            rw [hval_ag, har_pk] at hmem_ag
            refine wp_join_group (ts := []) (fun () mj => Q () mj) ?_ ?_
            · rintro _ ⟨⟩ mj hmj
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic => exact hmj
            · intro _ hJtop
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_group (ts := []) (fun () mnr =>
                      ∃ nr1 : BitVec 64,
                        (Eq ((otfsSubsumeHdr h ag1 nr1 h.num_irred).At hp) ⋆
                          array (t := i32) h.arena ar1 ⋆ R) mnr) ?_ ?_
                    · rintro _ ⟨⟩ mnr ⟨nr1, hmnr⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := []) (fun () mj2 => Q () mj2) ?_ ?_
                          · rintro _ ⟨⟩ mj2 hmj2
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hmj2
                          · intro _ hJred
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hdone h.num_irred nr1 mnr hmnr
                              · ftactic =>
                                  have hnc_ref := hnew_ref (by assumption)
                                  have hnc_wf := hw.arena.refs_wf new_confl.toNat hnc_ref
                                  have hnc_bd : new_confl.toNat < ar1.length := by
                                    rw [har1_len]; omega
                                  have hnc_ref1 : new_confl.toNat ∈ arenaClauseRefs h1 ar1 := by
                                    rw [hrefs1]; exact hnc_ref
                                  have hnc_z : (new_confl.setWidth 64).toNat = new_confl.toNat :=
                                    bv32_setWidth64_toNat new_confl
                                  have hnc_mul4 : (new_confl.setWidth 64 * 4#64).toNat / 4 =
                                      new_confl.toNat := by
                                    rw [BitVec.toNat_mul, hnc_z,
                                      show (4#64 : BitVec 64).toNat = 4 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]; omega
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group (ts := []) (fun () mj3 => Q () mj3)
                                        ?_ ?_
                                      · rintro _ ⟨⟩ mj3 hmj3
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact hmj3
                                      · intro _ hJglue
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine wp_join_group (ts := [])
                                                (fun () mj4 => Q () mj4) ?_ ?_
                                              · rintro _ ⟨⟩ mj4 hmj4
                                                rw [Blocks.get_here]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => exact hmj4
                                              · intro _ hJst
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      rename_i pk_gl hpk_gl _ hmem_gl
                                                      subst pk_gl
                                                      let chdr := ar1[new_confl.toNat]'hnc_bd
                                                      let dg : BitVec 32 := dhdr &&& phGlueMask
                                                      let hdr2 := (chdr &&& ~~~phGlueMask) ||| dg
                                                      let ar2 := ar1.set new_confl.toNat hdr2
                                                      have hchdr_eq : arenaHdr ar1 new_confl.toNat =
                                                          chdr := by
                                                        unfold arenaHdr
                                                        rw [List.getElem?_eq_getElem hnc_bd,
                                                          Option.getD_some]
                                                      have hdg_lt : dg.toNat < 2 ^ 19 :=
                                                        bv32_and_glue19_lt dhdr
                                                      let h2 := otfsSubsumeHdr h ag1 nr1 h.num_irred
                                                      have hsg := setGlue_preserves_cutCore
                                                        (h := h2) (h' := h2)
                                                        (vs := { vs with arena := ar1 })
                                                        (cref := new_confl.toNat)
                                                        (deduceCutCoreInvW_with_hdr hw1 rfl rfl rfl
                                                          rfl rfl rfl rfl)
                                                        (by rw [har1_len]; exact har_le)
                                                        rfl rfl rfl rfl rfl rfl rfl hnc_ref1 hdg_lt
                                                      dsimp only at hsg
                                                      rw [hchdr_eq] at hsg
                                                      obtain ⟨hw2, hrefs2, hprops2⟩ := hsg
                                                      have hrefs12 : arenaClauseRefs h2 ar2 =
                                                          arenaClauseRefs h vs.arena := by
                                                        rw [hrefs2]
                                                        unfold arenaClauseRefs at hrefs1 ⊢
                                                        rwa [show h2.arena_len = h1.arena_len
                                                          from by cases h; rfl]
                                                      refine hQ ar2 ag1 h.num_irred nr1 _
                                                        (otfsSubsumeOk_upd hok
                                                          (by simp [ar2, har1_len]))
                                                        hw2 hrefs12 (fun r hr => by
                                                          have hr1 : r ∈ arenaClauseRefs h1 ar1 :=
                                                            by rw [hrefs1]; exact hr
                                                          have hr2 : r ∈ arenaClauseRefs h2 ar1 :=
                                                            by
                                                              unfold arenaClauseRefs at hr1 ⊢
                                                              rwa [show h2.arena_len = h1.arena_len
                                                                from by cases h; rfl]
                                                          refine ⟨(hprops2 r hr2).2.1.trans
                                                            (hprops1 r hr).2.1,
                                                            fun hne => (hprops2 r hr2).2.2.trans
                                                              ((hprops1 r hr).2.2 (hne rfl))⟩) ?_
                                                      rw [otfsSubsume_arrSet_eq]
                                                      have hdhdr_c : vs.arena[(old_cref *
                                                          4#64).toNat / 4]'
                                                          (by rw [hcr_mul4]; omega) = dhdr :=
                                                        list_idx_congr (by rw [hcr_mul4]; omega)
                                                          (by omega) hcr_mul4
                                                      rw [hdhdr_c] at hmem_gl
                                                      dsimp only [ar2, hdr2, chdr, dg, phGlueMask]
                                                      framecalc
                                                  · ftactic =>
                                                      exact hdone h.num_irred nr1 _ (by framecalc)
                                          · ftactic =>
                                              exact hdone h.num_irred nr1 _ (by framecalc)
                    · intro _ hJnr
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨h.num_redundant - 1#64, ?_⟩
                            have hheq : otfsSubsumeHdr h ag1 (h.num_redundant - 1#64) h.num_irred =
                                (h.set_arena_garbage ag1).set_num_redundant
                                  (h.num_redundant - 1#64) := by cases h; rfl
                            rw [hheq]
                            dsimp only [ag1, dhdr] at *
                            framecalc
                        · ftactic =>
                            refine ⟨h.num_redundant, ?_⟩
                            have hheq : otfsSubsumeHdr h ag1 h.num_redundant h.num_irred =
                                h.set_arena_garbage ag1 := by cases h; rfl
                            rw [hheq]
                            dsimp only [ag1, dhdr] at *
                            framecalc
                · ftactic =>
                    refine wp_join_group (ts := []) (fun () mni =>
                      ∃ ni1 : BitVec 64,
                        (Eq ((otfsSubsumeHdr h ag1 h.num_redundant ni1).At hp) ⋆
                          array (t := i32) h.arena ar1 ⋆ R) mni) ?_ ?_
                    · rintro _ ⟨⟩ mni ⟨ni1, hmni⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := []) (fun () mj2 => Q () mj2) ?_ ?_
                          · rintro _ ⟨⟩ mj2 hmj2
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hmj2
                          · intro _ hJir
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hdone ni1 h.num_redundant mni hmni
                              · ftactic =>
                                  have hnc_ref := hnew_ref (by assumption)
                                  have hnc_wf := hw.arena.refs_wf new_confl.toNat hnc_ref
                                  have hnc_bd : new_confl.toNat < ar1.length := by
                                    rw [har1_len]; omega
                                  have hnc_ref1 : new_confl.toNat ∈ arenaClauseRefs h1 ar1 := by
                                    rw [hrefs1]; exact hnc_ref
                                  have hnc_z : (new_confl.setWidth 64).toNat = new_confl.toNat :=
                                    bv32_setWidth64_toNat new_confl
                                  have hnc_mul4 : (new_confl.setWidth 64 * 4#64).toNat / 4 =
                                      new_confl.toNat := by
                                    rw [BitVec.toNat_mul, hnc_z,
                                      show (4#64 : BitVec 64).toNat = 4 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]; omega
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i pk_red hpk_red _ hmem_red
                                        subst pk_red
                                        let chdr := ar1[new_confl.toNat]'hnc_bd
                                        let hdr2 := chdr &&& ~~~phRed
                                        let ar2 := ar1.set new_confl.toNat hdr2
                                        have hchdr_eq : arenaHdr ar1 new_confl.toNat = chdr := by
                                          unfold arenaHdr
                                          rw [List.getElem?_eq_getElem hnc_bd, Option.getD_some]
                                        let h2 := otfsSubsumeHdr h ag1 h.num_redundant ni1
                                        have hcr := clearRed_preserves_cutCore (h := h2) (h' := h2)
                                          (vs := { vs with arena := ar1 })
                                          (cref := new_confl.toNat)
                                          (deduceCutCoreInvW_with_hdr hw1 rfl rfl rfl rfl rfl rfl
                                            rfl)
                                          (by rw [har1_len]; exact har_le) rfl rfl rfl rfl rfl rfl
                                          rfl hnc_ref1
                                        dsimp only at hcr
                                        rw [hchdr_eq] at hcr
                                        obtain ⟨hw2, hrefs2, hprops2⟩ := hcr
                                        have hchdr_c :
                                            ar1[(new_confl.setWidth 64 * 4#64).toNat / 4]'
                                              (by rw [hnc_mul4]; exact hnc_bd) = chdr :=
                                          list_idx_congr (by rw [hnc_mul4]; exact hnc_bd) hnc_bd
                                            hnc_mul4
                                        have hstep_red (ni2 nr2 : BitVec 64) (ml : Mem 64)
                                            (hml : (Eq ((otfsSubsumeHdr h ag1 nr2 ni2).At hp) ⋆
                                              array (t := i32) h.arena ar2 ⋆ R) ml) : Q () ml := by
                                          refine hQ ar2 ag1 ni2 nr2 ml
                                            (otfsSubsumeOk_upd hok (by simp [ar2, har1_len]))
                                            (deduceCutCoreInvW_with_hdr hw2 rfl rfl rfl rfl rfl rfl
                                              rfl)
                                            (hrefs2.trans hrefs1) (fun r hr => by
                                              have hr1 : r ∈ arenaClauseRefs h1 ar1 := by
                                                rw [hrefs1]; exact hr
                                              refine ⟨(hprops2 r hr1).2.1.trans (hprops1 r hr).2.1,
                                                fun hne => (hprops2 r hr1).2.2.trans
                                                  ((hprops1 r hr).2.2 (hne rfl))⟩) ?_
                                          rw [otfsSubsume_arrSet_eq]; exact hml
                                        refine wp_join_group (ts := []) (fun () mnr =>
                                          ∃ nr2 : BitVec 64,
                                            (Eq ((otfsSubsumeHdr h ag1 nr2 ni1).At hp) ⋆
                                              array (t := i32) h.arena ar2 ⋆ R) mnr) ?_ ?_
                                        · rintro _ ⟨⟩ mnr ⟨nr2, hmnr⟩
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine hstep_red (ni1 + 1#64) nr2 _ ?_
                                              have hheq : otfsSubsumeHdr h ag1 nr2 (ni1 + 1#64) =
                                                  (otfsSubsumeHdr h ag1 nr2 ni1).set_num_irred
                                                    (ni1 + 1#64) := by cases h; rfl
                                              have hni1_eq :
                                                  (otfsSubsumeHdr h ag1 nr2 ni1).num_irred =
                                                  ni1 := by cases h; rfl
                                              rw [hheq, ← hni1_eq]
                                              framecalc
                                        · intro _ hJnr2
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                refine ⟨h.num_redundant - 1#64, ?_⟩
                                                have hheq : otfsSubsumeHdr h ag1
                                                    (h.num_redundant - 1#64) ni1 =
                                                    (otfsSubsumeHdr h ag1 h.num_redundant
                                                      ni1).set_num_redundant
                                                      (h.num_redundant - 1#64) := by cases h; rfl
                                                have hnr_eq : (otfsSubsumeHdr h ag1
                                                    h.num_redundant ni1).num_redundant =
                                                    h.num_redundant := by cases h; rfl
                                                rw [hheq, ← hnr_eq]
                                                dsimp only [ar2, hdr2, chdr, phRed]
                                                framecalc
                                            · ftactic =>
                                                refine ⟨h.num_redundant, ?_⟩
                                                dsimp only [ar2, hdr2, chdr, phRed]
                                                framecalc
                                    · ftactic => exact hdone ni1 h.num_redundant _ (by framecalc)
                    · intro _ hJni
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨h.num_irred - 1#64, ?_⟩
                            have hheq : otfsSubsumeHdr h ag1 h.num_redundant (h.num_irred - 1#64) =
                                (h.set_arena_garbage ag1).set_num_irred
                                  (h.num_irred - 1#64) := by cases h; rfl
                            rw [hheq]
                            dsimp only [ag1, dhdr] at *
                            framecalc
                        · ftactic =>
                            refine ⟨h.num_irred, ?_⟩
                            have hheq : otfsSubsumeHdr h ag1 h.num_redundant h.num_irred =
                                h.set_arena_garbage ag1 := by cases h; rfl
                            rw [hheq]
                            dsimp only [ag1, dhdr] at *
                            framecalc
  · unfold kissat_on_the_fly_subsume_body Func.wp
    sym =>
      fsteps_nogrp
      · ftactic => exact hsame

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
