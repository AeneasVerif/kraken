/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_resume_sparse_nosort` (`Proofs.Dense.kissat_resume_sparse_nosort`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Src.Dense

private theorem cnfOfClauses_empty_unsat : (cnfOfClauses ([[]] : List (List Nat))).Unsat :=
  unsat_of_entails_nil (entails_mem_cnfOfClauses (by simp))

private theorem cnfOfClauses_empty_entails (c : CNF.Clause Nat) :
    (cnfOfClauses ([[]] : List (List Nat))).EntailsClause c :=
  CNF.entails_clause_def.mpr fun τ hev =>
    absurd hev (by rw [CNF.Sat, cnfOfClauses_empty_unsat τ]; decide)

private theorem watchSliceOk_empty_cnf {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l p n : Nat}
    (hw : WatchSliceOk F_cur cv al ar wstk l p n) :
    WatchSliceOk [[]] cv al ar wstk l p n := by
  induction hw with
  | empty => exact .empty
  | bin h0 hb hn hl _ _ ih => exact .bin h0 hb hn hl (cnfOfClauses_empty_entails _) ih
  | large h0 h1 hf hc hr _ ih => exact .large h0 h1 hf hc hr ih

private theorem level0WitnessInv_unsat_set_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : Level0WitnessInv F0 F_cur h vs) (hdm : h.dense_mode = 0#64) (hunsat : F0.Unsat) :
    Level0WitnessInv F0 [[]] (h.set_inconsistent 1#64) vs := by
  have hwS : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw.watches; unfold ModeWatchesInv at hm; simpa [hdm] using hm
  have hwS' : WatchesInv [[]] h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk :=
    ⟨hwS.layout, fun l hl => watchSliceOk_empty_cnf (hwS.slices l hl)⟩
  have hmw' : ModeWatchesInv [[]] h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      0#64 vs.arena vs.watch_vec vs.watch_stk := by
    unfold ModeWatchesInv; simp [hwS']
  refine
    { cur_level_zero := hw.cur_level_zero
      ext_sound := ⟨(fun c hc l hl => by
        simp only [List.mem_singleton] at hc; subst hc; cases hl), fun _ => hunsat⟩
      inconsistent_sound := fun _ => cnfOfClauses_empty_unsat
      arena := { hw.arena with entails := fun _ _ _ => cnfOfClauses_empty_entails _ }
      watches := by change ModeWatchesInv [[]] _ _ _ h.dense_mode _ _ _; rw [hdm]; exact hmw'
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_true_iff := hw.vals_true_iff
      vals_false_iff := hw.vals_false_iff
      lvl_zero := hw.lvl_zero
      level0_sound := fun _ _ => cnfOfClauses_empty_entails _
      trail_pos_inv := hw.trail_pos_inv
      level0_rsn_none := hw.level0_rsn_none
      srch_ok := hw.srch_ok }

private theorem rsn_m6_trans {ext0 ext1 ext2 : List (BitVec 64)}
    (h01 : M6ExtW2aRel ext0 ext1) (h12 : M6ExtW2aRel ext1 ext2) :
    M6ExtW2aRel ext0 ext2 := fun hinit =>
  let ⟨hi1, hp1⟩ := h01 hinit
  let ⟨hi2, hp2⟩ := h12 hi1
  ⟨hi2, fun k hk1 hk8 => (hp2 k hk1 hk8).trans (hp1 k hk1 hk8)⟩

private theorem rsn_m6_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

private theorem rsn_ret20 {trackTrail : Bool}
    {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hX : FullHdr} {ext extX : List (BitVec 64)} {vsX : ArrVals}
    {R : Mem 64 → Prop} {mX : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hHFr : HdrFrameOps HFr)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hm6g : M6Geom hp extX) (hm6r : ExtRel ext extX)
    (hfr : HFr h hX) (hb : DenseHdrBounds hX) (hlen : ArrLensOk hX resumeSparseArrs vsX)
    (hw : Level0WitnessInv F0 F_cur hX vsX)
    (hwat : DenseWatchLargeOk hX vsX)
    (hnd : ArenaVarsNodup hX.arena_len.toNat vsX.arena)
    (hll : LastLearnedWf hX.arena_len.toNat vsX.arena vsX.last_learned)
    (hdm : hX.dense_mode = 0#64)
    (hte : trackTrail = true → h.trail_end.toNat ≤ hX.trail_end.toNat)
    (hfl : hX.fuel.toNat ≤ h.fuel.toNat) (hunsat : F0.Unsat)
    (hm : (Eq ((hX.set_inconsistent 1#64).At hp) ⋆ array64 (hp - 2304#64) extX ⋆
      ArrSet hX resumeSparseArrs vsX ⋆ F hp hX ⋆ R) mX)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext ext' → HFr h h' → DenseHdrBounds h' →
      ArrLensOk h' resumeSparseArrs vs' → (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      h'.dense_mode = 0#64 → (trackTrail = true → h.trail_end.toNat ≤ h'.trail_end.toNat) →
      h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆
        F hp h' ⋆ R) m' → Q (r, ()) m') :
    Q (20#64, ()) mX := by
  let hI := hX.set_inconsistent 1#64
  refine hQ 20#64 hI extX vsX mX hm6g hm6r
    (hHFr.trans hfr (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) { hb with }
    (fun a ha => by rw [expectedArrLen_congr_hdr (h := hX) (h' := hI) rfl]; exact hlen a ha)
    ⟨[[]], level0WitnessInv_unsat_set_inc hw hdm hunsat⟩
    (denseWatchLargeOk_congr hwat rfl rfl rfl rfl rfl rfl rfl) hnd hll hdm hte hfl
    (Or.inr (Or.inr rfl)) (fun _ => hunsat) ?_
  rw [← ArrSet.congr_hdr (h := hX) (h' := hI) rfl,
    ← hF hp hX hI ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl]
  exact hm

/-- Framed WP soundness proof for `kissat_resume_sparse_nosort`. -/
public theorem kissat_resume_sparse_nosort_wp_framed (Γ : Env) (trackTrail : Bool)
    (HFr : FullHdr → FullHdr → Prop) (hHFr : HdrFrameOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hCollect : Γ.Has "kissat_sparse_collect" (sparseCollectL0SpecWith trackTrail HFr F))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateL0SpecWith HFr ExtRel F)) :
    ∀ a m Q X, resumeSparseSpecWith trackTrail HFr ExtRel F a m Q X →
      Func.wp Γ kissat_resume_sparse_nosort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g0, hb0, hm6c0, hlen0, ⟨F_cur0, hw0⟩,
    hnd0, hll0, hdm0, hm0, hQ⟩
  let St := FullHdr × List (BitVec 64) × ArrVals × List (List Nat)
  let Inv : St → Mem 64 → Prop := fun (hL, extL, vsL, F_curL) ml =>
    M6Geom hp extL ∧ ExtRel ext extL ∧ HFr h hL ∧ DenseHdrBounds hL ∧
    DenseM6CapBounds hL ∧ ArrLensOk hL resumeSparseArrs vsL ∧
    Level0WitnessInv F0 F_curL hL vsL ∧
    (DenseWatchLargeOk hL vsL ∨ DenseWatchesInv F_curL hL.cur_vars.toNat hL.arena_len.toNat
      hL.wlen.toNat vsL.arena vsL.watch_vec vsL.watch_stk) ∧
    ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
    LastLearnedWf hL.arena_len.toNat vsL.arena vsL.last_learned ∧ hL.dense_mode = 0#64 ∧
    (trackTrail = true → h.trail_end.toNat ≤ hL.trail_end.toNat) ∧
    hL.fuel.toNat ≤ h.fuel.toNat ∧
    (Eq (hL.At hp) ⋆ array64 (hp - 2304#64) extL ⋆ ArrSet hL resumeSparseArrs vsL ⋆
      F hp hL ⋆ R) ml
  unfold Func.wp kissat_resume_sparse_nosort_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let h0 := h.set_dense_mode 0#64
      have hdw0 : DenseWatchesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
          vs.arena vs.watch_vec vs.watch_stk := by
        have hm := hw0.watches
        change DenseWatchesInv F_cur0 h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
          vs.arena vs.watch_vec vs.watch_stk
        unfold ModeWatchesInv at hm
        simp only [hdm0, ↓reduceIte] at hm
        exact hm
      have hdm_w0 : ModeWatchesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
          0#64 vs.arena vs.watch_vec vs.watch_stk := by
        unfold ModeWatchesInv; simp only [↓reduceIte]; exact denseWatchesInv_toWatchesInv hdw0
      have hw0' : Level0WitnessInv F0 F_cur0 h0 vs := { hw0 with watches := hdm_w0 }
      refine wp_join_group (ts := []) (fun _ mE => ∃ (st : St),
        M6Geom hp st.2.1 ∧ ExtRel ext st.2.1 ∧ HFr h st.1 ∧ DenseHdrBounds st.1 ∧
        DenseM6CapBounds st.1 ∧ ArrLensOk st.1 resumeSparseArrs st.2.2.1 ∧
        Level0WitnessInv F0 st.2.2.2 st.1 st.2.2.1 ∧ DenseWatchLargeOk st.1 st.2.2.1 ∧
        ArenaVarsNodup st.1.arena_len.toNat st.2.2.1.arena ∧
        LastLearnedWf st.1.arena_len.toNat st.2.2.1.arena st.2.2.1.last_learned ∧
        st.1.dense_mode = 0#64 ∧
        (trackTrail = true → h.trail_end.toNat ≤ st.1.trail_end.toNat) ∧
        st.1.fuel.toNat ≤ h.fuel.toNat ∧
        (Eq (st.1.At hp) ⋆ array64 (hp - 2304#64) st.2.1 ⋆
          ArrSet st.1 resumeSparseArrs st.2.2.1 ⋆ F hp st.1 ⋆ R) mE) ?_ ?_
      · rintro _ ⟨⟩ mE ⟨⟨hE, extE, vsE, F_curE⟩, hm6gE, hm6rE, hfrE, hbE, _, hlenE, hwE, hwatE,
          hndE, hllE, hdmE, hteE, hflE, hmE⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hQ 1#64 hE extE vsE mE hm6gE hm6rE hfrE hbE hlenE ⟨F_curE, hwE⟩ hwatE hndE hllE
              hdmE hteE hflE (Or.inr (Or.inl rfl)) (fun h1 => by cases h1) hmE
      · intro _ hBreak
        refine wp_while_state0 (α := St) (fun st => h.max_vars.toNat - st.1.trail_end.toNat)
          Inv ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hLoop (h0, ext, vs, F_cur0) _
                ⟨hm6g0, hExtRefl ext, hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                  { hb0 with }, { hm6c0 with }, hlen0, hw0', Or.inr hdw0, hnd0, hll0, rfl,
                  fun _ => Nat.le_refl _, Nat.le_refl _, ?_⟩
              rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
                ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl]; framecalc
        · rintro _ ⟨hL, extL, vsL, F_curL⟩ ml
            ⟨hm6gL, hm6rL, hfrL, hbL, hm6cL, hlenL, hwL, hdwL, hndL, hllL, hdmL, hteL, hflL, hmL⟩
            hLoop
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hCollect _ ml _ X ?_)
              dsimp only [sparseCollectL0SpecWith, vals, Arg.val]
              refine ⟨hL, F0, F_curL, vsL, array64 (hp - 2304#64) extL ⋆ R,
                hbL, hm6cL, hlenL, hwL, hdwL, hndL, hllL, hdmL, by framecalc, ?_⟩
              intro sr h2 vs2 m2 hfr2 hb2 hlen2 hw2 hwat2 hnd2 hll2 hdm2 hfl2 hte2 hsr hsr1 hsr2 hm2
              have hfr02 := hHFr.trans hfrL hfr2
              have hm6c2 : DenseM6CapBounds h2 :=
                ⟨by have hd : h2.delayed_cap = hL.delayed_cap :=
                      congrArg FullHdrCfg.delayed_cap (hHFr.cfg hfr2)
                    rw [hd]; exact hm6cL.delayed_cap_lt,
                 by have hs : h2.scratch_cap = hL.scratch_cap :=
                      congrArg FullHdrCfg.scratch_cap (hHFr.cfg hfr2)
                    rw [hs]; exact hm6cL.scratch_cap_lt⟩
              have hte02 : trackTrail = true → h.trail_end.toNat ≤ h2.trail_end.toNat :=
                fun ht => Nat.le_trans (hteL ht) (hte2 ht)
              have hfl02 : h2.fuel.toNat ≤ h.fuel.toNat := by rw [hfl2]; exact hflL
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact rsn_ret20 hHFr hF hm6gL hm6rL hfr02 hb2 hlen2 hw2 hwat2 hnd2 hll2 hdm2
                      hte02 hfl02 (hsr2 (by assumption)) (by framecalc) hQ
                · ftactic =>
                    exact hQ 0#64 h2 extL vs2 m2 hm6gL hm6rL hfr02 hb2 hlen2 ⟨F_curL, hw2⟩ hwat2
                      hnd2 hll2 hdm2 hte02 hfl02 (Or.inl rfl) (fun h0 => by cases h0) (by framecalc)
                · ftactic =>
                    refine wp_join_group (ts := []) (fun _ m3 =>
                      ∃ h3 : FullHdr, HFr h h3 ∧ DenseHdrBounds h3 ∧ DenseM6CapBounds h3 ∧
                        ArrLensOk h3 resumeSparseArrs vs2 ∧ Level0WitnessInv F0 F_curL h3 vs2 ∧
                        DenseWatchLargeOk h3 vs2 ∧
                        ArenaVarsNodup h3.arena_len.toNat vs2.arena ∧
                        LastLearnedWf h3.arena_len.toNat vs2.arena vs2.last_learned ∧
                        h3.dense_mode = 0#64 ∧ h3.trail_end = h2.trail_end ∧
                        h3.fuel.toNat ≤ h.fuel.toNat ∧
                        (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) extL ⋆
                          ArrSet h3 resumeSparseArrs vs2 ⋆ F hp h3 ⋆ R) m3) ?_ ?_
                    · rintro _ ⟨⟩ m3 ⟨h3, hfr3, hb3, hm6c3, hlen3, hw3, hwat3, hnd3, hll3, hdm3,
                        hte3, hfl3, hm3⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_of_spec _ _ (hProp _ m3 _ X ?_)
                          dsimp only [searchPropagateL0SpecWith, vals, Arg.val]
                          refine ⟨h3, F0, F_curL, extL, vs2, R, hm6gL, hb3, hm6c3, hlen3, hw3,
                            hwat3,
                            hnd3, hll3, hdm3, hm3, ?_⟩
                          intro pr h4 ext4 vs4 m4 hm6g4 hm6r4 hfr4 hb4 hlen4 hw4 hwat4 hnd4 hll4
                            hdm4
                            hte4 hfl4 hpr hpr1 hm4
                          have hfr04 := hHFr.trans hfr3 hfr4
                          have hm6r04 := hExtTrans hm6rL hm6r4
                          have hm6c4 : DenseM6CapBounds h4 :=
                            ⟨by have hd : h4.delayed_cap = h3.delayed_cap :=
                                  congrArg FullHdrCfg.delayed_cap (hHFr.cfg hfr4)
                                rw [hd]; exact hm6c3.delayed_cap_lt,
                             by have hs : h4.scratch_cap = h3.scratch_cap :=
                                  congrArg FullHdrCfg.scratch_cap (hHFr.cfg hfr4)
                                rw [hs]; exact hm6c3.scratch_cap_lt⟩
                          have hte04 : trackTrail = true → h.trail_end.toNat ≤ h4.trail_end.toNat :=
                            fun ht => by
                              have := hte02 ht; rw [hte3] at hte4; omega
                          have hfl04 : h4.fuel.toNat ≤ h.fuel.toNat := Nat.le_trans hfl4 hfl3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact rsn_ret20 hHFr hF hm6g4 hm6r04 hfr04 hb4 hlen4 hw4 hwat4 hnd4
                                  hll4 hdm4 hte04 hfl04 (hpr1 (by assumption)) (by framecalc) hQ
                            · ftactic =>
                                exact ⟨(h4, ext4, vs4, F_curL), hm6g4, hm6r04, hfr04, hb4, hm6c4,
                                  hlen4, hw4, hwat4, hnd4, hll4, hdm4, hte04, hfl04, hm4⟩
                            · ftactic =>
                                have hsr_eq1 : sr = 1#64 := by
                                  have hne2 : sr ≠ 2#64 := by assumption
                                  have hne3 : sr ≠ 3#64 := by assumption
                                  have hne0 : sr ≠ 0#64 := by assumption
                                  rcases hsr with rfl | rfl | rfl | rfl
                                  · exact absurd rfl hne0
                                  · rfl
                                  · exact absurd rfl hne2
                                  · exact absurd rfl hne3
                                have hlt_te : hL.trail_end.toNat < h4.trail_end.toNat := by
                                  have := hsr1 hsr_eq1; rw [hte3] at hte4; omega
                                have hte4_le : h4.trail_end.toNat ≤ h.max_vars.toNat := by
                                  have h1 := hb4.trail_end_le; have h2 := hb4.cur_vars_le
                                  have hmv : h4.max_vars = h.max_vars :=
                                    congrArg FullHdrCfg.max_vars (hHFr.cfg hfr04)
                                  rw [hmv] at h2; omega
                                refine hLoop (h4, ext4, vs4, F_curL) m4 ?_
                                  ⟨hm6g4, hm6r04, hfr04, hb4, hm6c4, hlen4, hw4, Or.inl hwat4,
                                    hnd4, hll4, hdm4, hte04, hfl04, hm4⟩
                                change h.max_vars.toNat - h4.trail_end.toNat <
                                  h.max_vars.toNat - hL.trail_end.toNat
                                omega
                    · intro _ hUnfl
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            let hU := h2.set_unflushed 0#64
                            refine ⟨hU,
                              hHFr.trans hfr02
                                (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
                              { hb2 with }, { hm6c2 with },
                              (fun a ha => by
                                rw [expectedArrLen_congr_hdr (h := h2) (h' := hU) rfl]
                                exact hlen2 a ha),
                              { hw2 with cur_level_zero := hw2.cur_level_zero },
                              denseWatchLargeOk_congr hwat2 rfl rfl rfl rfl rfl rfl rfl,
                              hnd2, hll2, hdm2, rfl, hfl02, ?_⟩
                            rw [← ArrSet.congr_hdr (h := h2) (h' := hU) rfl,
                              ← hF hp h2 hU ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl]
                            framecalc
                        · ftactic =>
                            exact ⟨h2, hfr02, hb2, hm6c2, hlen2, hw2, hwat2, hnd2, hll2, hdm2, rfl,
                              hfl02, by framecalc⟩

/-- Unframed small-footprint WP soundness proof for `kissat_resume_sparse_nosort`. -/
public theorem kissat_resume_sparse_nosort_wp (Γ : Env)
    (hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec) :
    ∀ a m Q X, resumeSparseNosortSpec a m Q X →
      Func.wp Γ kissat_resume_sparse_nosort_body a m Q X :=
  fun a m Q X hs =>
    kissat_resume_sparse_nosort_wp_framed Γ true DenseHdrFrame denseHdrFrame_ops M6ExtW2aRel
      rsn_m6_refl rsn_m6_trans denseEmpFrame
      (fun hp h h' hf _ => denseEmpFrame_cfgEq hp h h' hf.cfg)
      (fun a' m' Q' X' hs' =>
        hCollect a' m' Q' X' (sparseCollectL0SpecWith_of_spec a' m' Q' X' hs'))
      (fun a' m' Q' X' hs' =>
        hProp a' m' Q' X' (searchPropagateL0SpecWith_of_spec a' m' Q' X' hs'))
      a m Q X (resumeSparseNosortSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
