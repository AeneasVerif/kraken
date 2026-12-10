/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_mode
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_resume_sparse_mode`
(`Proofs.Dense.kissat_resume_sparse_mode`)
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
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.Dense

private theorem flushElimArrs_sub_resume :
    collectFlushElimArrs ⊆ resumeSparseArrs := by decide

private theorem rsm_flush_elim_call
    {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {h : FullHdr}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hFlushElim : Γ.Has "kissat_flush_elim_large_clauses" flushElimLargeClausesSpec)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h resumeSparseArrs vs)
    (hw : Level0WitnessInv F0 F_cur h vs)
    (hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hfrok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena)
    (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m)
    (hK : ∀ (ag' nr' ni' : BitVec 64) (ar' : List (BitVec 32)) (m' : Mem 64),
      DenseHdrBounds (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni') →
      ArrLensOk (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni')
        resumeSparseArrs { vs with arena := ar' } →
      Level0WitnessInv F0 F_cur
        (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni')
        { vs with arena := ar' } →
      ArenaVarsNodup
        (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni').arena_len.toNat
        ar' →
      LastLearnedWf
        (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni').arena_len.toNat
        ar' vs.last_learned →
      FirstReducibleOk
        (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni').arena_len.toNat
        (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni').first_reducible
        ar' →
      (Eq ((((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni').At hp) ⋆
        ArrSet (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni')
          resumeSparseArrs { vs with arena := ar' } ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_flush_elim_large_clauses"
      (Arg.var hp, ()) k) m := by
  have hfilt : resumeSparseArrs.filter (· ∉ collectFlushElimArrs) =
      [.level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk, .phases, .q_prev,
       .q_next, .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best,
       .wsort, .last_learned, .delayed, .scratch_buf, .glue_used] := by decide
  rw [ArrSet.carve (h := h) (as := resumeSparseArrs) (vs := vs)
    collectFlushElimArrs flushElimArrs_sub_resume resumeSparseArrs_nodup (by decide), hfilt] at hm
  refine wp_call_of_spec _ _ (hFlushElim (hp, ()) m _ X ?_)
  dsimp only [flushElimLargeClausesSpec, vals, Arg.val]
  refine ⟨h, F_cur, vs, ArrSet h (resumeSparseArrs.filter (· ∉ collectFlushElimArrs)) vs ⋆ R,
    hb.max_vars_lt, hb.arena_cap_lt, hb.cur_vars_le, hb.arena_len_le,
    arrLensOk_mono flushElimArrs_sub_resume hlen, hw.arena, hnd, hw.srch_ok, ?_, ?_⟩
  · rw [hfilt]; exact sep_cast hm (by ac_rfl)
  · intro ag' nr' ni' ar' m' hlen_e' har' hnd' hrefs' hsrch' _ hm'
    let h' := ((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni'
    let vs' : ArrVals := { vs with arena := ar' }
    have hb' : DenseHdrBounds h' := { hb with }
    have hlen' : ArrLensOk h' resumeSparseArrs vs' := fun a ha => by
      cases a with
      | arena => exact hlen_e' .arena (by decide)
      | _ =>
        have hcongr := expectedArrLen_congr_hdr (h := h) (h' := h') rfl
        rw [hcongr]; exact hlen _ ha
    have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
      unfold ModeWatchesInv; simp only [show h'.dense_mode = 0#64 from hdm, ↓reduceIte]
      exact binOnlyWatchesInv_to_watchesInv hbin
    have hw' : Level0WitnessInv F0 F_cur h' vs' :=
      { hw with arena := har', watches := hmw', srch_ok := hsrch' }
    have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned := fun i hi => by
      change vs.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (vs.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat
      rw [hrefs']; exact hll i hi
    have hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena := by
      unfold FirstReducibleOk at hfrok ⊢
      change h.first_reducible = 0xFFFFFFFF#64 ∨
        h.first_reducible.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat
      rwa [hrefs']
    have hfe_eq : ArrSet h' collectFlushElimArrs vs' =
        ArrSet h' collectFlushElimArrs (vs.set .arena ar') := rfl
    have hrest_eq : ArrSet h' (resumeSparseArrs.filter (· ∉ collectFlushElimArrs)) vs' =
        ArrSet h (resumeSparseArrs.filter (· ∉ collectFlushElimArrs)) vs := by
      rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ collectFlushElimArrs := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    refine hK ag' nr' ni' ar' m' hb' hlen' hw' hnd' hll' hfrok' ?_
    rw [ArrSet.carve (h := h') (as := resumeSparseArrs) (vs := vs')
      collectFlushElimArrs flushElimArrs_sub_resume resumeSparseArrs_nodup (by decide),
      hfe_eq, hrest_eq, hfilt]
    exact sep_cast hm' (by ac_rfl)

/-- Framed WP soundness proof for `kissat_resume_sparse_mode`. -/
public theorem kissat_resume_sparse_mode_wp_framed (Γ : Env) (trackTrail : Bool)
    (HFr : FullHdr → FullHdr → Prop) (hHFr : HdrFrameOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hFlushConn : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hFlushElim : Γ.Has "kissat_flush_elim_large_clauses" flushElimLargeClausesSpec)
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateL0SpecWith HFr ExtRel F))
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec) :
    ∀ a m Q X, resumeSparseSpecWith trackTrail HFr ExtRel F a m Q X →
      Func.wp Γ kissat_resume_sparse_mode_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g0, hb0, hm6c0, hlen0, ⟨F_cur0, hw0⟩,
    hnd0, hll0, hfrok0, hdm0, hm0, hQ⟩
  unfold Func.wp kissat_resume_sparse_mode_body
  let h0 := h.set_dense_mode 0#64
  have hdw0 : DenseWatchesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw0.watches
    change DenseWatchesInv F_cur0 h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk
    unfold ModeWatchesInv at hm; simp only [hdm0, ↓reduceIte] at hm; exact hm
  have hdm_w0 : ModeWatchesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      0#64 vs.arena vs.watch_vec vs.watch_stk := by
    unfold ModeWatchesInv; simp only [↓reduceIte]; exact denseWatchesInv_toWatchesInv hdw0
  have hw0' : Level0WitnessInv F0 F_cur0 h0 vs := { hw0 with watches := hdm_w0 }
  have hfr0 : HFr h h0 := hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 20#64 h0 ext vs _ hm6g0 (hExtRefl ext) hfr0 { hb0 with } hlen0
          ⟨F_cur0, hw0'⟩ (fun hne => absurd rfl hne) hnd0 hll0 hfrok0 rfl (Nat.le_refl _)
          (Or.inr (Or.inr rfl))
          (fun _ => hw0'.ext_sound.2 (hw0'.inconsistent_sound (by assumption)))
          rfl (by
            rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
              ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
            framecalc)
    · ftactic =>
        have hoom0 : h0.oom ≠ 0#64 := by assumption
        exact hQ 0#64 h0 ext vs _ hm6g0 (hExtRefl ext) hfr0 { hb0 with } hlen0
          ⟨F_cur0, hw0'⟩ (fun _ hoom => absurd hoom hoom0) hnd0 hll0 hfrok0 rfl (Nat.le_refl _)
          (Or.inl rfl) (fun hc => by cases hc) rfl (by
            rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
              ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
            framecalc)
    · ftactic =>
        refine rsn_flush_large_call (h := h0) (R := array64 (hp - 2304#64) ext ⋆ F hp h0 ⋆ R)
          hFlushConn { hb0 with } hlen0 hw0'.watches ?_ ?_
        · rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
            ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
          framecalc
        · intro wvec1 wstk1 wsort1 wlen1 wu1 m1 hb1 hlen1 hbin1 hm1
          let h1 := (h0.set_wlen wlen1).set_wusable wu1
          let vs1 := ((vs.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
          have hmw1 : ModeWatchesInv F_cur0 h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
              0#64 vs1.arena vs1.watch_vec vs1.watch_stk := by
            unfold ModeWatchesInv; simp only [↓reduceIte]
            exact binOnlyWatchesInv_to_watchesInv hbin1
          have hw1 : Level0WitnessInv F0 F_cur0 h1 vs1 := { hw0' with watches := hmw1 }
          have hfr01 : HFr h h1 :=
            hHFr.trans hfr0 (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          rw [hF hp h0 h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine rsm_flush_elim_call (h := h1)
                (R := array64 (hp - 2304#64) ext ⋆ F hp h1 ⋆ R)
                hFlushElim hb1 hlen1 hw1 hbin1 hnd0 hll0 hfrok0 rfl (sep_cast hm1 (by ac_rfl)) ?_
              intro agE nrE niE arE mE hbE hlenE hwE hndE hllE hfrokE hmE
              let hE := ((h1.set_arena_garbage agE).set_num_redundant nrE).set_num_irred niE
              let vsE : ArrVals := { vs1 with arena := arE }
              have hfr0E : HFr h hE :=
                hHFr.trans hfr01 (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              rw [hF hp h1 hE ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hmE
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine rsn_watch_large_call (h := hE)
                    (R := array64 (hp - 2304#64) ext ⋆ F hp hE ⋆ R)
                    hWatchLarge hbE hlenE hwE hbin1 hndE hllE hfrokE rfl
                    (sep_cast hmE (by ac_rfl)) ?_
                  intro oom2 wlen2 wu2 ar2 wvec2 wstk2 wsort2 m2 hb2 hlen2 hw2 hwat2 hnd2 hll2
                    hfrok2 hgu2 _ hm2
                  let h2 := ((hE.set_oom oom2).set_wlen wlen2).set_wusable wu2
                  let vs2 : ArrVals :=
                    { vsE with
                      arena := ar2, watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
                  have hfr02 : HFr h h2 :=
                    hHFr.trans hfr0E (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                  rw [hF hp hE h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hQ 0#64 h2 ext vs2 _ hm6g0 (hExtRefl ext) hfr02 hb2 hlen2
                          ⟨F_cur0, hw2⟩ (fun _ _ => hwat2) hnd2 hll2 hfrok2 rfl (Nat.le_refl _)
                          (Or.inl rfl) (fun hc => by cases hc) hgu2
                          (sep_cast hm2 (by ac_rfl))
                    · ftactic =>
                        let h2p := h2.set_propagated 0#64
                        have hb2p : DenseHdrBounds h2p :=
                          ⟨hb2.max_vars_lt, hb2.arena_cap_lt, hb2.wcap_lt, hb2.cur_vars_le,
                           hb2.arena_len_le, hb2.wlen_le, hb2.trail_end_le, Nat.zero_le _⟩
                        have hfr02p : HFr h h2p :=
                          hHFr.trans hfr02 (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                        refine wp_call_of_spec _ _ (hProp _ _ _ X ?_)
                        dsimp only [searchPropagateL0SpecWith, vals, Arg.val]
                        refine ⟨h2p, F0, F_cur0, ext, vs2, R, hm6g0, hb2p, { hm6c0 with },
                          (fun a ha => by
                            rw [expectedArrLen_congr_hdr (h := h2) (h' := h2p) rfl]
                            exact hlen2 a ha),
                          { hw2 with arena := hw2.arena },
                          denseWatchLargeOk_congr hwat2 rfl rfl rfl rfl rfl rfl rfl,
                          hnd2, hll2, hfrok2, rfl, ?_, ?_⟩
                        · rw [← ArrSet.congr_hdr (h := h2) (h' := h2p) rfl,
                            ← hF hp h2 h2p ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
                          clear hm2; framecalc
                        · intro pr h3 ext3 vs3 m3 hm6g3 hm6r3 hfr3 hb3 hlen3 hw3 hwat3 hnd3 hll3
                            hfrok3 hdm3 hfl3 _ hpr1 hgu3 _ hm3
                          have hfr03 : HFr h h3 := hHFr.trans hfr02p hfr3
                          have hm6c3 : DenseM6CapBounds h3 :=
                            ⟨by have hd : h3.delayed_cap = h2p.delayed_cap :=
                                  congrArg FullHdrCfg.delayed_cap (hHFr.cfg hfr3)
                                rw [hd]; exact hm6c0.delayed_cap_lt,
                             by have hs : h3.scratch_cap = h2p.scratch_cap :=
                                  congrArg FullHdrCfg.scratch_cap (hHFr.cfg hfr3)
                                rw [hs]; exact hm6c0.scratch_cap_lt⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact rsn_ret20 hHFr hF hm6g3 hm6r3 hfr03 hb3 hlen3 hw3 hnd3
                                  hll3 hfrok3 hdm3 hfl3 (hpr1 (by assumption)) (hgu3.trans hgu2)
                                  (by clear hm3; framecalc) hQ
                            · ftactic =>
                                exact hQ 0#64 h3 ext3 vs3 _ hm6g3 hm6r3 hfr03 hb3 hlen3
                                  ⟨F_cur0, hw3⟩ (fun _ _ => hwat3) hnd3 hll3 hfrok3 hdm3 hfl3
                                  (Or.inl rfl) (fun hc => by cases hc) (hgu3.trans hgu2) hm3
                            · ftactic =>
                                refine wp_join_group (ts := []) (fun _ mJ =>
                                  ∃ (hJ : FullHdr) (extJ : List (BitVec 64)) (vsJ : ArrVals),
                                    M6Geom hp extJ ∧ ExtRel ext extJ ∧ HFr h hJ ∧
                                    DenseHdrBounds hJ ∧ ArrLensOk hJ resumeSparseArrs vsJ ∧
                                    (∃ F_cur', Level0WitnessInv F0 F_cur' hJ vsJ) ∧
                                    DenseWatchLargeOk hJ vsJ ∧
                                    ArenaVarsNodup hJ.arena_len.toNat vsJ.arena ∧
                                    LastLearnedWf hJ.arena_len.toNat vsJ.arena vsJ.last_learned ∧
                                    FirstReducibleOk hJ.arena_len.toNat hJ.first_reducible
                                      vsJ.arena ∧
                                    hJ.dense_mode = 0#64 ∧ hJ.fuel.toNat ≤ h.fuel.toNat ∧
                                    vsJ.glue_used[23]? = vs.glue_used[23]? ∧
                                    (Eq (hJ.At hp) ⋆ array64 (hp - 2304#64) extJ ⋆
                                      ArrSet hJ resumeSparseArrs vsJ ⋆ F hp hJ ⋆ R) mJ) ?_ ?_
                                · rintro _ ⟨⟩ mJ ⟨hJ, extJ, vsJ, hm6gJ, hm6rJ, hfrJ, hbJ, hlenJ,
                                    hwJ, hwatJ, hndJ, hllJ, hfrokJ, hdmJ, hflJ, hguJ, hmJ⟩
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hQ 1#64 hJ extJ vsJ _ hm6gJ hm6rJ hfrJ hbJ hlenJ hwJ
                                        (fun _ _ => hwatJ) hndJ hllJ hfrokJ hdmJ hflJ
                                        (Or.inr (Or.inl rfl)) (fun hc => by cases hc) hguJ
                                        hmJ
                                · intro _ hDone
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine rsn_flush_trail_call (h := h3) (R := F hp h3 ⋆ R)
                                          hFlush hm6g3 hb3 hm6c3 hlen3 hw3 hwat3 hnd3 hll3 hfrok3
                                          hdm3 (sep_cast hm3 (by ac_rfl)) ?_
                                        intro fr h4 ext4 vs4 m4 hm6g4 hm6s4 hfr4 hb4 hlen4 hw4 hwat4
                                          hnd4 hll4 hfrok4 hdm4 hfl4 hfr_cases h20 hgu4 hm4
                                        have hfr04 := hHFr.trans hfr03 (hHFr.of_dense hfr4)
                                        have hm6r04 := hExtTrans hm6r3 (hExtW2a hm6s4)
                                        have hfl04 := Nat.le_trans hfl4 hfl3
                                        have hgu04 := hgu4.trans (hgu3.trans hgu2)
                                        rw [hF hp h3 h4 hfr4] at hm4
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact hQ 20#64 h4 ext4 vs4 _ hm6g4 hm6r04 hfr04 hb4
                                                hlen4 hw4 (fun hne => absurd rfl hne) hnd4 hll4
                                                hfrok4 hdm4 hfl04 (Or.inr (Or.inr rfl))
                                                (fun _ => h20 (by assumption)) hgu04
                                                (sep_cast hm4 (by ac_rfl))
                                          · ftactic =>
                                              exact hQ 0#64 h4 ext4 vs4 _ hm6g4 hm6r04 hfr04 hb4
                                                hlen4 hw4 (fun _ _ => hwat4) hnd4 hll4 hfrok4 hdm4
                                                hfl04 (Or.inl rfl) (fun hc => by cases hc) hgu04
                                                (sep_cast hm4 (by ac_rfl))
                                          · ftactic =>
                                              exact ⟨h4, ext4, vs4, hm6g4, hm6r04, hfr04, hb4,
                                                hlen4, hw4, hwat4, hnd4, hll4, hfrok4, hdm4, hfl04,
                                                hgu04, sep_cast hm4 (by ac_rfl)⟩
                                    · ftactic =>
                                        exact ⟨h3, ext3, vs3, hm6g3, hm6r3, hfr03, hb3, hlen3,
                                          ⟨F_cur0, hw3⟩, hwat3, hnd3, hll3, hfrok3, hdm3, hfl3,
                                          hgu3.trans hgu2, hm3⟩
                                    · ftactic => exact absurd hw3.cur_level_zero (by assumption)

/-- Unframed small-footprint WP soundness proof for `kissat_resume_sparse_mode`. -/
public theorem kissat_resume_sparse_mode_wp (Γ : Env)
    (hFlushConn : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hFlushElim : Γ.Has "kissat_flush_elim_large_clauses" flushElimLargeClausesSpec)
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec) :
    ∀ a m Q X, resumeSparseModeSpec a m Q X →
      Func.wp Γ kissat_resume_sparse_mode_body a m Q X :=
  fun a m Q X hs =>
    kissat_resume_sparse_mode_wp_framed Γ true DenseHdrFrame denseHdrFrame_ops M6ExtW2aRel
      rsn_m6_refl rsn_m6_trans id denseEmpFrame
      (fun hp h h' hf => denseEmpFrame_cfgEq hp h h' hf.cfg)
      hFlushConn hFlushElim hWatchLarge
      (fun a' m' Q' X' hs' =>
        hProp a' m' Q' X' (searchPropagateL0SpecWith_of_spec a' m' Q' X' hs'))
      hFlush a m Q X (resumeSparseModeSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
