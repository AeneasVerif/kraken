/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_forward_flush_large` (`Proofs.Forward.kissat_forward_flush_large`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private def FlushSlicePres (cv l off sz p q : Nat) (wstk0 wstkP : List (BitVec 32)) : Prop :=
  ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
    (WatchSliceOk F_cur cv alen ar wstk0 l off sz →
      WatchSliceOk F_cur cv alen ar wstkP l off (q - off) ∧
      WatchSliceOk F_cur cv alen ar wstk0 l p (off + sz - p)) ∧
    (DenseWatchSliceOk F_cur cv alen ar wstk0 l off sz →
      DenseWatchSliceOk F_cur cv alen ar wstkP l off (q - off) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk0 l p (off + sz - p))

private theorem flushSlicePres_init {cv l off sz : Nat} {wstk0 : List (BitVec 32)} :
    FlushSlicePres cv l off sz off off wstk0 wstk0 := fun _ _ _ =>
  ⟨fun h => ⟨by simp; exact .empty, by simpa using h⟩,
   fun h => ⟨by simp; exact .empty, by simpa using h⟩⟩

private theorem flushSlicePres_step_bin {cv l off sz p q : Nat} {w0 : BitVec 32}
    {wstk0 wstkP : List (BitVec 32)}
    (hp_lt : p < off + sz) (hq_le : off ≤ q) (hq_lt : q < wstkP.length)
    (hw0 : wstk0[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hpre : FlushSlicePres cv l off sz p q wstk0 wstkP) :
    FlushSlicePres cv l off sz (p + 1) (q + 1) wstk0 (wstkP.set q w0) := by
  intro F_cur alen ar
  obtain ⟨hsp, hdn⟩ := hpre F_cur alen ar
  have hq1 : q + 1 - off = q - off + 1 := by omega
  have hp1 : off + sz - (p + 1) = off + sz - p - 1 := by omega
  have hcpy : ∀ k < q - off, (wstkP.set q w0)[off + k]? = wstkP[off + k]? :=
    fun k hk => List.getElem?_set_ne (by omega)
  have hset : (wstkP.set q w0)[off + (q - off)]? = some w0 := by
    have : off + (q - off) = q := by omega
    rw [this, List.getElem?_set_self hq_lt]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hpref, hrem⟩ := hsp h
    obtain ⟨hne, hlt, hent, hrest⟩ := watchSliceOk_step_bin hrem (by omega) hw0 hbin
    rw [hq1, hp1]
    exact ⟨watchSliceOk_append_bin hcpy hpref hset hbin hne hlt hent, hrest⟩
  · obtain ⟨hpref, hrem⟩ := hdn h
    obtain ⟨_, hlt, hent, hrest⟩ := denseSlice_step_bin hrem (by omega) hw0 hbin
    have hne : w0 ≠ 0xFFFFFFFF#32 := by
      have hns := denseWatchSliceOk_ne_sentinel hrem 0 (by omega)
      simpa [hw0] using hns
    rw [hq1, hp1]
    exact ⟨denseWatchSliceOk_append_bin hcpy hpref hset hbin hne hlt hent, hrest⟩

private theorem flushSlicePres_step_large {cv l off sz p q : Nat} {w0 : BitVec 32}
    {wstk0 wstkP : List (BitVec 32)}
    (hp_lt : p < off + sz) (hw0 : wstk0[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32)
    (hpre : FlushSlicePres cv l off sz p q wstk0 wstkP) :
    (p + 1 < off + sz → FlushSlicePres cv l off sz (p + 2) q wstk0 wstkP) ∧
    (¬ p + 1 < off + sz → FlushSlicePres cv l off sz (p + 1) q wstk0 wstkP) := by
  refine ⟨fun hlt2 F_cur alen ar => ?_, fun hge2 F_cur alen ar => ?_⟩
  · obtain ⟨hsp, hdn⟩ := hpre F_cur alen ar
    have hp2 : off + sz - (p + 2) = off + sz - p - 2 := by omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hpref, hrem⟩ := hsp h
      obtain ⟨_, _, _, _, _, hrest⟩ := watchSliceOk_step_large hrem (by omega) hw0 hnb
      rw [hp2]; exact ⟨hpref, hrest⟩
    · obtain ⟨hpref, hrem⟩ := hdn h
      obtain ⟨_, _, _, _, _, _, hrest⟩ := denseSlice_step_occ hrem (by omega) hw0 hnb
      rw [hp2]; exact ⟨hpref, hrest⟩
  · obtain ⟨hsp, hdn⟩ := hpre F_cur alen ar
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_, hrem⟩ := hsp h
      obtain ⟨h2, _⟩ := watchSliceOk_step_large hrem (by omega) hw0 hnb
      omega
    · obtain ⟨_, hrem⟩ := hdn h
      obtain ⟨h2, _⟩ := denseSlice_step_occ hrem (by omega) hw0 hnb
      omega

private theorem flush_modeWatchesInv_step {cv wlen l q : Nat} {dm : BitVec 64}
    {wvec wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hlay' : WatchStackLayout cv wlen (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - watchOff wvec l)))
      wstk')
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hq1 : watchOff wvec l ≤ q) (hq2 : q ≤ watchOff wvec l + watchSize wvec l)
    (hnsz32 : q - watchOff wvec l < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hkeep : ∀ idx, watchOff wvec l ≤ idx → idx < q → wstk'[idx]? = wstk'[idx]?)
    {wstkP : List (BitVec 32)}
    (hpref_eq : ∀ idx, watchOff wvec l ≤ idx → idx < q → wstk'[idx]? = wstkP[idx]?)
    (hpres : FlushSlicePres cv l (watchOff wvec l) (watchSize wvec l)
      (watchOff wvec l + watchSize wvec l) q wstk wstkP) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - watchOff wvec l))
    ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
      ModeWatchesInv F_cur cv alen wlen dm ar wvec' wstk' := by
  intro wvec' F_cur alen ar hm
  have _ := hkeep
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' l = q - watchOff wvec l := by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_self h2l1, Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hsz_ne : ∀ j, j ≠ l → watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchSize; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
  by_cases hdm : dm = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
    refine ⟨hlay', fun j hj => ?_⟩
    rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self]
      have h1 := ((hpres F_cur alen ar).1 (hm.slices j hj)).1
      exact watchSliceOk_relocate (fun k hk => hpref_eq (watchOff wvec j + k) (by omega) (by omega))
        h1
    · rw [hsz_ne j hjl]
      refine watchSliceOk_relocate (fun k hk => ?_) (hm.slices j hj)
      by_cases hszl : watchSize wvec l = 0
      · exact hout (watchOff wvec j + k) (by omega)
      · have hdisj := hlay.disjoint j l hj hl hjl (by omega) (by omega)
        exact hout (watchOff wvec j + k) (by omega)
  · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
    refine ⟨hlay', fun j hj => ?_⟩
    rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self]
      have h1 := ((hpres F_cur alen ar).2 (hm.slices j hj)).1
      exact denseWatchSliceOk_relocate
        (fun k hk => hpref_eq (watchOff wvec j + k) (by omega) (by omega)) h1
    · rw [hsz_ne j hjl]
      refine denseWatchSliceOk_relocate (fun k hk => ?_) (hm.slices j hj)
      by_cases hszl : watchSize wvec l = 0
      · exact hout (watchOff wvec j + k) (by omega)
      · have hdisj := hlay.disjoint j l hj hl hjl (by omega) (by omega)
        exact hout (watchOff wvec j + k) (by omega)

/-- Framed FrameCalc WP soundness proof for `kissat_forward_flush_large`. -/
public theorem kissat_forward_flush_large_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F)) :
    ∀ a m Q X, forwardFlushLargeSpecWith F a m Q X →
      Func.wp Γ kissat_forward_flush_large_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec0, wstk0, wsort0, R, hok0, hlay0, hm0, hQ⟩
  have hmv_lt := hok0.max_vars_lt
  have hwc_lt := hok0.wcap_lt
  unfold dimacsBound at hmv_lt hwc_lt
  have hcv_le := hok0.cur_vars_le
  have hwl_le := hok0.wlen_le
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  let OuterSt := BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)
  let OuterInv : OuterSt → Mem 64 → Prop := fun (l, wuL, wvecL, wstkL) mL =>
    let hL := h.set_wusable wuL
    l.toNat ≤ 2 * h.cur_vars.toNat ∧
    FlushLargeOk hL wvecL wstkL wsort0 ∧
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvecL wstkL ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec0 wstk0 →
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvecL wstkL) ∧
    (∀ j < l.toNat,
      Spec.Arena.arenaWatchLargePairs wstkL (watchOff wvecL j) (watchSize wvecL j) = []) ∧
    (Eq (hL.At hp) ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.wsort wsort0 ⋆ F hp hL ⋆ R) mL
  unfold Func.wp kissat_forward_flush_large_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := OuterSt) (fun st => st.1)
        (fun st => 2 * h.cur_vars.toNat - st.1.toNat) OuterInv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            have hset_self : h.set_wusable h.wusable = h := by cases h; rfl
            exact hLoop (0#64, h.wusable, wvec0, wstk0) m
              ⟨Nat.zero_le _, by simpa [hset_self] using hok0, hlay0, fun _ _ _ hm => hm,
               fun _ hj => by simp at hj, by simpa [hset_self] using hm0⟩
      · rintro _ ⟨l, wuL, wvecL, wstkL⟩ mL ⟨hl_le, hokL, hlayL, hmodeL, hnilL, hmL⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by
                have hcmp : l.toNat < (h.cur_vars <<< 1#64).toNat := by assumption
                rw [hnlits] at hcmp; exact hcmp
              have hwv_len : wvecL.length = 4 * h.max_vars.toNat := hokL.wvec_len
              have hws_len : wstkL.length = h.wcap.toNat := hokL.wstk_len
              have h2l_lt : 2 * l.toNat < wvecL.length := by omega
              have h2l1_lt : 2 * l.toNat + 1 < wvecL.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  let offv : BitVec 64 := BitVec.setWidth 64 (wvecL[2 * l.toNat]'h2l_lt)
                  let szv : BitVec 64 := BitVec.setWidth 64 (wvecL[2 * l.toNat + 1]'h2l1_lt)
                  have hoff_n : offv.toNat = watchOff wvecL l.toNat := by
                    dsimp only [offv]; rw [Dense.bv32_setWidth64_toNat]
                    unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
                  have hsz_n : szv.toNat = watchSize wvecL l.toNat := by
                    dsimp only [szv]; rw [Dense.bv32_setWidth64_toNat]
                    unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                  have hbd := hlayL.bounds l.toNat hl_lt
                  have hend_n : (offv + szv).toNat = offv.toNat + szv.toNat := by
                    grind (instances := 0)
                  have hsum_eq :
                      ((wvecL[2 * l.toNat]'h2l_lt).toNat + (wvecL[2 * l.toNat + 1]'h2l1_lt).toNat) %
                        2 ^ 64 = (offv + szv).toNat := by
                    grind (instances := 0)
                  have hl1_n : (l + 1#64).toNat = l.toNat + 1 := by bv_omega
                  let StepSt := BitVec 64 × List (BitVec 32) × List (BitVec 32)
                  let StepInv : StepSt → Mem 64 → Prop := fun (wu', wvec', wstk') m' =>
                    OuterInv (l + 1#64, wu', wvec', wstk') m'
                  refine wp_join_state0 (α := StepSt) StepInv ?_ ?_
                  · rintro _ ⟨wu', wvec', wstk'⟩ m' hInv'
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLoop (l + 1#64, wu', wvec', wstk') m'
                          (Nat.sub_lt_sub_left hl_lt (by dsimp only; omega)) hInv'
                  · intro _ hStep
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          let InnerSt := BitVec 64 × BitVec 64 × List (BitVec 32)
                          let InnerInv : InnerSt → Mem 64 → Prop := fun (p, q, wstkP) mP =>
                            offv.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧
                            p.toNat ≤ (offv + szv).toNat ∧
                            wstkP.length = h.wcap.toNat ∧
                            (∀ idx, idx < offv.toNat ∨ (offv + szv).toNat ≤ idx →
                              wstkP[idx]? = wstkL[idx]?) ∧
                            (∀ idx, p.toNat ≤ idx → idx < (offv + szv).toNat →
                              wstkP[idx]? = wstkL[idx]?) ∧
                            (∀ idx, offv.toNat ≤ idx → idx < q.toNat →
                              wstkP[idx]? ≠ some 0xFFFFFFFF#32) ∧
                            (∀ idx, offv.toNat ≤ idx → idx < q.toNat →
                              (wstkP[idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) ∧
                            FlushSlicePres h.cur_vars.toNat l.toNat offv.toNat szv.toNat
                              p.toNat q.toNat wstkL wstkP ∧
                            (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i32) h.watch_vec wvecL ⋆
                              array (t := i32) h.watch_stk wstkP ⋆ array (t := i32) h.wsort wsort0 ⋆
                              F hp (h.set_wusable wuL) ⋆ R) mP
                          refine wp_while_state (ts := [i64, i64]) (α := InnerSt)
                            (fun st => (st.1, st.2.1, ()))
                            (fun st => (offv + szv).toNat - st.1.toNat) InnerInv ?_ ?_
                          · intro _ hILoop
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hILoop (offv, offv, wstkL) mL
                                  ⟨by omega, by omega, by omega, hws_len, fun _ _ => rfl,
                                   fun _ _ _ => rfl, fun _ _ _ => by omega,
                                   fun _ _ _ => by omega, flushSlicePres_init, hmL⟩
                          · rintro _ ⟨p, q, wstkP⟩ mP
                              ⟨hq_ge, hqp, hp_le, hwsP_len, houtP, hremP, hnsP, hbinP, hpresP, hmP⟩
                              hILoop
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hp_lt : p.toNat < (offv + szv).toNat := by
                                    rw [← hsum_eq]; assumption
                                  have hp_ws : p.toNat < wstkP.length := by omega
                                  have hq_ws : q.toNat < wstkP.length := by omega
                                  have hw0_eq : wstkL[p.toNat]? = some (wstkP[p.toNat]'hp_ws) := by
                                    rw [← hremP p.toNat (by omega) hp_lt,
                                      List.getElem?_eq_getElem hp_ws]
                                  have hw0_ns : wstkP[p.toNat]'hp_ws ≠ 0xFFFFFFFF#32 := by
                                    intro heq
                                    have hns0 := hlayL.no_sentinel l.toNat hl_lt
                                      (p.toNat - offv.toNat) (by omega)
                                    have hidx : watchOff wvecL l.toNat + (p.toNat - offv.toNat) =
                                        p.toNat := by omega
                                    rw [hidx, hw0_eq, heq] at hns0; exact hns0 rfl
                                  let JInv : InnerSt → Mem 64 → Prop :=
                                    fun st' m' => InnerInv st' m' ∧ p.toNat < st'.1.toNat
                                  refine wp_join_state (ts := [i64, i64]) (α := InnerSt)
                                    (fun st => (st.1, st.2.1, ())) JInv ?_ ?_
                                  · rintro _ ⟨p', q', wstk'⟩ m' ⟨hI', hgt⟩
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hILoop (p', q', wstk') m'
                                          (Nat.sub_lt_sub_left hp_lt hgt) hI'
                                  · intro _ hJ
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i pk pk_h _ hm'
                                          have hbin :
                                              (wstkP[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 := by
                                            assumption
                                          have hpres' := flushSlicePres_step_bin (by omega) hq_ge
                                            hq_ws hw0_eq hbin hpresP
                                          have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
                                          have hq1_n : (q + 1#64).toNat = q.toNat + 1 := by bv_omega
                                          refine hJ (p + 1#64, q + 1#64, pk) _
                                            ⟨⟨by omega, by omega, by omega,
                                              by rw [pk_h]; simp [hwsP_len],
                                              fun idx hi => by
                                                rw [pk_h, List.getElem?_set_ne (by omega)]
                                                exact houtP idx hi,
                                              fun idx h1 h2 => by
                                                rw [pk_h, List.getElem?_set_ne (by omega)]
                                                exact hremP idx (by omega) h2,
                                              fun idx h1 h2 => by
                                                rw [pk_h]
                                                by_cases hxq : idx = q.toNat
                                                · subst hxq; rw [List.getElem?_set_self hq_ws]
                                                  simpa using hw0_ns
                                                · rw [List.getElem?_set_ne (Ne.symm hxq)]
                                                  exact hnsP idx h1 (by omega),
                                              fun idx h1 h2 => by
                                                rw [pk_h]
                                                by_cases hxq : idx = q.toNat
                                                · subst hxq
                                                  rw [List.getElem?_set_self hq_ws,
                                                    Option.getD_some]
                                                  exact hbin
                                                · rw [List.getElem?_set_ne (Ne.symm hxq)]
                                                  exact hbinP idx h1 (by omega),
                                              by rw [pk_h]; simpa [hp1_n, hq1_n] using hpres',
                                              by simpa only [sep_assoc] using hm'⟩,
                                             by dsimp only; omega⟩
                                      · ftactic =>
                                          have hnb :
                                              (wstkP[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by
                                            assumption
                                          have hp1_n : (p + 1).toNat = p.toNat + 1 := by bv_omega
                                          refine wp_join_state1 (α := BitVec 64) id
                                            (fun p' m' => InnerInv (p', q, wstkP) m' ∧
                                              p.toNat < p'.toNat) ?_ ?_
                                          · rintro _ p' m' ⟨hI', hgt⟩
                                            rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact hJ (p', q, wstkP) m' ⟨hI', hgt⟩
                                          · intro _ hJ2
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hlt2 :
                                                      p.toNat + 1 < (offv + szv).toNat := by
                                                    grind (instances := 0)
                                                  have hp2_n :
                                                      (p + 1 + 1).toNat = p.toNat + 2 := by
                                                    bv_omega
                                                  have hpres' := (flushSlicePres_step_large
                                                    (by omega) hw0_eq hnb hpresP).1 (by omega)
                                                  exact ⟨⟨hq_ge, by omega, by omega, hwsP_len,
                                                      houtP, fun idx h1 h2 =>
                                                        hremP idx (by omega) h2, hnsP, hbinP,
                                                      by rw [hp2_n]; exact hpres', hmP⟩,
                                                     by omega⟩
                                              · ftactic =>
                                                  have hge2 :
                                                      ¬ p.toNat + 1 < (offv + szv).toNat := by
                                                    grind (instances := 0)
                                                  have hpres' := (flushSlicePres_step_large
                                                    (by omega) hw0_eq hnb hpresP).2 (by omega)
                                                  exact ⟨⟨hq_ge, by omega, by omega, hwsP_len,
                                                      houtP, fun idx h1 h2 =>
                                                        hremP idx (by omega) h2, hnsP, hbinP,
                                                      by rw [hp1_n]; exact hpres', hmP⟩,
                                                     by omega⟩
                              · ftactic =>
                                  have hp_eq : p.toNat = (offv + szv).toNat := by
                                    have hcmp : ¬ p.toNat < (offv + szv).toNat := by
                                      rw [← hsum_eq]; assumption
                                    omega
                                  let FillSt := BitVec 64 × List (BitVec 32)
                                  let FillInv : FillSt → Mem 64 → Prop := fun (c, wstkC) mC =>
                                    q.toNat ≤ c.toNat ∧ c.toNat ≤ (offv + szv).toNat ∧
                                    wstkC.length = h.wcap.toNat ∧
                                    (∀ idx, idx < offv.toNat ∨ (offv + szv).toNat ≤ idx →
                                      wstkC[idx]? = wstkL[idx]?) ∧
                                    (∀ idx, offv.toNat ≤ idx → idx < q.toNat →
                                      wstkC[idx]? = wstkP[idx]?) ∧
                                    (Eq ((h.set_wusable wuL).At hp) ⋆
                                      array (t := i32) h.watch_vec wvecL ⋆
                                      array (t := i32) h.watch_stk wstkC ⋆
                                      array (t := i32) h.wsort wsort0 ⋆
                                      F hp (h.set_wusable wuL) ⋆ R) mC
                                  refine wp_while_state1 (α := FillSt) (fun st => st.1)
                                    (fun st => (offv + szv).toNat - st.1.toNat) FillInv ?_ ?_
                                  · intro _ hFLoop
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hFLoop (q, wstkP) mP
                                          ⟨by omega, by omega, hwsP_len, houtP, fun _ _ _ => rfl,
                                           hmP⟩
                                  · rintro _ ⟨c, wstkC⟩ mC
                                      ⟨hc_ge, hc_le, hwsC_len, houtC, hprefC, hmC⟩ hFLoop
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i pk pk_h _ hm'
                                          have hc_lt : c.toNat < (offv + szv).toNat := by
                                            rw [← hsum_eq]; assumption
                                          have hc1_n : (c + 1#64).toNat = c.toNat + 1 := by bv_omega
                                          refine hFLoop (c + 1#64, pk) _ ?_ ?_
                                          · exact Nat.sub_lt_sub_left hc_lt (by dsimp only; omega)
                                          · exact ⟨by omega, by omega,
                                              by rw [pk_h]; simp [hwsC_len],
                                              fun idx hi => by
                                                rw [pk_h, List.getElem?_set_ne (by omega)]
                                                exact houtC idx hi,
                                              fun idx h1 h2 => by
                                                rw [pk_h, List.getElem?_set_ne (by omega)]
                                                exact hprefC idx h1 h2,
                                              by simpa only [sep_assoc] using hm'⟩
                                      · ftactic =>
                                          rename_i pk pk_h _ _ mFin hm'
                                          have hq_sub32 : (q - offv).setWidth 32 =
                                              BitVec.ofNat 32 (q.toNat - offv.toNat) := by
                                            grind (instances := 0)
                                          have hlay' : WatchStackLayout h.cur_vars.toNat
                                              h.wlen.toNat (wvecL.set (2 * l.toNat + 1)
                                                (BitVec.ofNat 32 (q.toNat - offv.toNat)))
                                              wstkC := by
                                            refine watchStackLayout_shrink_slice hlayL hl_lt h2l1_lt
                                              (by omega) (by omega)
                                              (fun idx hi => houtC idx (by omega))
                                              (fun idx hidx => ?_)
                                            rw [hprefC (watchOff wvecL l.toNat + idx)
                                              (by omega) (by omega)]
                                            exact hnsP (watchOff wvecL l.toNat + idx)
                                              (by omega) (by omega)
                                          have hmode_step := flush_modeWatchesInv_step
                                            (dm := h.dense_mode) hlayL
                                            (by simpa [hoff_n] using hlay') hl_lt h2l1_lt
                                            (by omega) (by omega) (by omega)
                                            (fun idx hi => houtC idx (by omega))
                                            (fun _ _ _ => rfl)
                                            (fun idx h1 h2 => hprefC idx (by omega) (by omega))
                                            (by simpa [hoff_n, hsz_n, hend_n, hp_eq] using hpresP)
                                          let wuL' := wuL + (offv + szv - q)
                                          have hF_eq : F hp (h.set_wusable wuL) =
                                              F hp (h.set_wusable wuL') :=
                                            hF hp _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          have hset_wu : (h.set_wusable wuL).set_wusable wuL' =
                                              h.set_wusable wuL' := by cases h; rfl
                                          have hpk_eq : pk = wvecL.set (2 * l.toNat + 1)
                                              ((q - offv).setWidth 32) := pk_h
                                          refine hStep (wuL', pk, wstkC) mFin ?_
                                          refine ⟨by omega,
                                            { hokL with
                                              wvec_len := by
                                                rw [hpk_eq, List.length_set]; exact hwv_len
                                              wstk_len := hwsC_len },
                                            by rw [hpk_eq]; simpa [hq_sub32] using hlay',
                                            fun F_cur alen ar hm0' => by
                                              rw [hpk_eq]; simpa [hq_sub32, hoff_n] using
                                                hmode_step F_cur alen ar
                                                  (hmodeL F_cur alen ar hm0'),
                                            fun j hj => by
                                              rcases Nat.lt_or_eq_of_le
                                                  (Nat.lt_succ_iff.mp (hl1_n ▸ hj)) with
                                                  hj_lt | rfl
                                              · have hsz_j : watchSize pk j =
                                                    watchSize wvecL j := by
                                                  unfold watchSize; rw [hpk_eq]
                                                  rw [List.getElem?_set_ne (by omega)]
                                                have hoff_j : watchOff pk j =
                                                    watchOff wvecL j := by
                                                  unfold watchOff; rw [hpk_eq]
                                                  rw [List.getElem?_set_ne (by omega)]
                                                rw [hoff_j, hsz_j]
                                                by_cases hpos : 0 < watchSize wvecL j
                                                · have hout_j : ∀ k < watchSize wvecL j,
                                                      wstkC[watchOff wvecL j + k]? =
                                                        wstkL[watchOff wvecL j + k]? :=
                                                    fun k hk => by
                                                    by_cases hpos_l : 0 < szv.toNat
                                                    · have hdisj := hlayL.disjoint j l.toNat
                                                        (by omega) hl_lt (Nat.ne_of_lt hj_lt) hpos
                                                        (by rw [← hsz_n]; exact hpos_l)
                                                      rw [hend_n] at *
                                                      exact houtC (watchOff wvecL j + k)
                                                        (by rw [hoff_n, hsz_n]; omega)
                                                    · exact houtC (watchOff wvecL j + k)
                                                        (by omega)
                                                  rw [arenaWatchLargePairs_congr hout_j]
                                                  exact hnilL j hj_lt
                                                · have hz : watchSize wvecL j = 0 := by omega
                                                  rw [hz]; rfl
                                              · have hsz_s : watchSize pk l.toNat =
                                                    q.toNat - offv.toNat := by
                                                  unfold watchSize; rw [hpk_eq]
                                                  rw [List.getElem?_set_self h2l1_lt,
                                                    Option.getD_some, hq_sub32,
                                                    bv32_ofNat_toNat (by omega)]
                                                have hoff_s : watchOff pk l.toNat =
                                                    offv.toNat := by
                                                  unfold watchOff at hoff_n ⊢; rw [hpk_eq]
                                                  rw [List.getElem?_set_ne (by omega), ← hoff_n]
                                                rw [hoff_s, hsz_s]
                                                exact arenaWatchLargePairs_eq_nil_of_bin
                                                  fun k hk => by
                                                  have hpk_k := hprefC (offv.toNat + k)
                                                    (by omega) (by omega)
                                                  have hbn := hbinP (offv.toNat + k)
                                                    (by omega) (by omega)
                                                  rwa [hpk_k],
                                            ?_⟩
                                          rw [← hF_eq]
                                          have hm'' : (Eq ((h.set_wusable wuL').At hp) ⋆
                                              (array (t := i32) h.watch_vec pk ⋆
                                               (array (t := i32) h.watch_stk wstkC ⋆
                                                (array (t := i32) h.wsort wsort0 ⋆
                                                 (F hp (h.set_wusable wuL) ⋆ R))))) mFin := by
                                            rw [← hset_wu]; exact hm'
                                          simpa only [sep_assoc] using hm''
                      · ftactic =>
                          exact hStep (wuL, wvecL, wstkL) mL
                            ⟨by omega, hokL, hlayL, hmodeL, fun j hj => by
                               rcases Nat.lt_or_eq_of_le
                                   (Nat.lt_succ_iff.mp (hl1_n ▸ hj)) with hj_lt | rfl
                               · exact hnilL j hj_lt
                               · have hz : watchSize wvecL l.toNat = 0 := by
                                   have h0n : ¬ BitVec.toNat (0#64) <
                                       (wvecL[2 * l.toNat + 1]'h2l1_lt).toNat % 2 ^ 64 := by
                                     assumption
                                   have hmod : (wvecL[2 * l.toNat + 1]'h2l1_lt).toNat % 2 ^ 64 =
                                       (wvecL[2 * l.toNat + 1]'h2l1_lt).toNat :=
                                     Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
                                   have h0pos : (0#64 : BitVec 64).toNat = 0 := rfl
                                   rw [hmod, h0pos] at h0n
                                   have hszv : szv.toNat =
                                       (wvecL[2 * l.toNat + 1]'h2l1_lt).toNat := by
                                     dsimp only [szv]; exact Dense.bv32_setWidth64_toNat _
                                   rw [← hsz_n, hszv]
                                   exact Nat.eq_zero_of_not_pos h0n
                                 rw [hz]; rfl,
                             hmL⟩
          · ftactic =>
              refine wp_join0 (fun mEnd => Q () mEnd) ?_ ?_
              · intro _ mEnd hEnd
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => exact hEnd
              · intro _ hEnd
                have hl_eq : l.toNat = 2 * h.cur_vars.toNat := by
                  have hncmp : ¬ l.toNat < (h.cur_vars <<< 1#64).toNat := by assumption
                  rw [hnlits] at hncmp; omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hDefrag _ mL _ X ?_)
                      dsimp only [defragVectorsSpecWith, vals, Arg.val]
                      refine ⟨h.set_wusable wuL, wvecL, wstkL, wsort0, R, hokL, hlayL, hmL, ?_⟩
                      intro wlen' wvec' wstk' wsort' m' hok' hlay' _ hpres' hm'
                      have hhdr_eq : ((h.set_wusable wuL).set_wlen wlen').set_wusable 0#64 =
                          (h.set_wlen wlen').set_wusable 0#64 := by cases h; rfl
                      rw [hhdr_eq] at hok' hm'
                      rw [wp_jump]
                      exact hEnd m' (hQ wlen' 0#64 wvec' wstk' wsort' m' hok' hlay'
                        (fun j hj => by
                          obtain ⟨hsz', hk'⟩ := hpres' j hj
                          rw [hsz', arenaWatchLargePairs_congr hk']
                          exact hnilL j (by omega))
                        (fun F_cur alen ar hm0' =>
                          modeWatchesInv_of_defrag (hmodeL F_cur alen ar hm0') hlay' hpres') hm')
                  · ftactic =>
                      have hhdr_eq : (h.set_wlen h.wlen).set_wusable wuL = h.set_wusable wuL := by
                        cases h; rfl
                      exact hQ h.wlen wuL wvecL wstkL wsort0 mL (by rwa [hhdr_eq]) hlayL
                        (fun j hj => hnilL j (by omega)) hmodeL (by rwa [hhdr_eq])

/-- Canonical FrameCalc WP soundness proof for `kissat_forward_flush_large`. -/
public theorem kissat_forward_flush_large_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ a m Q X, forwardFlushLargeSpec a m Q X →
      Func.wp Γ kissat_forward_flush_large_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  exact kissat_forward_flush_large_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok hDefrag (hp, ()) m Q X
    ⟨h, wvec, wstk, wsort, R, hok, hlay, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun wlen' wu' wvec' wstk' wsort' m' hok' hlay' hnil' hmode hm' =>
        hQ wlen' wu' wvec' wstk' wsort' m' hok' hlay' hnil' hmode
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
