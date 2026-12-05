/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_connected
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_flush_large_connected`
(`Proofs.Collect.kissat_flush_large_connected`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

private abbrev FLC_Mem (hp : BitVec 64) (h : FullHdr) (wu : BitVec 64)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((h.set_wusable wu).At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
  array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R

fc_unfold FLC_Mem

private theorem flc_hdr_self (h : FullHdr) : h.set_wusable h.wusable = h := by
  cases h; rfl

private theorem flc_bv32_sub_toNat {q off : Nat} {x : BitVec 32}
    (hx : x.toNat = off) (hq : q < 2 ^ 64) (hoq : off ≤ q) (_hs : q - off < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 q - BitVec.setWidth 64 x) = BitVec.ofNat 32 (q - off) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

public theorem kissat_flush_large_connected_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ xs m Q X, flushLargeConnectedSpec xs m Q X →
      Func.wp Γ kissat_flush_large_connected_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hwat, hm0, hQ⟩
  change BitVec 64 at hp
  dsimp only [Func.wp, kissat_flush_large_connected_body]
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hwv0 := hlen .watch_vec (by decide)
  have hws0 := hlen .watch_stk (by decide)
  have hwsrt0 := hlen .wsort (by decide)
  have hm0_flc : FLC_Mem hp h h.wusable vs.watch_vec vs.watch_stk vs.wsort R m0 := by
    unfold FLC_Mem
    rw [flc_hdr_self h]
    simp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get] at hm0
    framecalc using hm0
  clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64)
        (α := Nat × List (BitVec 32) × List (BitVec 32) × BitVec 64)
        (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
        (fun (l, wvec, wstk, wu) mL =>
          l ≤ 2 * h.cur_vars.toNat ∧
          wvec.length = 4 * h.max_vars.toNat ∧
          wstk.length = h.wcap.toNat ∧
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
          (∀ j < l,
            BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j (watchOff wvec j)
              (watchSize wvec j)) ∧
          FLC_Mem hp h wu wvec wstk vs.wsort R mL) ?_ ?_
      · intro J0 hJ0
        sym =>
          fsteps
          ftactic =>
            exact hJ0 (0, vs.watch_vec, vs.watch_stk, h.wusable) m0
              ⟨Nat.zero_le _, hwv0, hws0, hwat, fun _ hj => by omega, hm0_flc⟩
      · intro J0 ⟨l, wvec, wstk, wu⟩ mL ⟨hl_le, hwv_l, hws_l, hwat_l, hbin_l, hmL⟩ ihL
        dsimp only; rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hl_lt : l < 2 * h.cur_vars.toNat := by bv_omega
              have h2l_lt : 2 * l < wvec.length := by omega
              have h2l1_lt : 2 * l + 1 < wvec.length := by omega
              have h2l_idx : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := by bv_omega
              have h2l1_idx : (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 := by bv_omega
              have hsz0 : watchSize wvec l = 0 := by
                have h1 : wvec[2 * l + 1]?.getD 0#32 = wvec[2 * l + 1]'h2l1_lt := by
                  rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                unfold watchSize; rw [h1]; bv_omega
              obtain ⟨hwat', hbin'⟩ := fb_impl_zero_off_post hwat_l hbin_l hl_lt h2l_lt hsz0
              sym =>
                fsteps
                ftactic =>
                  rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                    (BitVec.ofNat_add _ _).symm]
                  refine ihL (l + 1, wvec.set (2 * l) 0#32, wstk, wu) _ (by omega)
                    ⟨by omega, by simp [hwv_l], hws_l, ?_, ?_, ?_⟩
                  · simpa [h2l_idx] using hwat'
                  · simpa [h2l_idx] using hbin'
                  · framecalc
          · ftactic =>
              have hl_lt : l < 2 * h.cur_vars.toNat := by bv_omega
              have h2l_lt : 2 * l < wvec.length := by omega
              have h2l1_lt : 2 * l + 1 < wvec.length := by omega
              have h2l_idx : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := by bv_omega
              have h2l1_idx : (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 := by bv_omega
              let off := watchOff wvec l
              let sz := watchSize wvec l
              have hsz_pos : 0 < sz := by
                dsimp only [sz]; unfold watchSize
                rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]; bv_omega
              have hbd_le : off + sz ≤ h.wlen.toNat :=
                (fb_modeWatchesInv_layout hwat_l).bounds l hl_lt
              have hoff_w : off = watchOff wvec l := rfl
              have hsz_w : sz = watchSize wvec l := rfl
              have hoff_eq : (wvec[2 * l]'h2l_lt).toNat = off := by
                dsimp only [off]; unfold watchOff
                rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
              have hsz_eq : (wvec[2 * l + 1]'h2l1_lt).toNat = sz := by
                dsimp only [sz]; unfold watchSize
                rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
              have hslice0 := fb_modeWatchesInv_slice hwat_l hl_lt
              refine wp_while_state (ts := [i64, i64])
                (α := Nat × Nat × List (BitVec 32))
                (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
                (fun st => off + sz - st.1)
                (fun (p, q, wstk1) m1 =>
                  off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧
                  wstk1.length = h.wcap.toNat ∧
                  (∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?) ∧
                  ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat
                    alen ar wstk1 l p (off + sz - p) ∧
                  BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off) ∧
                  FLC_Mem hp h wu wvec wstk1 vs.wsort R m1) ?_ ?_
              · intro Jp0 hJp0
                sym =>
                  fsteps
                  ftactic =>
                    have hwv_off : BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) =
                        BitVec.ofNat 64 off := by
                      apply BitVec.eq_of_toNat_eq; bv_omega
                    rw [hwv_off]
                    refine hJp0 (off, off, wstk) mL
                      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _, hws_l,
                        fun _ _ => rfl, ?_, by rw [Nat.sub_self]; exact .empty, hmL⟩
                    simpa [hoff_w, hsz_w] using hslice0
              · intro Jp0 ⟨p, q, wstk1⟩ m1
                  ⟨hoq, hqp, hpe, hlen1, hout1, hrem1, hpre1, hm1⟩ ih1
                dsimp only; rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hp_lt : p < off + sz := by bv_omega
                      have hp_w : p < wstk1.length := by omega
                      have hq_w : q < wstk1.length := by omega
                      let w0 := wstk1[p]'hp_w
                      have hw0_at : wstk1[p]? = some w0 := List.getElem?_eq_getElem hp_w
                      have hstep := fb_modeWatchSliceOk_step hrem1 (by omega) hw0_at
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state (ts := [i64, i64])
                            (α := Nat × Nat × List (BitVec 32))
                            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
                            (fun (p', q', wstk') m' =>
                              off + sz - p' < off + sz - p ∧
                              off ≤ q' ∧ q' ≤ p' ∧ p' ≤ off + sz ∧
                              wstk'.length = h.wcap.toNat ∧
                              (∀ idx, idx < off ∨ p' ≤ idx → wstk'[idx]? = wstk[idx]?) ∧
                              ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur
                                h.cur_vars.toNat alen ar wstk' l p' (off + sz - p') ∧
                              BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk' l off
                                (q' - off) ∧
                              FLC_Mem hp h wu wvec wstk' vs.wsort R m') ?_ ?_
                          · intro _ ⟨p', q', wstk'⟩ m'
                              ⟨hdec', hoq', hqp', hpe', hlen', hout', hrem', hpre', hm'⟩
                            dsimp only; rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps
                              ftactic =>
                                exact ih1 (p', q', wstk') m' hdec'
                                  ⟨hoq', hqp', hpe', hlen', hout', hrem', hpre', hm'⟩
                          · intro Js hJs
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 := by bv_omega
                                  obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
                                  have hp1_eq : BitVec.ofNat 64 p + 1 =
                                      BitVec.ofNat 64 (p + 1) := (BitVec.ofNat_add _ _).symm
                                  have hq1_eq : BitVec.ofNat 64 q + 1 =
                                      BitVec.ofNat 64 (q + 1) := (BitVec.ofNat_add _ _).symm
                                  rw [hp1_eq, hq1_eq]
                                  refine hJs (p + 1, q + 1, wstk1.set q w0) _
                                    ⟨by omega, by omega, by omega, by omega, by simp [hlen1],
                                      fun idx hi => by
                                        rw [List.getElem?_set_ne (by omega)]
                                        exact hout1 idx (by omega),
                                      ?_, ?_, by framecalc⟩
                                  · rw [show off + sz - (p + 1) = off + sz - p - 1 by omega]
                                    exact modeWatchSliceOk_relocate_dummy hrem'
                                      (fun k hk => List.getElem?_set_ne (by omega))
                                  · rw [show q + 1 - off = (q - off) + 1 by omega]
                                    refine fb_binOnlyWatchSliceOk_append_bin
                                      (fb_binOnlyWatchSliceOk_relocate
                                        (fun k hk => List.getElem?_set_ne (by omega)) hpre1)
                                      ?_ hbin hne hlt_o hent_o
                                    rw [show off + (q - off) = q by omega]
                                    exact List.getElem?_set_self hq_w
                              · ftactic =>
                                  have hlg : (w0 &&& 0x80000000#32) = 0#32 := by bv_omega
                                  obtain ⟨h2rem, _, _, _, _, _, hrem'⟩ := hstep.2 hlg
                                  rw [show BitVec.ofNat 64 p + 2 =
                                      BitVec.ofNat 64 (p + 2) from
                                    (BitVec.ofNat_add _ _).symm]
                                  refine hJs (p + 2, q, wstk1) m1
                                    ⟨by omega, hoq, by omega, by omega, hlen1,
                                      fun idx hi => hout1 idx (by omega),
                                      ?_, hpre1, hm1⟩
                                  rw [show off + sz - (p + 2) = off + sz - p - 2 by omega]
                                  exact hrem'
                  · ftactic =>
                      have hp_ge : off + sz ≤ p := by bv_omega
                      have hp_eq : p = off + sz := by omega
                      subst hp_eq
                      refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
                        (fun st => BitVec.ofNat 64 st.1) (fun st => off + sz - st.1)
                        (fun (k, wstkK) mK =>
                          q ≤ k ∧ k ≤ off + sz ∧ wstkK.length = h.wcap.toNat ∧
                          (∀ idx, idx < q ∨ off + sz ≤ idx → wstkK[idx]? = wstk1[idx]?) ∧
                          FLC_Mem hp h wu wvec wstkK vs.wsort R mK) ?_ ?_
                      · intro Jk0 hJk0
                        sym =>
                          fsteps
                          ftactic =>
                            exact hJk0 (q, wstk1) m1
                              ⟨Nat.le_refl _, hqp, hlen1, fun _ _ => rfl, hm1⟩
                      · intro Jk0 ⟨k, wstkK⟩ mK ⟨hqk, hke, hlenK, houtK, hmK⟩ ihk
                        dsimp only; rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hk_lt : k < off + sz := by bv_omega
                              have hk_w : k < wstkK.length := by omega
                              sym =>
                                fsteps
                                ftactic =>
                                  rw [show BitVec.ofNat 64 k + 1 =
                                      BitVec.ofNat 64 (k + 1) from
                                    (BitVec.ofNat_add _ _).symm]
                                  refine ihk (k + 1, wstkK.set k 0xFFFFFFFF#32) _ (by omega)
                                    ⟨by omega, by omega, by simp [hlenK], fun idx hi => ?_,
                                      by framecalc⟩
                                  rw [List.getElem?_set_ne (by omega)]; exact houtK idx hi
                          · ftactic =>
                              have hk_ge : off + sz ≤ k := by bv_omega
                              have hk_eq : k = off + sz := by omega
                              subst hk_eq
                              have hsz32 : q - off < 2 ^ 32 := by
                                have := (wvec[2 * l + 1]'h2l1_lt).isLt; omega
                              have hwu_bv : wu + (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
                                  BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt) -
                                  BitVec.ofNat 64 q) = wu + BitVec.ofNat 64 (off + sz - q) := by
                                rw [show BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
                                    BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt) -
                                    BitVec.ofNat 64 q = BitVec.ofNat 64 (off + sz - q) from by
                                  apply BitVec.eq_of_toNat_eq; bv_omega]
                              refine wp_join_state (ts := []) (α := List (BitVec 32))
                                (fun _ => ())
                                (fun wvec' mW =>
                                  wvec'.length = 4 * h.max_vars.toNat ∧
                                  ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat
                                    h.dense_mode ar wvec' wstkK ∧
                                  (∀ j < l + 1,
                                    BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstkK j
                                      (watchOff wvec' j) (watchSize wvec' j)) ∧
                                  FLC_Mem hp h wu wvec' wstkK vs.wsort R mW) ?_ ?_
                              · intro _ wvec' mW ⟨hwv', hwat', hbin', hmW⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps
                                  ftactic =>
                                    rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                                      (BitVec.ofNat_add _ _).symm]
                                    refine ihL (l + 1, wvec', wstkK,
                                        wu + BitVec.ofNat 64 (off + sz - q)) _ (by omega)
                                      ⟨by omega, hwv', hlenK, hwat', hbin', ?_⟩
                                    rw [← hwu_bv]; framecalc
                              · intro Jw hJw
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hq_eq : q = off := by bv_omega
                                      obtain ⟨hm1', hbin1⟩ := fb_impl_step_keep_post hwat_l hbin_l
                                        hl_lt h2l1_lt hoff_w hsz_w hoq hqp hsz32 hout1 houtK hpre1
                                      have hsz0 : watchSize (wvec.set (2 * l + 1)
                                          (BitVec.ofNat 32 (q - off))) l = 0 := by
                                        rw [fb_watchSize_set_size_self h2l1_lt, hq_eq, Nat.sub_self]
                                        decide
                                      obtain ⟨hm2', hbin2⟩ := fb_impl_zero_off_post hm1'
                                        (fun j hj => hbin1 j (by omega)) hl_lt
                                        (by simp [hwv_l]; omega) hsz0
                                      have hcomm : (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 =
                                          (wvec.set (2 * l + 1)
                                            (BitVec.ofNat 32 (q - off))).set (2 * l) 0#32 := by
                                        rw [hq_eq, Nat.sub_self,
                                          show BitVec.ofNat 32 0 = 0#32 from rfl]
                                        exact List.set_comm 0#32 0#32 (by omega)
                                      have hwv_eq : (wvec.set (BitVec.ofNat 64 l <<< 1).toNat
                                          0#32).set (BitVec.ofNat 64 l <<< 1 + 1).toNat 0#32 =
                                          (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 := by
                                        rw [h2l_idx, h2l1_idx]
                                      refine hJw _ _
                                        ⟨by simp [hwv_l], hcomm ▸ hm2', hcomm ▸ hbin2, ?_⟩
                                      rw [← hwv_eq]; framecalc
                                  · ftactic =>
                                      have hqbv : BitVec.setWidth 32 (BitVec.ofNat 64 q -
                                          BitVec.setWidth 64 (wvec[2 * l]'h2l_lt)) =
                                          BitVec.ofNat 32 (q - off) :=
                                        flc_bv32_sub_toNat hoff_eq (by omega) hoq hsz32
                                      obtain ⟨hwat', hbin'⟩ := fb_impl_step_keep_post hwat_l hbin_l
                                        hl_lt h2l1_lt hoff_w hsz_w hoq hqp hsz32 hout1 houtK hpre1
                                      refine hJw _ _ ⟨by simp [hwv_l], hwat', hbin', ?_⟩
                                      have hwv_eq : wvec.set (BitVec.ofNat 64 l <<< 1 + 1).toNat
                                          (BitVec.setWidth 32 (BitVec.ofNat 64 q -
                                            BitVec.setWidth 64 (wvec[2 * l]'h2l_lt))) =
                                          wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)) := by
                                        rw [hqbv, h2l1_idx]
                                      rw [← hwv_eq]; framecalc
          · ftactic =>
              have hl_ge : 2 * h.cur_vars.toNat ≤ l := by bv_omega
              have hl_eq : l = 2 * h.cur_vars.toNat := by omega
              subst hl_eq
              have hpost_nd : Q () mL := by
                have hb' : WatchHdrBounds ((h.set_wlen h.wlen).set_wusable wu) :=
                  { hb with wlen_le := hwle }
                have hc : h.CfgEq ((h.set_wlen h.wlen).set_wusable wu) := rfl
                have hlen' : ArrLensOk ((h.set_wlen h.wlen).set_wusable wu) watchPushArrs
                    (((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort vs.wsort) := by
                  intro a ha
                  rw [expectedArrLen_congr_hdr hc]
                  simp only [watchPushArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl | rfl
                  · exact hwv_l
                  · exact hws_l
                  · exact hwsrt0
                have hm' : (Eq (((h.set_wlen h.wlen).set_wusable wu).At hp) ⋆
                    ArrSet ((h.set_wlen h.wlen).set_wusable wu) watchPushArrs
                      (((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort vs.wsort) ⋆
                    R) mL := by
                  have heq : (h.set_wlen h.wlen).set_wusable wu = h.set_wusable wu := by
                    cases h; rfl
                  rw [heq]
                  simp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array,
                    ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
                  framecalc using hmL
                exact hQ wvec wstk vs.wsort h.wlen wu mL hb' hlen'
                  ⟨fb_modeWatchesInv_layout hwat_l, hbin_l⟩ hm'
              refine wp_join0 (fun m' => Q () m')
                (fun _ m' hm' => by
                  rw [Blocks.get_here]; sym => fsteps; exact hm') ?_
              intro Jif hJif
              refine wp_join0 (fun m' => m' = mL) (fun _ m' hm' => by
                have hml' : FLC_Mem hp h wu wvec wstk vs.wsort R m' := hm' ▸ hmL
                dsimp only; rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let hCur := h.set_wusable wu
                      let vsCur := ((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort
                        vs.wsort
                      have hlay_l := fb_modeWatchesInv_layout hwat_l
                      have hcCur : h.CfgEq hCur := rfl
                      have hbCur : WatchHdrBounds hCur :=
                        { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
                          cur_vars_le := hb.cur_vars_le, wlen_le := hwle }
                      have hlenCur : ArrLensOk hCur watchPushArrs vsCur := by
                        intro a ha; rw [expectedArrLen_congr_hdr hcCur]
                        simp only [watchPushArrs, List.mem_cons, List.not_mem_nil,
                          or_false] at ha
                        rcases ha with rfl | rfl | rfl
                        · exact hwv_l
                        · exact hws_l
                        · exact hwsrt0
                      have hmCur : (Eq (hCur.At hp) ⋆ ArrSet hCur watchPushArrs vsCur ⋆ R) m' := by
                        dsimp only [hCur, vsCur]
                        simp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array,
                          ArrayFieldTag.elemTy, ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
                        framecalc using hml'
                      refine LeanQbe.T.wp_call_of_spec _ _
                        (hDefrag (hp, ()) m' _ X
                          ⟨hCur, vsCur, R, hbCur, hlenCur, hlay_l, hmCur,
                            fun wvec' wstk' wsort' wlen' m'' hb' hlen' hlay' _ hpres hm'' => ?_⟩)
                      · dsimp only
                        have hbin' := fb_impl_defrag_post hlay' hpres hbin_l
                        have hcfg_eq : defragHdr hCur wlen' =
                            (h.set_wlen wlen').set_wusable 0#64 := by cases h; rfl
                        have hvs_eq :
                            ((vsCur.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                              wsort' =
                            ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                              wsort' := by
                          dsimp only [vsCur]; cases vs; rfl
                        rw [hcfg_eq, hvs_eq] at hlen' hm''
                        rw [hcfg_eq] at hb'
                        sym =>
                          fsteps
                          ftactic =>
                            exact hQ wvec' wstk' wsort' wlen' 0#64 m'' hb' hlen' hbin' hm''
                  · ftactic => sym => fsteps; exact hm' ▸ hpost_nd) ?_
              intro Jd hJd
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
                · ftactic => exact hpost_nd
where
  modeWatchSliceOk_relocate_dummy {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
      {ar wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
      (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
      (hw : ∀ k < rem, wstk'[p + k]? = wstk[p + k]?) :
      ModeWatchSliceOk dense F_cur cv al ar wstk' lit p rem := by
    cases dense <;> simp only [ModeWatchSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact fb_watchSliceOk_relocate hw h
    · exact fb_denseWatchSliceOk_relocate hw h

end LeanQbe.T.Examples.Kissat.Proofs.Collect