/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_collect_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_candidate_sift
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sweep_collect_candidates`
(`Proofs.Sweep.kissat_sweep_collect_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private abbrev ccHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (trc ws2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i8) h.values vs.values ⋆
  array (t := i32) h.flags vs.flags ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆
  array (t := i32) h.watch_stk vs.watch_stk ⋆
  array (t := i32) h.work_stk2 ws2 ⋆
  array (t := i32) h.tarjan_reach trc ⋆
  array (t := i32) h.glue_used vs.glue_used ⋆
  R

private theorem ccHeap_eq_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc ws2 : List (BitVec 32)} {R : Mem 64 → Prop} :
    ccHeap hp h vs trc ws2 R =
      (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs
        { vs with tarjan_reach := trc, work_stk2 := ws2 } ⋆ R) := by
  dsimp only [ccHeap]
  unfold sweepCollectCandsArrs ArrSet
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]

private theorem ccHeap_to_occ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs trc ws2 R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.tarjan_reach trc ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by
  dsimp only [ccHeap] at hm
  exact sep_cast hm (by ac_rfl)

private theorem ccHeap_to_sift {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs trc ws2 R m) :
    (array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
       R)) m := by
  dsimp only [ccHeap] at hm
  exact sep_cast hm (by ac_rfl)

private theorem ccHeap_of_sift {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {trc ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
       R)) m) :
    ccHeap hp h vs trc ws2 R m := by
  dsimp only [ccHeap]
  exact sep_cast hm (by ac_rfl)

private theorem cc_split_array {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hn : n ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take n) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * n)) (xs.drop n)) := by
  have htake : (xs.take n).length = n := List.length_take_of_le hn
  conv => lhs; rw [← List.take_append_drop n xs]
  rw [array_append, htake]
  rfl

private theorem cc_join_array {a : BitVec 64} {pref suff : List (BitVec 32)}
    {n : Nat} (hp : pref.length = n) :
    (array (t := i32) a pref ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * n)) suff) =
      array (t := i32) a (pref ++ suff) := by
  rw [array_append, hp]; rfl

private theorem cc_swap_bound {xs : List (BitVec 32)} {r c n bound : Nat}
    (hr : r < n) (hc : c < n) (hn : n ≤ xs.length)
    (hbd : ∀ i < n, (xs[i]?.getD 0#32).toNat < bound) :
    ∀ i < n, (((xs.set r (xs[c]'(by omega))).set c
      (xs[r]'(by omega)))[i]?.getD 0#32).toNat < bound := by
  intro i hi
  by_cases hic : i = c
  · subst hic
    rw [List.getElem?_set_self (by simp; omega), Option.getD_some]
    have h := hbd r hr
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · rw [List.getElem?_set_ne (Ne.symm hic)]
    by_cases hir : i = r
    · subst hir
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      have h := hbd c hc
      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
    · rw [List.getElem?_set_ne (Ne.symm hir)]
      exact hbd i hi

private theorem cc_occCountOk {h : FullHdr} {vs : ArrVals}
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepCollectCandsArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    OccCountOk vs.watch_vec vs.watch_stk lit := by
  have hmv := hb.dense.max_vars_lt
  have hwc := hb.dense.wcap_lt
  have hcv := hb.dense.cur_vars_le
  have hwl := hb.dense.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  unfold dimacsBound at hmv hwc
  exact
    { wvec_lt := by omega
      wstk_lt := by omega
      lit_in := by omega
      slice_le := by
        have := hlay.bounds lit.toNat hlit
        omega }

private theorem cc_call_occ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {trc ws2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {lit : BitVec 32} {cap : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepCollectCandsArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : ccHeap hp h vs trc ws2 R m)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
        (Arg.var hp, Arg.var lit, Arg.var cap, ()) k) m :=
  wp_call_of_spec _ k
    (hOcc (hp, lit, cap, ()) m (fun r m' => wp Γ Q X (k r) m') X
      ⟨h, vs.watch_vec, vs.watch_stk, _,
       cc_occCountOk hb hlen hlay hlit, ccHeap_to_occ hm,
       fun r => hk r⟩)

private theorem cc_call_sift {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSift : Γ.Has "kissat_sweep_candidate_sift" sweepCandSiftSpec)
    {cands_ptr deg_ptr : BitVec 64} (start n : BitVec 32)
    {cands deg : List (BitVec 32)} {bound : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hsn : start.toNat < n.toNat) (hnc : n.toNat ≤ cands.length) (hn31 : n.toNat < 2 ^ 31)
    (hbd : bound ≤ deg.length) (hclt : ∀ i < n.toNat, (cands[i]?.getD 0#32).toNat < bound)
    (hm : (array (t := i32) cands_ptr cands ⋆ array (t := i32) deg_ptr deg ⋆ R) m)
    (hk : ∀ cands' m', cands'.length = cands.length →
      (∀ i < n.toNat, (cands'[i]?.getD 0#32).toNat < bound) →
      (array (t := i32) cands_ptr cands' ⋆ array (t := i32) deg_ptr deg ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32, i32]) (bs := []) "kissat_sweep_candidate_sift"
        (Arg.var cands_ptr, Arg.var deg_ptr, Arg.var start, Arg.var n, ()) k) m :=
  wp_call_of_spec _ k
    (hSift (cands_ptr, deg_ptr, start, n, ()) m (fun r m' => wp Γ Q X (k r) m') X
      ⟨cands, deg, bound, R, hsn, hnc, hn31, hbd, hclt, hm, hk⟩)

private theorem cc_split_for_sift {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {pk2 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hn : n ≤ pk2.length) (hm : ccHeap hp h vs pk2 ws2 R m) :
    (array (t := i32) h.tarjan_reach (pk2.take n) ⋆
      array (t := i32) h.work_stk2 ws2 ⋆
      (array (t := i32) (h.tarjan_reach + BitVec.ofNat 64 (4 * n)) (pk2.drop n) ⋆
        (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
          R))) m := by
  have hm'' := ccHeap_to_sift hm
  rw [cc_split_array (n := n) hn] at hm''
  exact sep_cast hm'' (by ac_rfl)

private theorem cc_rejoin_sift {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {pk2 pref' ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {n nc bound maxv2 : Nat}
    (hn : n ≤ nc) (hnc_pk : nc ≤ pk2.length) (hpk2L : pk2.length = maxv2)
    (hprefL : pref'.length = (pk2.take n).length)
    (hbdP : ∀ i < n, (pref'[i]?.getD 0#32).toNat < bound)
    (hbd3L : ∀ i < nc, (pk2[i]?.getD 0#32).toNat < bound)
    (hm3 : (array (t := i32) h.tarjan_reach pref' ⋆
      array (t := i32) h.work_stk2 ws2 ⋆
      (array (t := i32) (h.tarjan_reach + BitVec.ofNat 64 (4 * n)) (pk2.drop n) ⋆
        (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
          R))) m) :
    (pref' ++ pk2.drop n).length = maxv2 ∧
      (∀ i < nc, ((pref' ++ pk2.drop n)[i]?.getD 0#32).toNat < bound) ∧
      ccHeap hp h vs (pref' ++ pk2.drop n) ws2 R m := by
  have hprefL' : pref'.length = n := by rw [hprefL, List.length_take_of_le (by omega)]
  refine ⟨by rw [List.length_append, hprefL', List.length_drop, hpk2L]; omega, ?_, ?_⟩
  · intro i hi
    by_cases hie : i < n
    · rw [List.getElem?_append_left (by rw [hprefL']; exact hie)]
      exact hbdP i hie
    · rw [List.getElem?_append_right (by rw [hprefL']; omega), hprefL', List.getElem?_drop]
      have heq : n + (i - n) = i := by omega
      rw [heq]; exact hbd3L i hi
  · have hm3a :
        ((array (t := i32) h.tarjan_reach pref' ⋆
          array (t := i32) (h.tarjan_reach + BitVec.ofNat 64 (4 * n)) (pk2.drop n)) ⋆
         array (t := i32) h.work_stk2 ws2 ⋆
         (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
          R)) m := sep_cast hm3 (by ac_rfl)
    rw [cc_join_array hprefL'] at hm3a
    exact ccHeap_of_sift hm3a

/-- FrameCalc WP soundness proof for `kissat_sweep_collect_candidates`. -/
public theorem kissat_sweep_collect_candidates_wp (Γ : Env)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    (hSift : Γ.Has "kissat_sweep_candidate_sift" sweepCandSiftSpec) :
    ∀ args m Q X, sweepCollectCandsSpec args m Q X →
      Func.wp Γ kissat_sweep_collect_candidates_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm0, hQ⟩
  have hmv := hb.dense.max_vars_lt
  have hcv_le := hb.dense.cur_vars_le
  unfold dimacsBound at hmv
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hva_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hm : ccHeap hp h vs vs.tarjan_reach vs.work_stk2 R m := by
    rw [ccHeap_eq_arrSet]; exact hm0
  clear hm0
  unfold Func.wp kissat_sweep_collect_candidates_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 0#32 vs.tarjan_reach vs.work_stk2 m htrc_len hws2_len (Nat.zero_le _)
          (fun _ hi => by simp at hi) (by rw [← ccHeap_eq_arrSet]; exact hm)
    · ftactic =>
        have hcv_pos : 0 < h.cur_vars.toNat := by grind
        refine wp_join_state1 (fun comp : BitVec 32 => comp) (fun _ mj => mj = m) ?_ ?_
        · rintro _ comp mj rfl
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (fun cur : BitVec 64 => cur)
                (fun cur mj' => mj' = mj ∧ cur.toNat < h.cur_vars.toNat) ?_ ?_
              · rintro _ cur mj ⟨rfl, hcur_lt⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let Inv1 := fun (st : BitVec 32 × BitVec 64 ×
                        List (BitVec 32) × List (BitVec 32)) (ml : Mem 64) =>
                      st.1.toNat ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ h.cur_vars.toNat ∧
                      st.2.2.1.length = 2 * h.max_vars.toNat ∧
                      st.2.2.2.length = 2 * h.max_vars.toNat ∧
                      (∀ i < st.1.toNat, (st.2.2.1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
                      ccHeap hp h vs st.2.2.1 st.2.2.2 R ml
                    refine wp_while_state (ts := [i32, i64])
                      (fun st => (st.1, st.2.1, ()))
                      (fun st => h.cur_vars.toNat - st.2.1.toNat) Inv1 ?_ ?_
                    · intro _ hJ
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hJ (0#32, 0#64, vs.tarjan_reach, vs.work_stk2) mj
                            ⟨Nat.zero_le _, Nat.zero_le _, htrc_len, hws2_len,
                             fun _ hi => by simp at hi, hm⟩
                    · rintro _ ⟨nc, step, trc, ws2⟩ ml
                        ⟨hnc_le, hst_le, htrcL, hws2L, hbdL, hmL⟩ hJ
                      rw [Blocks.get_here]; dsimp only
                      dsimp only [Inv1] at hnc_le hst_le htrcL hws2L hbdL hmL hJ
                      sym +verbose =>
                        fsteps_nogrp
                        · ftactic =>
                            have hst_lt : step.toNat < h.cur_vars.toNat := by assumption
                            refine wp_join_state1 (fun v : BitVec 64 => v)
                              (fun v mj' => mj' = ml ∧ v.toNat < h.cur_vars.toNat) ?_ ?_
                            · rintro _ v mj' ⟨rfl, hv_lt⟩
                              rw [Blocks.get_here]; dsimp only
                              refine wp_join_state1 (fun nc' : BitVec 32 => nc')
                                (fun nc' mj' => nc'.toNat ≤ step.toNat + 1 ∧
                                  ∃ trc' ws2',
                                    trc'.length = 2 * h.max_vars.toNat ∧
                                    ws2'.length = 2 * h.max_vars.toNat ∧
                                    (∀ i < nc'.toNat,
                                      (trc'[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
                                    ccHeap hp h vs trc' ws2' R mj') ?_ ?_
                              · rintro _ nc' mj' ⟨h1, trc', ws2', htrc', hws2', hbd', hm'⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hJ (nc', step + 1#64, trc', ws2') mj'
                                      (by dsimp only; grind)
                                      ⟨by grind, by grind, htrc', hws2', hbd', hm'⟩
                              · intro _ hJin
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlit0 : ((v <<< (1 : Nat)).setWidth 32).toNat <
                                          2 * h.cur_vars.toNat := by grind
                                      have hlit1 : (((v <<< (1 : Nat) ||| 1#64)).setWidth
                                          32).toNat < 2 * h.cur_vars.toNat := by
                                        have : (v <<< (1 : Nat) ||| 1#64).toNat =
                                            2 * v.toNat + 1 := by
                                          apply Nat.eq_of_testBit_eq; intro k
                                          cases k <;> grind
                                        grind
                                      refine cc_call_occ hOcc hb hlen hlay hlit0 hmL fun dp => ?_
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine cc_call_occ hOcc hb hlen hlay hlit1 hmL
                                            fun dn => ?_
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_state1
                                                (fun nc' : BitVec 32 => nc')
                                                (fun nc' mj'' =>
                                                  nc'.toNat ≤ step.toNat + 1 ∧
                                                  ∃ trc' ws2',
                                                    trc'.length = 2 * h.max_vars.toNat ∧
                                                    ws2'.length = 2 * h.max_vars.toNat ∧
                                                    (∀ i < nc'.toNat,
                                                      (trc'[i]?.getD 0#32).toNat <
                                                        h.cur_vars.toNat) ∧
                                                    ccHeap hp h vs trc' ws2' R mj'') ?_ ?_
                                              · rintro _ nc' mj'' hnc_ok
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => exact hnc_ok
                                              · intro _ hJgrp1
                                                dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      refine wp_join_state1
                                                        (fun d32 : BitVec 32 => d32)
                                                        (fun _ mj3 => mj3 = mj') ?_ ?_
                                                      · rintro _ d32 mj3 rfl
                                                        rw [Blocks.get_here]; dsimp only
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            refine wp_join_state1
                                                              (fun d32' : BitVec 32 => d32')
                                                              (fun _ mj4 => mj4 = mj3) ?_ ?_
                                                            · rintro _ d32' mj4 rfl
                                                              rw [Blocks.get_here]; dsimp only
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  rename_i ws2' ws2'_eq ws2'_h _
                                                                    m_up trc' trc'_h htrc'_len hm_up
                                                                  have hbd_new :
                                                                      ∀ i < (nc + 1#32).toNat,
                                                                        (trc'[i]?.getD 0#32).toNat
                                                                          < h.cur_vars.toNat := by
                                                                    rw [trc'_h]; intro i hi
                                                                    by_cases hinc : i = nc.toNat
                                                                    · subst hinc
                                                                      rw [List.getElem?_set_self
                                                                        (by omega),
                                                                        Option.getD_some]
                                                                      grind
                                                                    · rw [List.getElem?_set_ne
                                                                        (Ne.symm hinc)]
                                                                      exact hbdL i (by grind)
                                                                  refine ⟨by grind, trc', ws2',
                                                                    by rw [htrc'_len]
                                                                       simp [htrcL],
                                                                    by rw [ws2'_h]; simp [hws2L],
                                                                    hbd_new, ?_⟩
                                                                  exact sep_cast hm_up (by ac_rfl)
                                                            · intro _ hJinr
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    refine wp_join_state1
                                                                      (fun fbit : BitVec 32 => fbit)
                                                                      (fun _ mj4 => mj4 = mj3)
                                                                      ?_ ?_
                                                                    · rintro _ fbit mj4 rfl
                                                                      rw [Blocks.get_here]
                                                                      dsimp only
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        ftactic => exact rfl
                                                                    · intro _ hJinc
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · ftactic => exact rfl
                                                                        · ftactic => exact rfl
                                                                · ftactic => exact rfl
                                                      · intro _ hJd2
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic => exact rfl
                                                          · ftactic => exact rfl
                                                  · ftactic =>
                                                      exact ⟨by grind, trc, ws2, htrcL, hws2L,
                                                        hbdL, hmL⟩
                                                  · ftactic =>
                                                      exact ⟨by grind, trc, ws2, htrcL, hws2L,
                                                        hbdL, hmL⟩
                                                  · ftactic =>
                                                      exact ⟨by grind, trc, ws2, htrcL, hws2L,
                                                        hbdL, hmL⟩
                                                  · ftactic =>
                                                      exact ⟨by grind, trc, ws2, htrcL, hws2L,
                                                        hbdL, hmL⟩
                                  · ftactic =>
                                      exact ⟨by grind, trc, ws2, htrcL, hws2L, hbdL, hmL⟩
                                  · ftactic =>
                                      exact ⟨by grind, trc, ws2, htrcL, hws2L, hbdL, hmL⟩
                            · intro _ hJv
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, by grind⟩
                                · ftactic => exact ⟨rfl, by grind⟩
                        · ftactic =>
                            have hst_eq : step.toNat = h.cur_vars.toNat := by grind
                            have hnc_cur : nc.toNat ≤ h.cur_vars.toNat := by omega
                            exact hQ nc trc ws2 ml htrcL hws2L hnc_cur hbdL
                              (by rw [← ccHeap_eq_arrSet]; exact hmL)
                        · ftactic =>
                            have hnc_ge2 : 2 ≤ nc.toNat := by grind
                            have hnc_cur : nc.toNat ≤ h.cur_vars.toNat := by omega
                            let InvS := fun (st : BitVec 32 × List (BitVec 32)) (ml1 : Mem 64) =>
                              st.1.toNat ≤ nc.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
                              (∀ i < nc.toNat, (st.2[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
                              ccHeap hp h vs st.2 ws2 R ml1
                            refine wp_while_state1 (t := i32) (fun st => st.1)
                              (fun st => st.1.toNat) InvS ?_ ?_
                            · intro _ hJs
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hJs (nc >>> 1#32, trc) ml ⟨by grind, htrcL, hbdL, hmL⟩
                            · rintro _ ⟨s_i, trc1⟩ ml1 ⟨hsi_le, htrc1L, hbd1L, hm1⟩ hJs
                              rw [Blocks.get_here]; dsimp only
                              dsimp only [InvS] at hsi_le htrc1L hbd1L hm1 hJs
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hsi_pos : 0 < s_i.toNat := by grind
                                    refine cc_call_sift hSift (bound := h.cur_vars.toNat)
                                      (s_i - 1#32) nc (by grind) (by omega) (by omega) (by omega)
                                      hbd1L (ccHeap_to_sift hm1)
                                      fun trc2 m2 htrc2L hbd2L hm2 => ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hJs (s_i - 1#32, trc2) m2 (by dsimp only; grind)
                                          ⟨by dsimp only; grind,
                                            by dsimp only; exact htrc2L.trans htrc1L,
                                            hbd2L, ccHeap_of_sift hm2⟩
                                · ftactic =>
                                    let InvE := fun (st : BitVec 32 × List (BitVec 32))
                                        (ml2 : Mem 64) =>
                                      1 ≤ st.1.toNat ∧ st.1.toNat ≤ nc.toNat ∧
                                      st.2.length = 2 * h.max_vars.toNat ∧
                                      (∀ i < nc.toNat,
                                        (st.2[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
                                      ccHeap hp h vs st.2 ws2 R ml2
                                    refine wp_while_state1 (t := i32) (fun st => st.1)
                                      (fun st => st.1.toNat) InvE ?_ ?_
                                    · intro _ hJe
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact hJe (nc, trc1) ml1
                                            ⟨by dsimp only; omega, Nat.le_refl _, htrc1L, hbd1L,
                                              hm1⟩
                                    · rintro _ ⟨end_v, trc2⟩ ml2
                                        ⟨hend1, hend_le, htrc2L, hbd2L, hm2⟩ hJe
                                      rw [Blocks.get_here]; dsimp only
                                      dsimp only [InvE] at hend1 hend_le htrc2L hbd2L hm2 hJe
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hend_gt1 : 1 < end_v.toNat := by assumption
                                            dsimp only
                                            let end' := end_v - 1#32
                                            have hend'_eq : end'.toNat = end_v.toNat - 1 := by grind
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                rename_i _ pk1 pk1_eq pk1_h _ m_sw pk2 pk2_eq
                                                  pk2_h hm_sw
                                                have hpk2L : pk2.length = 2 * h.max_vars.toNat := by
                                                  rw [pk2_h, pk1_h]; exact htrc2L
                                                have hbd3L : ∀ i < nc.toNat,
                                                    (pk2[i]?.getD 0#32).toNat <
                                                      h.cur_vars.toNat := by
                                                  rw [pk2_eq, pk1_eq]
                                                  simpa using cc_swap_bound (n := nc.toNat)
                                                    (by omega) (by omega) (by omega) hbd2L
                                                have hm_sw' : ccHeap hp h vs pk2 ws2 R m_sw := by
                                                  simpa [ccHeap, FullHdr.At, sep_assoc] using hm_sw
                                                refine cc_call_sift hSift
                                                  (cands := pk2.take end'.toNat)
                                                  (bound := h.cur_vars.toNat) 0#32 end'
                                                  (by grind)
                                                  (by
                                                    rw [List.length_take_of_le
                                                      (by rw [hpk2L]; omega)]
                                                    exact Nat.le_refl _)
                                                  (by omega) (by omega)
                                                  (fun i hi => by
                                                    rw [List.getElem?_take_of_lt hi]
                                                    exact hbd3L i (by omega))
                                                  (cc_split_for_sift (by rw [hpk2L]; omega) hm_sw')
                                                  fun pref' m3 hprefL hbdP hm3' => ?_
                                                let trc4 := pref' ++ pk2.drop end'.toNat
                                                rcases cc_rejoin_sift (n := end'.toNat)
                                                  (nc := nc.toNat) (bound := h.cur_vars.toNat)
                                                  (maxv2 := 2 * h.max_vars.toNat)
                                                  (by omega) (by rw [hpk2L]; omega)
                                                  hpk2L hprefL hbdP hbd3L hm3'
                                                  with ⟨htrc4L, hbd4L, hm4⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    exact hJe (end', trc4) m3
                                                      (by dsimp only; omega)
                                                      ⟨by dsimp only; omega, by dsimp only; omega,
                                                        htrc4L, hbd4L, hm4⟩
                                        · ftactic =>
                                            exact hQ nc trc2 ws2 ml2 htrc2L hws2L hnc_cur hbd2L
                                              (by rw [← ccHeap_eq_arrSet]; exact hm2)
              · intro _ hJcur
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, hcv_pos⟩
                  · ftactic => exact ⟨rfl, by grind⟩
        · intro _ hJcomp
          sym =>
            fsteps_nogrp
            · ftactic => exact rfl
            · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
