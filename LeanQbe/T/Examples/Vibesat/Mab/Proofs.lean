/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Mab.Ref
public import LeanQbe.T.Examples.Vibesat.Mab.Src
public import LeanQbe.T.Examples.Vibesat.Mab.Spec
public import LeanQbe.T.Examples.Vibesat.Mab.ProofsCore
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_switch_search_mode
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proofs for `Kissat-MAB` (`Vibesat.Mab.Proofs`)

Proves (`<= std3`, `0` sorry) all `6` pure-C0 UCB1 multi-armed bandit functions in
`Vibesat.Mab.Src`:
- `vibesat_mab_ilog2_wp`: exact floor `log2(x)` (`ilog2Ref`).
- `vibesat_mab_isqrt_wp`: exact floor `⌊√x⌋` (`isqrtRef`).
- `vibesat_mab_epoch_reward_wp`: exact Kissat-MAB epoch reward (`mabEpochRewardRef`).
- `vibesat_mab_ucb1_select_wp`: exact UCB1 arm selection (`ucb1SelectRef`).
- `vibesat_mab_apply_arm_wp`: `5`-array VSIDS/CHB/LRB score & heap rebuild.
- `vibesat_mab_switch_mode_wp`: full `SearchMem` mode switch + 3-arm UCB1 bandit preserving
  `SearchSparseInv` (and directly discharging `searchM6ScalarSpecWith [] empHdrFrame`).
- `cert : TableImpl` assembling all `6` MAB specifications.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.Vibesat.Mab.Proofs

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Restart
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Mab.Ref
open LeanQbe.T.Examples.Vibesat.Mab.Src
open LeanQbe.T.Examples.Vibesat.Mab.Spec

fc_unfold MabApplyMem

/-! ## 5. `vibesat_mab_apply_arm` & `vibesat_mab_switch_mode` WP Proofs -/

private theorem mabApplyMem_to_heapMem {hp : BitVec 64} {h : FullHdr}
    {fl hpa ps qs : List (BitVec 32)} {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MabApplyMem hp h fl hpa ps qs sc ⋆ R) m) :
    (HeapMem hp h hpa ps sc ⋆
      (array (t := i32) h.flags fl ⋆ array (t := i32) h.q_stamp qs ⋆ R)) m := by
  unfold MabApplyMem at hm
  unfold HeapMem
  framecalc using hm

private theorem heapMem_to_mabApplyMem {hp : BitVec 64} {h : FullHdr}
    {fl hpa ps qs : List (BitVec 32)} {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HeapMem hp h hpa ps sc ⋆
      (array (t := i32) h.flags fl ⋆ array (t := i32) h.q_stamp qs ⋆ R)) m) :
    (MabApplyMem hp h fl hpa ps qs sc ⋆ R) m := by
  unfold MabApplyMem
  unfold HeapMem at hm
  framecalc using hm

public theorem vibesat_mab_apply_arm_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, mabApplyArmSpec a m Q X →
      Func.wp Γ vibesat_mab_apply_arm_body a m Q X := by
  rintro ⟨hp, arm, ⟨⟩⟩ m Q X
    ⟨h, fl, hpa, ps, qs, sc, R, hcv32, hcv_mx, hfl, hhpa, hps, hsc, hqs, hm, hQ⟩
  have hret_noop : Q () m := by
    have hhl : h.set_heap_len h.heap_len = h := by cases h; rfl
    exact hQ h.heap_len hpa ps sc m rfl rfl rfl (by simpa [hhl] using hm)
  unfold Func.wp vibesat_mab_apply_arm_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        apply wp_join_state_pure (id : Tup Val [i64] → _) (fun _ => True)
        · intro J ⟨inc, ⟨⟩⟩ _
          dsimp only [id_eq, Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                apply wp_join0 (fun m1 => ∃ sc1 : List (BitVec 64),
                  sc1.length = sc.length ∧ (MabApplyMem hp h fl hpa ps qs sc1 ⋆ R) m1)
                · rintro _ m1 ⟨sc1, hsc1_len, hm1⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        apply wp_while_state (id : Tup Val [i64] → _)
                          (fun st => h.cur_vars.toNat - st.1.toNat)
                          (fun st m2 => st.1.toNat ≤ h.cur_vars.toNat ∧
                            ∃ ps2 : List (BitVec 32), ps2.length = ps.length ∧
                              (MabApplyMem hp h fl hpa ps2 qs sc1 ⋆ R) m2)
                        · intro J2 hJ2
                          exact hJ2 (0#64, ()) m1 ⟨Nat.zero_le _, ps, rfl, hm1⟩
                        · intro J2 ⟨v, ⟨⟩⟩ m2 ⟨hv_le, ps2, hps2_len, hm2⟩ hrec2
                          dsimp only [id_eq, Blocks.get]
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic =>
                                refine ⟨by bv_omega, _, ?_, by framecalc⟩
                                omega
                            · ftactic =>
                                apply wp_while_state (id : Tup Val [i64] → _)
                                  (fun st => h.cur_vars.toNat - st.1.toNat)
                                  (fun st m3 => st.1.toNat ≤ h.cur_vars.toNat ∧
                                    ∃ hl3 hpa3 ps3,
                                      hpa3.length = hpa.length ∧ ps3.length = ps.length ∧
                                      (MabApplyMem hp (h.set_heap_len hl3) fl hpa3 ps3 qs sc1 ⋆ R)
                                        m3)
                                · intro J3 hJ3
                                  exact hJ3 (0#64, ()) _
                                    ⟨Nat.zero_le _, 0#64, hpa, ps2, rfl, hps2_len, by framecalc⟩
                                · intro J3 ⟨v3, ⟨⟩⟩ m3 ⟨hv3_le, hl3, hpa3, ps3, hh3, hp3, hm3⟩ hrec3
                                  dsimp only [id_eq, Blocks.get]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        apply wp_join0 (fun m4 => ∃ hl4 hpa4 ps4,
                                          hpa4.length = hpa.length ∧ ps4.length = ps.length ∧
                                          (MabApplyMem hp (h.set_heap_len hl4) fl hpa4 ps4 qs sc1 ⋆
                                            R) m4)
                                        · rintro _ m4 ⟨hl4, hpa4, ps4, hh4, hp4, hm4⟩
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => bv_omega
                                            · ftactic =>
                                              exact ⟨by bv_omega, hl4, hpa4, ps4, hh4, hp4, hm4⟩
                                        · intro J4 hJ4
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                refine wp_call_of_spec _ _
                                                  (hPush (hp, BitVec.setWidth 32 v3, ()) m3 _ X ?_)
                                                refine ⟨h.set_heap_len hl3, hpa3, ps3, sc1,
                                                  array (t := i32) h.flags fl ⋆
                                                    array (t := i32) h.q_stamp qs ⋆ R,
                                                  ⟨by cases h; exact hcv32,
                                                   by cases h; exact hh3 ▸ hhpa,
                                                   by cases h; exact hp3 ▸ hps,
                                                   by cases h; exact hsc1_len ▸ hsc⟩,
                                                  mabApplyMem_to_heapMem hm3, ?_⟩
                                                intro hl4 hpa4 ps4 m4 hh4 hp4 hm4
                                                have hset : (h.set_heap_len hl3).set_heap_len hl4 =
                                                    h.set_heap_len hl4 := by cases h; rfl
                                                rw [hset] at hm4
                                                exact hJ4 m4 ⟨hl4, hpa4, ps4,
                                                  hh4.trans hh3, hp4.trans hp3,
                                                  heapMem_to_mabApplyMem hm4⟩
                                            · ftactic => exact ⟨hl3, hpa3, ps3, hh3, hp3, hm3⟩
                                    · ftactic => exact hQ hl3 hpa3 ps3 sc1 m3 hh3 hp3 hsc1_len hm3
                · intro J1 hJ1
                  apply wp_join0 (fun m0 => (MabApplyMem hp h fl hpa ps qs sc ⋆ R) m0)
                  · intro _ m0 hm0
                    apply wp_while_state (id : Tup Val [i64] → _)
                      (fun st => h.cur_vars.toNat - st.1.toNat)
                      (fun st m1 => st.1.toNat ≤ h.cur_vars.toNat ∧
                        ∃ sc1 : List (BitVec 64), sc1.length = sc.length ∧
                          (MabApplyMem hp h fl hpa ps qs sc1 ⋆ R) m1)
                    · intro J2 hJ2
                      exact hJ2 (0#64, ()) m0 ⟨Nat.zero_le _, sc, rfl, hm0⟩
                    · intro J2 ⟨v, ⟨⟩⟩ m1 ⟨hv_le, sc1, hsc1_len, hm1⟩ hrec2
                      dsimp only [id_eq, Blocks.get]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            apply wp_join0 (fun m2 => ∃ sc2 : List (BitVec 64),
                              sc2.length = sc.length ∧
                              (MabApplyMem hp h fl hpa ps qs sc2 ⋆ R) m2)
                            · rintro _ m2 ⟨sc2, hsc2_len, hm2⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic => bv_omega
                                · ftactic => exact ⟨by bv_omega, sc2, hsc2_len, hm2⟩
                            · intro J3 hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    apply wp_join_state_pure (id : Tup Val [i64] → _)
                                      (fun _ => True)
                                    · intro J4 ⟨age, ⟨⟩⟩ _
                                      dsimp only [id_eq, Blocks.get]
                                      apply wp_join0 (fun m2 => ∃ sc2 : List (BitVec 64),
                                        sc2.length = sc.length ∧
                                        (MabApplyMem hp h fl hpa ps qs sc2 ⋆ R) m2)
                                      · rintro _ m2 h2
                                        exact hJ3 m2 h2
                                      · intro J4' hJ4'
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              apply wp_join_state_pure (id : Tup Val [i64] → _)
                                                (fun _ => True)
                                              · intro J5 ⟨scale, ⟨⟩⟩ _
                                                dsimp only [id_eq, Blocks.get]
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    refine wp_call_of_spec _ _
                                                      (hFrom _ m1 _ X fun rf => ?_)
                                                    sym => fsteps_nogrp; ftactic =>
                                                    refine wp_call_of_spec _ _
                                                      (hMul _ m1 _ X fun rm1 => ?_)
                                                    sym => fsteps_nogrp; ftactic =>
                                                    refine wp_call_of_spec _ _
                                                      (hMul _ m1 _ X fun boost => ?_)
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_join_state_pure
                                                      (id : Tup Val [i64] → _) (fun _ => True)
                                                    · intro J6 ⟨bsc, ⟨⟩⟩ _
                                                      dsimp only [id_eq, Blocks.get]
                                                      sym => fsteps_nogrp; ftactic =>
                                                      refine wp_call_of_spec _ _
                                                        (hAdd _ m1 _ X fun nsc => ?_)
                                                      sym => fsteps_nogrp; ftactic =>
                                                      refine ⟨_, ?_, by framecalc⟩; omega
                                                    · intro J6 hJ6
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                          refine wp_call_of_spec _ _
                                                            (hMul _ m1 _ X fun rbs => ?_)
                                                          exact hJ6 (rbs, ()) trivial
                                                        · ftactic => trivial
                                              · intro J5 hJ5
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => trivial
                                                  · ftactic => trivial
                                          · ftactic => exact ⟨sc1, hsc1_len, hm1⟩
                                    · intro J4 hJ4
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => trivial
                                        · ftactic => trivial
                                · ftactic => exact ⟨sc1, hsc1_len, hm1⟩
                        · ftactic => exact ⟨sc1, hsc1_len, hm1⟩
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hm
                      · ftactic => exact hm
                      · ftactic => exact ⟨sc, rfl, hm⟩
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic => trivial
            · ftactic => trivial

/-! ## 6. `vibesat_mab_switch_mode` WP Proof & `searchM6ScalarSpecWith` Bridge -/

private theorem searchSparseInv_set_gu_lt23 {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {gu' : List (BitVec 32)}
    (hinv : SearchSparseInv F0 h vs)
    (h23 : gu'[23]? = vs.glue_used[23]?) :
    SearchSparseInv F0 h (vs.set .glue_used gu') := by
  rcases hinv with ⟨F_cur, hw⟩
  refine ⟨F_cur, ?_⟩
  exact
    { witness := { hw.witness with }
      watch_ok := hw.watch_ok
      frame_dec_ok := hw.frame_dec_ok
      marks_clear := hw.marks_clear
      arena_nodup := hw.arena_nodup
      last_learned := hw.last_learned
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := by simpa [ArrVals.set, h23] using hw.swp_sched_len_le }

private theorem searchSparseInv_mab_apply {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {hl' : BitVec 64} {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    (hinv : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 (h.set_heap_len hl')
      (((vs.set .heap hpa').set .pos ps').set .score sc') := by
  rcases hinv with ⟨F_cur, hw⟩
  refine ⟨F_cur, ?_⟩
  exact
    { witness := { hw.witness with }
      watch_ok := hw.watch_ok
      frame_dec_ok := hw.frame_dec_ok
      marks_clear := hw.marks_clear
      arena_nodup := hw.arena_nodup
      last_learned := hw.last_learned
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := hw.swp_sched_len_le }

private theorem arrLensOk_set_gu {h : FullHdr} {vs : ArrVals} {gu' : List (BitVec 32)}
    (hlen : ArrLensOk h searchArrs vs) (hgl : gu'.length = 64) :
    ArrLensOk h searchArrs (vs.set .glue_used gu') := by
  intro a ha
  by_cases hgu : a = .glue_used
  · subst hgu; exact hgl
  · rw [ArrVals.get_set_ne vs hgu gu']; exact hlen a ha

private theorem arrLensOk_mab_apply {h : FullHdr} {vs : ArrVals}
    {hl' : BitVec 64} {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    (hlen : ArrLensOk h searchArrs vs)
    (hh : hpa'.length = vs.heap.length) (hp : ps'.length = vs.pos.length)
    (hs : sc'.length = vs.score.length) :
    ArrLensOk (h.set_heap_len hl') searchArrs
      (((vs.set .heap hpa').set .pos ps').set .score sc') := by
  intro a ha
  have hcfg : h.CfgEq (h.set_heap_len hl') := by cases h; rfl
  rw [expectedArrLen_congr_hdr hcfg a]
  by_cases hs' : a = .score
  · subst hs'; exact hs.trans (hlen .score ha)
  · rw [ArrVals.get_set_ne _ hs' sc']
    by_cases hp' : a = .pos
    · subst hp'; exact hp.trans (hlen .pos ha)
    · rw [ArrVals.get_set_ne _ hp' ps']
      by_cases hh' : a = .heap
      · subst hh'; exact hh.trans (hlen .heap ha)
      · rw [ArrVals.get_set_ne _ hh' hpa']; exact hlen a ha

private theorem searchMem_carve_gu {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
  have hsub : ([.glue_used] : List ArrayFieldTag) ⊆ searchArrs := by decide
  have hnd : ([.glue_used] : List ArrayFieldTag).Nodup := by decide
  unfold SearchMem at hm
  rw [ArrSet.carve [.glue_used] hsub searchArrs_nodup hnd] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

private theorem searchMem_merge_gu {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {gu' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs ⋆
        swpSchedRegion h ⋆ R)) m) :
    (SearchMem hp h ext (vs.set .glue_used gu') ⋆ R) m := by
  have hsub : ([.glue_used] : List ArrayFieldTag) ⊆ searchArrs := by decide
  have hnd : ([.glue_used] : List ArrayFieldTag).Nodup := by decide
  have hfilt : ArrSet h (searchArrs.filter (· ∉ [.glue_used])) (vs.set .glue_used gu') =
      ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs := by
    apply ArrSet.congr_vals
    intro a ha
    have hne : a ≠ .glue_used := by
      have := (List.mem_filter.mp ha).2
      simpa using this
    exact ArrVals.get_set_ne vs hne gu'
  unfold SearchMem
  rw [ArrSet.carve [.glue_used] hsub searchArrs_nodup hnd, hfilt]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
  framecalc using hm

private theorem searchMem_carve_mabApply {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchMem hp h ext vs ⋆ R) m) :
    (MabApplyMem hp h vs.flags vs.heap vs.pos vs.q_stamp vs.score ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
  have hsub : mabApplyArrs ⊆ searchArrs := by decide
  have hnd : mabApplyArrs.Nodup := by decide
  unfold SearchMem at hm
  rw [ArrSet.carve mabApplyArrs hsub searchArrs_nodup hnd] at hm
  unfold MabApplyMem
  simp only [mabApplyArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

private theorem searchMem_merge_mabApply {hp : BitVec 64} {h : FullHdr}
    {hl' : BitVec 64} {ext : List (BitVec 64)} {vs : ArrVals}
    {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MabApplyMem hp (h.set_heap_len hl') vs.flags hpa' ps' vs.q_stamp sc' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m) :
    (SearchMem hp (h.set_heap_len hl') ext
      (((vs.set .heap hpa').set .pos ps').set .score sc') ⋆ R) m := by
  let h' := h.set_heap_len hl'
  let vs' := ((vs.set .heap hpa').set .pos ps').set .score sc'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hsub : mabApplyArrs ⊆ searchArrs := by decide
  have hnd : mabApplyArrs.Nodup := by decide
  have hfilt : ArrSet h' (searchArrs.filter (· ∉ mabApplyArrs)) vs' =
      ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs := by
    rw [ArrSet.congr_hdr hcfg.symm]
    apply ArrSet.congr_vals
    intro a ha
    have hnot : a ∉ mabApplyArrs := by simpa using (List.mem_filter.mp ha).2
    have hne_h : a ≠ .heap := fun h1 => hnot (h1 ▸ by decide)
    have hne_p : a ≠ .pos := fun h1 => hnot (h1 ▸ by decide)
    have hne_s : a ≠ .score := fun h1 => hnot (h1 ▸ by decide)
    dsimp only [vs']
    rw [ArrVals.get_set_ne _ hne_s sc', ArrVals.get_set_ne _ hne_p ps',
      ArrVals.get_set_ne _ hne_h hpa']
  have hswp : swpSchedRegion h' = swpSchedRegion h := swpSchedRegion_cfgEq hcfg.symm
  unfold SearchMem
  rw [ArrSet.carve mabApplyArrs hsub searchArrs_nodup hnd, hfilt, hswp]
  unfold MabApplyMem at hm
  simp only [mabApplyArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp,
    ArrVals.set, FullHdr.set_heap_len]
  framecalc using hm

private theorem mab_apply_tail {Γ : Env}
    (hApply : Γ.Has "vibesat_mab_apply_arm" mabApplyArmSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h h1 : FullHdr} {ext1 : List (BitVec 64)}
    {vs1 : ArrVals} {gu3 : List (BitVec 32)} {arm32 : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post []} {X : XPost}
    (hm6_1 : M6Geom hp ext1)
    (hview1 : searchView h1 = searchView h)
    (hfl1 : h1.fuel = h.fuel) (hoom1 : h1.oom = h.oom)
    (hb1 : SearchHdrBounds h1) (hlen1 : ArrLensOk h1 searchArrs vs1)
    (hinv1 : SearchSparseInv F0 h1 vs1)
    (hgu3_len : gu3.length = 64) (hgu3_23 : gu3[23]? = vs1.glue_used[23]?)
    (hm : (Eq (h1.At hp) ⋆ array (t := i32) h1.glue_used (gu3.set 9 arm32) ⋆
      (array64 (hp - 2304#64) ext1 ⋆
        ArrSet h1 (searchArrs.filter (· ∉ [.glue_used])) vs1 ⋆
        swpSchedRegion h1 ⋆ R)) m1)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.wlen = h.wlen → h'.trail_end = h.trail_end → h'.propagated = h.propagated →
      h'.cur_level = h.cur_level → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.inconsistent = h.inconsistent → h'.dense_mode = h.dense_mode →
      h'.extend_len = h.extend_len → h'.fuel = h.fuel → h'.oom = h.oom →
      ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
      (SearchMem hp h' ext' vs' ⋆ R) m' → Q () m') :
    Γ "vibesat_mab_apply_arm" [i64, i64] [] (hp, BitVec.setWidth 64 arm32, ()) m1 Q X := by
  let vs3 := vs1.set .glue_used (gu3.set 9 arm32)
  have hgu4_len : (gu3.set 9 arm32).length = 64 := by simp [hgu3_len]
  have hgu4_23 : (gu3.set 9 arm32)[23]? = vs1.glue_used[23]? := by
    simp [List.getElem?_set_ne, hgu3_23]
  have hsm3 := searchMem_merge_gu hm
  have hlen3 := arrLensOk_set_gu hlen1 hgu4_len
  have hinv3 := searchSparseInv_set_gu_lt23 hinv1 hgu4_23
  have hm3_ap := searchMem_carve_mabApply hsm3
  apply hApply
  have hcv_mx := hb1.dense.cur_vars_le
  have hmx_lt := hb1.dense.max_vars_lt
  unfold dimacsBound at hmx_lt
  refine ⟨h1, vs3.flags, vs3.heap, vs3.pos, vs3.q_stamp, vs3.score,
    array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 (searchArrs.filter (· ∉ mabApplyArrs)) vs3 ⋆ swpSchedRegion h1 ⋆ R,
    by omega, hcv_mx,
    by have h1l : vs3.flags.length = h1.max_vars.toNat := hlen3 .flags (by decide); omega,
    by have h1l : vs3.heap.length = h1.max_vars.toNat := hlen3 .heap (by decide); omega,
    by have h1l : vs3.pos.length = h1.max_vars.toNat := hlen3 .pos (by decide); omega,
    by have h1l : vs3.score.length = h1.max_vars.toNat := hlen3 .score (by decide); omega,
    by have h1l : vs3.q_stamp.length = h1.max_vars.toNat := hlen3 .q_stamp (by decide); omega,
    hm3_ap, ?_⟩
  intro hl4 hpa4 ps4 sc4 m4 hh4 hp4 hs4 hm4
  have hcfg1 : h.CfgEq h1 := congrArg SearchCoreView.cfg hview1
  have hcfg4 : h.CfgEq (h1.set_heap_len hl4) := hcfg1.trans (by cases h1; rfl)
  exact hQ (h1.set_heap_len hl4) ext1 _ m4 hm6_1 hcfg4
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.cur_vars hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.arena_len hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.wlen hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.trail_end hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.propagated hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.cur_level hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.tmp_len hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.min_clr_len hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.inconsistent hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.dense_mode hview1)
    (by simpa [FullHdr.set_heap_len] using congrArg SearchCoreView.extend_len hview1)
    (by simpa [FullHdr.set_heap_len] using hfl1)
    (by simpa [FullHdr.set_heap_len] using hoom1)
    (arrLensOk_mab_apply hlen3 hh4 hp4 hs4)
    (searchSparseInv_mab_apply hinv3)
    (searchMem_merge_mabApply hm4)

public theorem vibesat_mab_switch_mode_wp (Γ : Env)
    (hSw : Γ.Has "kissat_switch_search_mode" switchModeSpec)
    (hRew : Γ.Has "vibesat_mab_epoch_reward" mabEpochRewardSpec)
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec)
    (hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec)
    (hApply : Γ.Has "vibesat_mab_apply_arm" mabApplyArmSpec) :
    ∀ a m Q X, mabSwitchModeSpec a m Q X →
      Func.wp Γ vibesat_mab_switch_mode_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, hm, hQ⟩
  unfold Func.wp vibesat_mab_switch_mode_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _
          (hSw (hp, ()) m _ X (Kissat.Proofs.Full.search_switchMode_le (hp, ()) m _ X ?_))
        refine ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv,
          by simpa [empHdrFrame, sep_emp] using hm, ?_⟩
        intro h1 ext1 vs1 m1 hm6_1 hview1 hfl1 hoom1 hlen1 hinv1 hm1_raw
        have hsm1 : (SearchMem hp h1 ext1 vs1 ⋆ R) m1 := by
          simpa [empHdrFrame, sep_emp] using hm1_raw
        have hb1 : SearchHdrBounds h1 := searchHdrBounds_of_view hview1 hb
        have hcfg1 : h.CfgEq h1 := congrArg SearchCoreView.cfg hview1
        have hm1_gu := searchMem_carve_gu hsm1
        have hgu1_len : vs1.glue_used.length = 64 := hlen1 .glue_used (by decide)
        clear hm hm1_raw hsm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine hQ h1 ext1 _ _ hm6_1 hcfg1
                (congrArg SearchCoreView.cur_vars hview1)
                (congrArg SearchCoreView.arena_len hview1)
                (congrArg SearchCoreView.wlen hview1)
                (congrArg SearchCoreView.trail_end hview1)
                (congrArg SearchCoreView.propagated hview1)
                (congrArg SearchCoreView.cur_level hview1)
                (congrArg SearchCoreView.tmp_len hview1)
                (congrArg SearchCoreView.min_clr_len hview1)
                (congrArg SearchCoreView.inconsistent hview1)
                (congrArg SearchCoreView.dense_mode hview1)
                (congrArg SearchCoreView.extend_len hview1)
                hfl1 hoom1
                (arrLensOk_set_gu hlen1 ?_)
                (searchSparseInv_set_gu_lt23 hinv1 ?_)
                (searchMem_merge_gu (by framecalc))
              · omega
              · subst_vars; simp [List.getElem?_set_ne]
          · ftactic =>
              apply wp_join_state_pure (id : Tup Val [i32] → _) (fun st => st.1.toNat < 3)
              · intro J2 ⟨ca, ⟨⟩⟩ hca_lt
                dsimp only [id_eq, Blocks.get] at hca_lt ⊢
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      apply wp_join0 (fun m2 => ∃ gu2 : List (BitVec 32),
                        gu2.length = 64 ∧ gu2[23]? = vs1.glue_used[23]? ∧
                        (Eq (h1.At hp) ⋆ array (t := i32) h1.glue_used gu2 ⋆
                          (array64 (hp - 2304#64) ext1 ⋆
                            ArrSet h1 (searchArrs.filter (· ∉ [.glue_used])) vs1 ⋆
                            swpSchedRegion h1 ⋆ R)) m2)
                      · rintro _ m2 ⟨gu2, hgu2_len, hgu2_23, hm2⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine hQ h1 ext1 _ _ hm6_1 hcfg1
                                (congrArg SearchCoreView.cur_vars hview1)
                                (congrArg SearchCoreView.arena_len hview1)
                                (congrArg SearchCoreView.wlen hview1)
                                (congrArg SearchCoreView.trail_end hview1)
                                (congrArg SearchCoreView.propagated hview1)
                                (congrArg SearchCoreView.cur_level hview1)
                                (congrArg SearchCoreView.tmp_len hview1)
                                (congrArg SearchCoreView.min_clr_len hview1)
                                (congrArg SearchCoreView.inconsistent hview1)
                                (congrArg SearchCoreView.dense_mode hview1)
                                (congrArg SearchCoreView.extend_len hview1)
                                hfl1 hoom1
                                (arrLensOk_set_gu hlen1 ?_)
                                (searchSparseInv_set_gu_lt23 hinv1 ?_)
                                (searchMem_merge_gu (by framecalc))
                              · omega
                              · subst_vars; simp [List.getElem?_set_ne, hgu2_23]
                          · ftactic =>
                              let gu3 := (gu2.set 11 (BitVec.setWidth 32 h1.conflicts)).set
                                12 (BitVec.setWidth 32 h1.q_cur_stamp)
                              have hgu3_len : gu3.length = 64 := by simp [gu3, hgu2_len]
                              have hgu3_23 : gu3[23]? = vs1.glue_used[23]? := by
                                simp [gu3, List.getElem?_set_ne, hgu2_23]
                              apply wp_join_state_pure (id : Tup Val [i32, .bool, i32] → _)
                                (fun st => st.1.toNat < 3 ∧
                                  (st.2.1 = false → ∀ j < 3, gu3[13 + j]? ≠ some 0#32))
                              · intro J3 ⟨ba, fu, ai, ⟨⟩⟩ ⟨hba_lt, hnz_all⟩
                                dsimp only [id_eq] at hba_lt hnz_all ⊢
                                simp only [Blocks.get]
                                apply wp_join_state_pure (id : Tup Val [i32, i32] → _)
                                  (fun st => st.1.toNat < 3)
                                · intro J4 ⟨arm32, _ai4, ⟨⟩⟩ _
                                  dsimp only [id_eq]
                                  simp only [Blocks.get]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact wp_call_of_spec _ _
                                          (mab_apply_tail hApply hm6_1 hview1 hfl1 hoom1
                                            hb1 hlen1 hinv1 hgu3_len hgu3_23
                                            (by dsimp only [Arg.val, gu3]; subst_vars; framecalc)
                                            hQ)
                                · intro J4 hJ4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hba_lt
                                    · ftactic =>
                                      refine wp_call_of_spec _ _ (hLog _ _ _ X ?_)
                                      dsimp only [mabIlog2Spec]
                                      sym => fsteps_nogrp; ftactic =>
                                      apply wp_while_state_pure
                                        (id : Tup Val [i32, i32, i64] → _)
                                        (fun st => 3 - st.2.1.toNat)
                                        (fun st => st.2.1.toNat ≤ 3 ∧ st.1.toNat < 3)
                                      · intro J5 hJ5
                                        exact hJ5 (ba, 0#32, 0#64, ()) ⟨by simp, hba_lt⟩
                                      · intro J5 ⟨ba2, ai2, bv2, ⟨⟩⟩ ⟨hai2_le, hba2_lt⟩ hrec5
                                        dsimp only [id_eq] at hai2_le hba2_lt hrec5 ⊢
                                        simp only [Blocks.get]
                                        have h3 : (3 : BitVec 32).toNat = 3 := rfl
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hai2_lt : ai2.toNat < 3 := by
                                              rw [h3] at hc; omega
                                            have hfu_f : fu = false := by assumption
                                            have hp_nz := hnz_all hfu_f ai2.toNat hai2_lt
                                            have h13_lt : 13 + ai2.toNat < gu3.length := by omega
                                            intro h0
                                            apply hp_nz
                                            rw [List.getElem?_eq_getElem h13_lt]
                                            congr 1; apply BitVec.eq_of_toNat_eq
                                            have hlt64 := (gu3[13 + ai2.toNat]'h13_lt).isLt
                                            have h0n : (gu3[13 + ai2.toNat]'h13_lt).toNat %
                                                2 ^ 64 = 0 := by
                                              dsimp only [gu3]; subst_vars
                                              simpa [BitVec.toNat_setWidth] using
                                                congrArg BitVec.toNat h0
                                            have : (gu3[13 + ai2.toNat]'h13_lt).toNat = 0 := by
                                              omega
                                            simpa using this
                                          · ftactic =>
                                            have hai2_lt : ai2.toNat < 3 := by
                                              rw [h3] at hc; omega
                                            have hfu_f : fu = false := by assumption
                                            have hp_nz := hnz_all hfu_f ai2.toNat hai2_lt
                                            have h13_lt : 13 + ai2.toNat < gu3.length := by omega
                                            intro h0
                                            apply hp_nz
                                            rw [List.getElem?_eq_getElem h13_lt]
                                            congr 1; apply BitVec.eq_of_toNat_eq
                                            have hlt64 := (gu3[13 + ai2.toNat]'h13_lt).isLt
                                            have h0n : (gu3[13 + ai2.toNat]'h13_lt).toNat %
                                                2 ^ 64 = 0 := by
                                              dsimp only [gu3]; subst_vars
                                              simpa [BitVec.toNat_setWidth] using
                                                congrArg BitVec.toNat h0
                                            have : (gu3[13 + ai2.toNat]'h13_lt).toNat = 0 := by
                                              omega
                                            simpa using this
                                          · ftactic =>
                                            have hai2_lt : ai2.toNat < 3 := by
                                              rw [h3] at hc; omega
                                            refine wp_call_of_spec _ _ (hSqrt _ _ _ X ?_)
                                            dsimp only [mabIsqrtSpec]
                                            sym => fsteps_nogrp; ftactic =>
                                            apply wp_join_state_pure
                                              (id : Tup Val [i64] → _) (fun _ => True)
                                            · intro J6 ⟨sc, ⟨⟩⟩ _
                                              dsimp only [id_eq]; simp only [Blocks.get]
                                              apply wp_join_state_pure
                                                (id : Tup Val [i32, i64] → _)
                                                (fun st => st.1.toNat < 3)
                                              · intro J7 ⟨ba3, bv3, ⟨⟩⟩ hba3
                                                dsimp only [id_eq] at hba3 ⊢
                                                simp only [Blocks.get]
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    have : (ai2 + 1).toNat = ai2.toNat + 1 := by
                                                      rw [BitVec.toNat_add]; simp; omega
                                                    omega
                                                  · ftactic =>
                                                    have : (ai2 + 1).toNat = ai2.toNat + 1 := by
                                                      rw [BitVec.toNat_add]; simp; omega
                                                    exact ⟨by omega, hba3⟩
                                              · intro J7 hJ7
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => exact hai2_lt
                                                  · ftactic => exact hai2_lt
                                                  · ftactic => exact hba2_lt
                                            · intro J6 hJ6
                                              simp only [wp, Op.wp, OpCode.wp, liftCmp,
                                                lift1, lift2, vals, Arg.val, CmpOp.evalBits]
                                              exact ⟨fun _ => hJ6 _ trivial,
                                                fun _ => hJ6 _ trivial⟩
                                          · ftactic => exact hba2_lt
                              · intro J3 hJ3
                                apply wp_while_state_pure (id : Tup Val [i32] → _)
                                  (fun st => 3 - st.1.toNat)
                                  (fun st => st.1.toNat ≤ 3 ∧
                                    ∀ j < st.1.toNat, gu3[13 + j]? ≠ some 0#32)
                                · intro J3l hJ3l
                                  exact hJ3l (0#32, ()) ⟨by decide, fun j hj => by simp at hj⟩
                                · intro J3l ⟨ai, ⟨⟩⟩ ⟨hai_le, hprev⟩ hrec3l
                                  dsimp only [id_eq] at hai_le hprev hrec3l ⊢
                                  simp only [Blocks.get]
                                  have h3 : (3 : BitVec 32).toNat = 3 := rfl
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hai_lt : ai.toNat < 3 := by
                                          have hlt : ai.toNat < (3 : BitVec 32).toNat :=
                                            by assumption
                                          omega
                                        exact ⟨hai_lt, fun hf => by cases hf⟩
                                    · ftactic =>
                                        have hai_lt : ai.toNat < 3 := by
                                          have hlt : ai.toNat < (3 : BitVec 32).toNat :=
                                            by assumption
                                          omega
                                        have hai1 : (ai + 1).toNat = ai.toNat + 1 := by
                                          rw [BitVec.toNat_add]; simp; omega
                                        omega
                                    · ftactic =>
                                        have hai_lt : ai.toNat < 3 := by
                                          have hlt : ai.toNat < (3 : BitVec 32).toNat :=
                                            by assumption
                                          omega
                                        have hai1 : (ai + 1).toNat = ai.toNat + 1 := by
                                          rw [BitVec.toNat_add]; simp; omega
                                        refine ⟨by omega, fun j hj => ?_⟩
                                        rw [hai1] at hj
                                        by_cases hjeq : j = ai.toNat
                                        · subst hjeq
                                          have h13_lt : 13 + ai.toNat < gu3.length := by omega
                                          rw [List.getElem?_eq_getElem h13_lt]
                                          intro hEq
                                          injection hEq with h0
                                          have hne : ¬ gu3[13 + ai.toNat]'h13_lt = 0#32 := by
                                            dsimp only [gu3]; subst_vars; assumption
                                          exact hne h0
                                        · exact hprev j (by omega)
                                    · ftactic =>
                                        have hai3 : ai.toNat = 3 := by
                                          have hge : ¬(ai.toNat < (3 : BitVec 32).toNat) :=
                                            by assumption
                                          omega
                                        exact ⟨by decide, fun _ j hj => hprev j (hai3 ▸ hj)⟩
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_call_of_spec _ _ (hRew _ m1 _ X ?_)
                              dsimp only [mabEpochRewardSpec]
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                              · intro J3 ⟨rew32, ⟨⟩⟩ _
                                dsimp only [id_eq, Blocks.get]
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                                · intro J4 ⟨nr, ⟨⟩⟩ _
                                  dsimp only [id_eq, Blocks.get]
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_join0 (fun m3 => ∃ gu3 : List (BitVec 32),
                                    gu3.length = 64 ∧ gu3[23]? = vs1.glue_used[23]? ∧
                                    (Eq (h1.At hp) ⋆ array (t := i32) h1.glue_used gu3 ⋆
                                      (array64 (hp - 2304#64) ext1 ⋆
                                        ArrSet h1 (searchArrs.filter (· ∉ [.glue_used])) vs1 ⋆
                                        swpSchedRegion h1 ⋆ R)) m3)
                                  · rintro _ m3 ⟨gu3, hgu3_len, hgu3_23, hm3⟩
                                    apply wp_join0 (fun m4 => ∃ gu4 : List (BitVec 32),
                                      gu4.length = 64 ∧ gu4[23]? = vs1.glue_used[23]? ∧
                                      (Eq (h1.At hp) ⋆ array (t := i32) h1.glue_used gu4 ⋆
                                        (array64 (hp - 2304#64) ext1 ⋆
                                          ArrSet h1 (searchArrs.filter (· ∉ [.glue_used])) vs1 ⋆
                                          swpSchedRegion h1 ⋆ R)) m4)
                                    · rintro _ m4 h4; exact hJ2 m4 h4
                                    · intro J6 hJ6
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          refine ⟨_, ?_, ?_, by framecalc⟩
                                          · omega
                                          · subst_vars; simp [List.getElem?_set_ne, hgu3_23]
                                        · ftactic => exact ⟨gu3, hgu3_len, hgu3_23, hm3⟩
                                  · intro J5 hJ5
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        refine ⟨_, ?_, ?_, by framecalc⟩
                                        · omega
                                        · subst_vars
                                          rw [List.getElem?_set_ne (by omega),
                                            List.getElem?_set_ne (by omega)]
                                      · ftactic =>
                                        refine ⟨_, ?_, ?_, by framecalc⟩
                                        · omega
                                        · subst_vars
                                          rw [List.getElem?_set_ne (by omega)]
                                · intro J4 hJ4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => trivial
                                    · ftactic => trivial
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => trivial
                                  · ftactic => trivial
                          · ftactic => exact ⟨vs1.glue_used, hgu1_len, rfl, hm1_gu⟩
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic => decide
                  · ftactic => bv_omega

/-- `mabSwitchModeSpec` directly discharges Kissat's `searchM6ScalarSpecWith [] empHdrFrame`. -/
public theorem mabSwitchModeSpec_implies_searchM6 :
    ∀ a m Q X, searchM6ScalarSpecWith [] empHdrFrame a m Q X →
      mabSwitchModeSpec a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, ?_, ?_⟩
  · simpa [empHdrFrame, sep_emp] using hm
  · intro h' ext' vs' m' hm6' hcfg hcv hal hwl hte hpr hcl htl hmc hinc hdm hel hfl hoom
      hlen' hinv' hm'
    have hview : searchView h' = searchView h := by
      unfold searchView
      rw [hcfg.symm, hcv, hal, hwl, hte, hpr, hcl, htl, hmc, hel, hdm, hinc, hoom]
    exact hQ h' ext' vs' m' hm6' hview hfl hoom hlen' hinv'
      (by simpa [empHdrFrame, sep_emp] using hm')

/-! ## 7. Canonical `TableImpl` Assembly for `Vibesat.Mab` -/

/-- Upstream Kissat dependencies required by `Vibesat.Mab.Src.fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"f64u_add", [i64, i64], [i64], f64uAddSpec, true⟩
  , ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩
  , ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩
  , ⟨"kissat_push_heap", [i64, i32], [], pushHeapSpec, true⟩
  , ⟨"kissat_switch_search_mode", [i64], [], switchModeSpec, true⟩ ]

public theorem specs_sigs :
    Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by
  decide

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    Env.Sat.has hDeps (by unfold deps; exact List.mem_cons_self) f64uAddSpec_xfree
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    Env.Sat.has hDeps (by unfold deps; exact .tail _ List.mem_cons_self) f64uMulSpec_xfree
  have hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec :=
    Env.Sat.has hDeps (by unfold deps; exact .tail _ (.tail _ List.mem_cons_self))
      f64uFromU64Spec_xfree
  have hPush : Γ.Has "kissat_push_heap" pushHeapSpec :=
    Env.Sat.has hDeps (by unfold deps; exact .tail _ (.tail _ (.tail _ List.mem_cons_self)))
      pushHeapSpec_xfree
  have hSw : Γ.Has "kissat_switch_search_mode" switchModeSpec :=
    Env.Sat.has hDeps
      (by unfold deps; exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (by unfold switchModeSpec; xfree)
  have hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec :=
    Env.Sat.has hSelf (by unfold Spec.specs; exact List.mem_cons_self) mabIlog2Spec_xfree
  have hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec :=
    Env.Sat.has hSelf (by unfold Spec.specs; exact .tail _ List.mem_cons_self) mabIsqrtSpec_xfree
  have hRew : Γ.Has "vibesat_mab_epoch_reward" mabEpochRewardSpec :=
    Env.Sat.has hSelf (by unfold Spec.specs; exact .tail _ (.tail _ List.mem_cons_self))
      mabEpochRewardSpec_xfree
  have hApply : Γ.Has "vibesat_mab_apply_arm" mabApplyArmSpec :=
    Env.Sat.has hSelf
      (by unfold Spec.specs; exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      mabApplyArmSpec_xfree
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_mab_ilog2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_isqrt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_epoch_reward_wp Γ hLog⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_ucb1_select_wp Γ hLog hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_apply_arm_wp Γ hAdd hMul hFrom hPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_switch_mode_wp Γ hSw hRew hLog hSqrt hApply⟩,
    trivial⟩

end LeanQbe.T.Examples.Vibesat.Mab.Proofs
