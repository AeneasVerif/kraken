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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp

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
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Vibesat.Mab.Proofs

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Restart LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search LeanQbe.T.Examples.Vibesat.Mab.Ref
open LeanQbe.T.Examples.Vibesat.Mab.Src LeanQbe.T.Examples.Vibesat.Mab.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

fc_unfold MabApplyMem
fc_unfold HeapMem
fc_unfold SearchMem

/-! ## 5. `vibesat_mab_apply_arm` WP Proof -/

@[reducible] private def lenList {α : Type} {xs : List α} {n : Nat} (_ : xs.length = n) := xs

@[simp] private theorem set_heap_len_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_heap_len a).set_heap_len b = h.set_heap_len b := by
  cases h; rfl

private theorem heapOk_of_mab {hp : BitVec 64} {h : FullHdr} {hl : BitVec 64}
    {fl hpa hpa' ps ps' qs : List (BitVec 32)} {sc sc' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32) (hhpa : h.cur_vars.toNat ≤ hpa.length)
    (hps : h.cur_vars.toNat ≤ ps.length) (hsc : h.cur_vars.toNat ≤ sc.length)
    (hh : hpa'.length = hpa.length) (hp_l : ps'.length = ps.length)
    (hs : sc'.length = sc.length)
    (_ : (MabApplyMem hp (h.set_heap_len hl) fl hpa' ps' qs sc' ⋆ R) m) :
    HeapOk (h.set_heap_len hl) hpa' ps' sc' := by
  cases h; exact ⟨hcv32, hh ▸ hhpa, hp_l ▸ hps, hs ▸ hsc⟩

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
    · fjoin_same
      · fsteps_nogrp
        fjoin0! (fun m1 => ∃ sc1 : List (BitVec 64),
          sc1.length = sc.length ∧ (MabApplyMem hp h fl hpa ps qs sc1 ⋆ R) m1)
        · ftactic =>
            have hsc1_len := ‹List.length _ = sc.length›
          fsteps_nogrp
          floop_inv
            (inv := fun (v, ()) m2 => v.toNat ≤ h.cur_vars.toNat ∧
              ∃ ps2 : List (BitVec 32), ps2.length = ps.length ∧
                (MabApplyMem hp h fl hpa ps2 qs (lenList hsc1_len) ⋆ R) m2)
            (μ := fun (v, ()) => h.cur_vars.toNat - v.toNat)
          · fsteps_nogrp
            · ftactic => exact ⟨Nat.zero_le _, ps, rfl, by framecalc⟩
          · fsteps_nogrp
            · ftactic => c0_grind
            · ftactic => refine ⟨by c0_grind, _, ?_, by framecalc⟩; c0_grind
            · ftactic =>
                have hps2_len := ‹List.length _ = ps.length›
              floop_inv
                (inv := fun (v3, ()) m3 => v3.toNat ≤ h.cur_vars.toNat ∧
                  ∃ hl3 hpa3 ps3, hpa3.length = hpa.length ∧ ps3.length = ps.length ∧
                    (MabApplyMem hp (h.set_heap_len hl3) fl hpa3 ps3 qs (lenList hsc1_len) ⋆ R) m3)
                (μ := fun (v3, ()) => h.cur_vars.toNat - v3.toNat)
              · fsteps_nogrp
                · ftactic =>
                    exact ⟨Nat.zero_le _, 0#64, hpa, lenList hps2_len, rfl, hps2_len, by framecalc⟩
              · fsteps_nogrp
                · fjoin0! (fun m4 => ∃ hl4 hpa4 ps4,
                    hpa4.length = hpa.length ∧ ps4.length = ps.length ∧
                    (MabApplyMem hp (h.set_heap_len hl4) fl hpa4 ps4 qs (lenList hsc1_len) ⋆ R) m4)
                  · fsteps_nogrp
                    · ftactic => c0_grind
                    · ftactic => exact ⟨by c0_grind, _, _, _, ‹_›, ‹_›, by framecalc⟩
                  · fsteps_nogrp
                    · ftactic =>
                        have _ := heapOk_of_mab hcv32 hhpa hps hsc ‹_› ‹_› ‹_›
                          ‹(MabApplyMem hp _ fl _ _ qs _ ⋆ R) _›
                      fcall! hPush
                      fsteps_nogrp
                      ftactic =>
                        simp only [set_heap_len_idem] at *
                        refine ⟨_, _, _, ?_, ?_, by framecalc⟩ <;> omega
                    · ftactic => exact ⟨_, _, _, ‹_›, ‹_›, by framecalc⟩
                · ftactic => exact hQ _ _ _ _ _ ‹_› ‹_› ‹_› (by framecalc)
        · fjoin0_same
          · floop_inv
              (inv := fun (v, ()) m1 => v.toNat ≤ h.cur_vars.toNat ∧
                ∃ sc1 : List (BitVec 64), sc1.length = sc.length ∧
                  (MabApplyMem hp h fl hpa ps qs sc1 ⋆ R) m1)
              (μ := fun (v, ()) => h.cur_vars.toNat - v.toNat)
            · fsteps_nogrp
              · ftactic => exact ⟨Nat.zero_le _, sc, rfl, hm⟩
            · fsteps_nogrp
              · fjoin0! (fun m2 => ∃ sc2 : List (BitVec 64),
                  sc2.length = sc.length ∧ (MabApplyMem hp h fl hpa ps qs sc2 ⋆ R) m2)
                · fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic => exact ⟨by c0_grind, _, ‹_›, by framecalc⟩
                · fsteps_nogrp
                  · fjoin_same
                    · fjoin0! (fun m2 => ∃ sc2 : List (BitVec 64),
                        sc2.length = sc.length ∧ (MabApplyMem hp h fl hpa ps qs sc2 ⋆ R) m2)
                      · ftactic => exact ⟨_, ‹_›, by framecalc⟩
                      · fsteps_nogrp
                        · fjoin_same
                          · fsteps_nogrp; fcall hFrom; fsteps_nogrp; fcall hMul
                            fsteps_nogrp; fcall hMul; fsteps_nogrp
                            fjoin_same
                            · fsteps_nogrp; fcall hAdd; fsteps_nogrp
                              · ftactic => refine ⟨_, ?_, by framecalc⟩; c0_grind
                            · fsteps_nogrp; fcall hMul; fsteps_nogrp
                          · fsteps_nogrp
                        · ftactic => exact ⟨_, ‹_›, by framecalc⟩
                    · fsteps_nogrp
                  · ftactic => exact ⟨_, ‹_›, by framecalc⟩
              · ftactic => exact ⟨_, ‹_›, by framecalc⟩
          · fsteps_nogrp
            · ftactic => exact ⟨sc, rfl, hm⟩
      · fsteps_nogrp

/-! ## 6. `vibesat_mab_switch_mode` WP Proof & `searchM6ScalarSpecWith` Bridge -/

private abbrev GuMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (gu : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs ⋆
      swpSchedRegion h ⋆ R)

fc_unfold GuMem

private theorem guMem_to_array {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {gu : List (BitVec 32)} {m : Mem 64}
    (hm : GuMem hp h ext vs R gu m) :
    (array (t := i32) h.glue_used gu ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs ⋆ swpSchedRegion h ⋆ R)) m := by
  unfold GuMem at hm; exact sep_cast hm (by ac_rfl)

private theorem guMem_of_array {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {gu : List (BitVec 32)} {m : Mem 64}
    (hm : (array (t := i32) h.glue_used gu ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs ⋆ swpSchedRegion h ⋆ R)) m) :
    GuMem hp h ext vs R gu m := by
  unfold GuMem; exact sep_cast hm (by ac_rfl)

private theorem searchSparseInv_set_gu_lt23 {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {gu' : List (BitVec 32)} (hinv : SearchSparseInv F0 h vs)
    (h23 : gu'[23]? = vs.glue_used[23]?) :
    SearchSparseInv F0 h (vs.set .glue_used gu') := by
  rcases hinv with ⟨F_cur, hw⟩
  exact ⟨F_cur,
    { hw with
      witness := { hw.witness with }
      swp_sched_len_le := by simpa [arrset_simp, h23] using hw.swp_sched_len_le }⟩

private theorem searchSparseInv_mab_apply {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {hl' : BitVec 64} {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    (hinv : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 (h.set_heap_len hl')
      (((vs.set .heap hpa').set .pos ps').set .score sc') := by
  rcases hinv with ⟨F_cur, hw⟩
  cases vs
  exact ⟨F_cur, { hw with witness := { hw.witness with } }⟩

private theorem arrLensOk_mab_apply {h : FullHdr} {vs : ArrVals}
    {hl' : BitVec 64} {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    (hlen : ArrLensOk h searchArrs vs)
    (hh : hpa'.length = vs.heap.length) (hp_l : ps'.length = vs.pos.length)
    (hs : sc'.length = vs.score.length) :
    ArrLensOk (h.set_heap_len hl') searchArrs
      (((vs.set .heap hpa').set .pos ps').set .score sc') := by
  have hcfg : h.CfgEq (h.set_heap_len hl') := by cases h; rfl
  have hl := arrLensOk_subset_congr_hdr hcfg (List.Subset.refl _) hlen
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set hl .heap hpa'
    (hh.trans (hl .heap (by decide)))) .pos ps' (hp_l.trans (hl .pos (by decide))))
    .score sc' (hs.trans (hl .score (by decide)))

private theorem searchMem_carve_gu {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchMem hp h ext vs ⋆ R) m) :
    GuMem hp h ext vs R vs.glue_used m := by
  unfold SearchMem at hm; fcarve [.glue_used] at hm
  simp only [GuMem, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm ⊢
  framecalc using hm

private theorem searchMem_merge_gu {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {gu' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : GuMem hp h ext vs R gu' m) :
    (SearchMem hp h ext (vs.set .glue_used gu') ⋆ R) m := by
  unfold SearchMem; fcarve [.glue_used]
  rw [show ArrSet h (searchArrs.filter (· ∉ [.glue_used])) (vs.set .glue_used gu') =
    ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs by arr_congr]
  simp only [GuMem, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm ⊢
  framecalc using hm

private theorem finish_mab_q {F0 : CNF Nat} {hp : BitVec 64} {h h' : FullHdr}
    {ext' : List (BitVec 64)} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    (hm6' : M6Geom hp ext') (hv : searchView h' = searchView h)
    (hfl : h'.fuel = h.fuel) (hoom : h'.oom = h.oom)
    (hlen' : ArrLensOk h' searchArrs vs') (hinv' : SearchSparseInv F0 h' vs')
    (hm' : (SearchMem hp h' ext' vs' ⋆ R) m')
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.wlen = h.wlen → h'.trail_end = h.trail_end → h'.propagated = h.propagated →
      h'.cur_level = h.cur_level → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.inconsistent = h.inconsistent → h'.dense_mode = h.dense_mode →
      h'.extend_len = h.extend_len → h'.fuel = h.fuel → h'.oom = h.oom →
      ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
      (SearchMem hp h' ext' vs' ⋆ R) m' → Q () m') : Q () m' :=
  hQ h' ext' vs' m' hm6' (congrArg SearchCoreView.cfg hv)
    (congrArg SearchCoreView.cur_vars hv) (congrArg SearchCoreView.arena_len hv)
    (congrArg SearchCoreView.wlen hv) (congrArg SearchCoreView.trail_end hv)
    (congrArg SearchCoreView.propagated hv) (congrArg SearchCoreView.cur_level hv)
    (congrArg SearchCoreView.tmp_len hv) (congrArg SearchCoreView.min_clr_len hv)
    (congrArg SearchCoreView.inconsistent hv) (congrArg SearchCoreView.dense_mode hv)
    (congrArg SearchCoreView.extend_len hv) hfl hoom hlen' hinv' hm'

private theorem finish_mab_gu {F0 : CNF Nat} {hp : BitVec 64} {h h1 : FullHdr}
    {ext1 : List (BitVec 64)} {vs1 : ArrVals} {gu' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    (hm6_1 : M6Geom hp ext1) (hv1 : searchView h1 = searchView h)
    (hfl1 : h1.fuel = h.fuel) (hoom1 : h1.oom = h.oom)
    (hlen1 : ArrLensOk h1 searchArrs vs1) (hinv1 : SearchSparseInv F0 h1 vs1)
    (hm' : GuMem hp h1 ext1 vs1 R gu' m')
    (hgl : gu'.length = 64) (h23 : gu'[23]? = vs1.glue_used[23]?)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len →
      h'.wlen = h.wlen → h'.trail_end = h.trail_end → h'.propagated = h.propagated →
      h'.cur_level = h.cur_level → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.inconsistent = h.inconsistent → h'.dense_mode = h.dense_mode →
      h'.extend_len = h.extend_len → h'.fuel = h.fuel → h'.oom = h.oom →
      ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
      (SearchMem hp h' ext' vs' ⋆ R) m' → Q () m') : Q () m' :=
  finish_mab_q hm6_1 hv1 hfl1 hoom1 (arrLensOk_set hlen1 .glue_used gu' hgl)
    (searchSparseInv_set_gu_lt23 hinv1 h23) (searchMem_merge_gu hm') hQ

private theorem searchMem_merge_mabApply {hp : BitVec 64} {h : FullHdr}
    {hl' : BitVec 64} {ext : List (BitVec 64)} {vs : ArrVals}
    {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MabApplyMem hp (h.set_heap_len hl') vs.flags hpa' ps' vs.q_stamp sc' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs ⋆ swpSchedRegion h ⋆ R)) m) :
    (SearchMem hp (h.set_heap_len hl') ext
      (((vs.set .heap hpa').set .pos ps').set .score sc') ⋆ R) m := by
  have hcfg : h.CfgEq (h.set_heap_len hl') := by cases h; rfl
  unfold SearchMem
  rw [ArrSet.carve mabApplyArrs (by decide) searchArrs_nodup (by decide),
    ← ArrSet.congr_hdr hcfg (as := searchArrs.filter (· ∉ mabApplyArrs)),
    swpSchedRegion_cfgEq hcfg,
    show ArrSet h (searchArrs.filter (· ∉ mabApplyArrs))
        (((vs.set .heap hpa').set .pos ps').set .score sc') =
      ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs by arr_congr]
  unfold MabApplyMem at hm
  simp only [mabApplyArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    FullHdr.set_heap_len]
  framecalc using hm

private theorem mab_apply_tail {Γ : Env}
    (hApply : Γ.Has "vibesat_mab_apply_arm" mabApplyArmSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h h1 : FullHdr} {ext1 : List (BitVec 64)}
    {vs1 : ArrVals} {gu3 : List (BitVec 32)} {arm32 : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post []} {X : XPost}
    (hm6_1 : M6Geom hp ext1) (hview1 : searchView h1 = searchView h)
    (hfl1 : h1.fuel = h.fuel) (hoom1 : h1.oom = h.oom)
    (hb1 : SearchHdrBounds h1) (hlen1 : ArrLensOk h1 searchArrs vs1)
    (hinv1 : SearchSparseInv F0 h1 vs1)
    (hgu3_len : gu3.length = 64) (hgu3_23 : gu3[23]? = vs1.glue_used[23]?)
    (hm : GuMem hp h1 ext1 vs1 R (gu3.set 9 arm32) m1)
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
  have hsm3 := searchMem_merge_gu hm
  have hlen3 := arrLensOk_set hlen1 .glue_used (gu3.set 9 arm32)
    ((List.length_set ..).trans hgu3_len)
  have hinv3 := searchSparseInv_set_gu_lt23 (gu' := gu3.set 9 arm32) hinv1
    (by simp [List.getElem?_set_ne, hgu3_23])
  unfold SearchMem at hsm3; fcarve for mabApplyArrs at hsm3
  have hcv_mx := hb1.dense.cur_vars_le
  have hmx_lt := hb1.dense.max_vars_lt; unfold dimacsBound at hmx_lt
  apply hApply
  refine ⟨h1, vs3.flags, vs3.heap, vs3.pos, vs3.q_stamp, vs3.score,
    array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 (searchArrs.filter (· ∉ mabApplyArrs)) vs3 ⋆ swpSchedRegion h1 ⋆ R,
    by omega, hcv_mx,
    by have : vs3.flags.length = h1.max_vars.toNat := hlen3 .flags (by decide); omega,
    by have : vs3.heap.length = h1.max_vars.toNat := hlen3 .heap (by decide); omega,
    by have : vs3.pos.length = h1.max_vars.toNat := hlen3 .pos (by decide); omega,
    by have : vs3.score.length = h1.max_vars.toNat := hlen3 .score (by decide); omega,
    by have : vs3.q_stamp.length = h1.max_vars.toNat := hlen3 .q_stamp (by decide); omega,
    by simp only [MabApplyMem, mabApplyArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
         vs3] at hsm3 ⊢
       framecalc using hsm3, ?_⟩
  intro hl4 hpa4 ps4 sc4 m4 hh4 hp4 hs4 hm4
  exact finish_mab_q hm6_1 (by cases h1; exact hview1) (by cases h1; exact hfl1)
    (by cases h1; exact hoom1) (arrLensOk_mab_apply hlen3 hh4 hp4 hs4)
    (searchSparseInv_mab_apply hinv3) (searchMem_merge_mabApply hm4) hQ

private c0_subexpr! mabUcb1Sub from vibesat_mab_switch_mode_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_jnz, jnzF]

private theorem mab_ucb1_wp {Γ : Env}
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec)
    (hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec)
    {hp guPtr : BitVec 64} {gu3 : List (BitVec 32)} {R_gu : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hgu3_len : gu3.length = 64)
    (hm : (array (t := i32) guPtr gu3 ⋆ R_gu) m)
    (hk : ∀ (arm32 : BitVec 32) (m' : Mem 64), arm32.toNat < 3 →
      (array (t := i32) guPtr (gu3.set 9 arm32) ⋆ R_gu) m' →
      Γ "vibesat_mab_apply_arm" [i64, i64] [] (hp, BitVec.setWidth 64 arm32, ()) m' Q X) :
    wp Γ Q X (mabUcb1Sub hp guPtr) m := by
  unfold mabUcb1Sub
  sym =>
    fjoin_same (fun (ba, fu, _ai, ()) => ba.toNat < 3 ∧
      (fu = false → ∀ j < 3, (gu3[13 + j]?.getD 0#32).toNat ≠ 0))
    · fjoin_same (fun (arm32, _ai4, ()) => arm32.toNat < 3)
      · fsteps_nogrp
        ftactic =>
          exact wp_call_of_spec _ _ (hk _ _ ‹_› (by framecalc))
      · fsteps_nogrp
        · ftactic => assumption
        · ftactic =>
            have hfn := ‹fu = false → ∀ j < 3, (gu3[13 + j]?.getD 0#32).toNat ≠ 0› ‹fu = false›
            have hp_nz : ∀ (i : BitVec 32) (_ : i.toNat < 3),
                BitVec.setWidth 64 (gu3[13 + i.toNat]'(by omega)) ≠ 0#64 := fun i hi => by
              have hnz := hfn i.toNat hi; flist at hnz; c0_grind
          fcall hLog
          fsteps_nogrp
          floop_inv
            (inv := fun (ba2, ai2, _bv2, ()) => ai2.toNat ≤ 3 ∧ ba2.toNat < 3)
            (μ := fun (_ba2, ai2, _bv2, ()) => 3 - ai2.toNat)
          · fsteps_nogrp
            · ftactic => assumption
          · fsteps_nogrp
            · ftactic => exact hp_nz ai2 (by c0_grind)
            · ftactic => exact hp_nz ai2 (by c0_grind)
            · fcall hSqrt
              fsteps_nogrp
              fjoin_same
              · fjoin_same (fun (ba3, _bv3, ()) => ba3.toNat < 3)
                · fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic => exact ⟨by c0_grind, ‹_›⟩
                · fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic => c0_grind
                  · ftactic => assumption
              · fsteps_nogrp
            · ftactic => assumption
    · floop_inv
        (inv := fun (ai, ()) => ai.toNat ≤ 3 ∧
          ∀ j < ai.toNat, (gu3[13 + j]?.getD 0#32).toNat ≠ 0)
        (μ := fun (ai, ()) => 3 - ai.toNat)
      · fsteps_nogrp
        · ftactic => exact fun _ _ => by c0_grind
      · fsteps_nogrp
        · ftactic => exact ⟨by c0_grind, fun hf => by cases hf⟩
        · ftactic => c0_grind
        · ftactic =>
            have hprev := ‹∀ j < ai.toNat, _›
            have hai_lt : ai.toNat < 3 := by c0_grind
            refine ⟨by c0_grind, fun j hj => ?_⟩
            by_cases hjeq : j = ai.toNat
            · subst hjeq; flist; c0_grind
            · exact hprev j (by c0_grind)
        · ftactic =>
            have hprev := ‹∀ j < ai.toNat, _›
            have hai3 : ai.toNat = 3 := by c0_grind
            exact ⟨by decide, fun _ j hj => hprev j (hai3 ▸ hj)⟩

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
    ftactic =>
      refine wp_call_of_spec _ _
        (hSw (hp, ()) m _ X (Kissat.Proofs.Full.search_switchMode_le (hp, ()) m _ X
          ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, by simpa [empHdrFrame, sep_emp] using hm, ?_⟩))
      intro h1 ext1 vs1 m1 hm6_1 hview1 hfl1 hoom1 hlen1 hinv1 hm1_raw
      have hb1 : SearchHdrBounds h1 := searchHdrBounds_of_view hview1 hb
      have hm1_gu := searchMem_carve_gu (by simpa [empHdrFrame, sep_emp] using hm1_raw)
      have hgu1_len : vs1.glue_used.length = 64 := hlen1 .glue_used (by decide)
      clear hm hm1_raw
      fbox_ctx hctx := [hQ, hview1, hm6_1, hb1, hlen1, hinv1]
      sym =>
        fsteps_nogrp
        · funbox_ctx hctx => [hQ, hview1, hm6_1, hb1, hlen1, hinv1]
          ftactic =>
            refine finish_mab_gu hm6_1 hview1 hfl1 hoom1 hlen1 hinv1 (by framecalc) ?_ ?_ hQ
            · omega
            · subst_vars; simp [List.getElem?_set_ne]
        · fjoin_same (fun (ca, ()) => ca.toNat < 3)
          · fsteps_nogrp
            fjoin0! (fun m2 => ∃ gu2 : List (BitVec 32),
              gu2.length = 64 ∧ gu2[23]? = vs1.glue_used[23]? ∧ GuMem hp h1 ext1 vs1 R gu2 m2)
            · fsteps_nogrp
              · funbox_ctx hctx => [hQ, hview1, hm6_1, hb1, hlen1, hinv1]
                ftactic =>
                  refine finish_mab_gu hm6_1 hview1 hfl1 hoom1 hlen1 hinv1 (by framecalc) ?_ ?_ hQ
                  · omega
                  · subst_vars; simp [List.getElem?_set_ne, ‹_ = vs1.glue_used[23]?›]
              · funbox_ctx hctx => [hQ, hview1, hm6_1, hb1, hlen1, hinv1]
                ftactic =>
                  have hgu2_len := ‹List.length _ = 64›
                  let gu2 := lenList hgu2_len
                  let gu3 := (gu2.set 11 (BitVec.setWidth 32 h1.conflicts)).set
                    12 (BitVec.setWidth 32 h1.q_cur_stamp)
                  have hgu3_len : gu3.length = 64 := by
                    dsimp only [gu3]; rw [List.length_set, List.length_set]; exact hgu2_len
                  have hgu3_23 : gu3[23]? = vs1.glue_used[23]? := by
                    dsimp only [gu3]
                    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
                    exact ‹gu2[23]? = _›
                  fsplit_wp (mab_ucb1_wp hLog hSqrt hgu3_len ?_
                    fun arm32 m' _ hm' =>
                      mab_apply_tail hApply hm6_1 hview1 hfl1 hoom1 hb1 hlen1 hinv1
                        hgu3_len hgu3_23 (guMem_of_array hm') hQ)
                  subst_vars; exact guMem_to_array ‹_›
            · fsteps_nogrp
              · fcall hRew
                fjoin_same
                · fsteps_nogrp
                  fjoin_same
                  · fsteps_nogrp
                    fjoin0! (fun m3 => ∃ gu3 : List (BitVec 32),
                      gu3.length = 64 ∧ gu3[23]? = vs1.glue_used[23]? ∧
                      GuMem hp h1 ext1 vs1 R gu3 m3)
                    · fjoin0! (fun m4 => ∃ gu4 : List (BitVec 32),
                        gu4.length = 64 ∧ gu4[23]? = vs1.glue_used[23]? ∧
                        GuMem hp h1 ext1 vs1 R gu4 m4)
                      · ftactic => refine ⟨_, ‹_›, ‹_›, by framecalc⟩
                      · fsteps_nogrp
                        · ftactic =>
                            refine ⟨_, ?_, ?_, by framecalc⟩
                            · omega
                            · subst_vars; simp [List.getElem?_set_ne, ‹_ = vs1.glue_used[23]?›]
                        · ftactic => refine ⟨_, ‹_›, ‹_›, by framecalc⟩
                    · fsteps_nogrp
                      · ftactic =>
                          refine ⟨_, ?_, ?_, by framecalc⟩
                          · omega
                          · subst_vars
                            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                      · ftactic =>
                          refine ⟨_, ?_, ?_, by framecalc⟩
                          · omega
                          · subst_vars; rw [List.getElem?_set_ne (by omega)]
                  · fsteps_nogrp
                · fsteps_nogrp
              · ftactic => exact ⟨vs1.glue_used, hgu1_len, rfl, hm1_gu⟩
          · fsteps_nogrp
            · ftactic => decide
            · ftactic => c0_grind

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

private theorem sat_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl) (i : Nat)
    {nm : String} {as bs : List Ty} {S : Spec as bs}
    (hmem : tbl[i]? = some ⟨nm, as, bs, S, true⟩) (hxf : S.XFree) : Γ.Has nm S :=
  Env.Sat.has hSat (List.mem_of_getElem? hmem) hxf

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hLog := sat_at hSelf 0 rfl mabIlog2Spec_xfree
  have hSqrt := sat_at hSelf 1 rfl mabIsqrtSpec_xfree
  have hRew := sat_at hSelf 2 rfl mabEpochRewardSpec_xfree
  have hApply := sat_at hSelf 4 rfl mabApplyArmSpec_xfree
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_mab_ilog2_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_isqrt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_epoch_reward_wp Γ hLog⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_ucb1_select_wp Γ hLog hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_apply_arm_wp Γ
      (sat_at hDeps 0 rfl f64uAddSpec_xfree)
      (sat_at hDeps 1 rfl f64uMulSpec_xfree)
      (sat_at hDeps 2 rfl f64uFromU64Spec_xfree)
      (sat_at hDeps 3 rfl pushHeapSpec_xfree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_switch_mode_wp Γ
      (sat_at hDeps 4 rfl (by unfold switchModeSpec; xfree))
      hRew hLog hSqrt hApply⟩,
    trivial⟩

end LeanQbe.T.Examples.Vibesat.Mab.Proofs
