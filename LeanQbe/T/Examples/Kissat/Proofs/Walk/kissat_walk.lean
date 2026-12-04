/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_walk` (`Proofs.Walk.kissat_walk`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private theorem walk_arenaPermEq_trans' {alen : Nat} {a b c : List (BitVec 32)}
    (h12 : ArenaPermEq alen a b) (h23 : ArenaPermEq alen b c) : ArenaPermEq alen a c :=
  ⟨h23.1.trans h12.1, fun r hr =>
    let hm1 := h12.2 r hr
    let hm2 := h23.2 r (h12.1 ▸ hr)
    ⟨hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.trans hm1.2.2⟩⟩

public theorem kissat_walk_wp {Γ : Env}
    (hWarmup : Γ.Has "kissat_warmup" warmupSpec)
    (hWalkRun : Γ.Has "kissat_walk_run" walkRunSpec) :
    ∀ a m Q X, walkSpec a m Q X → Func.wp Γ kissat_walk_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, ext0, vs0, R, hg0, hb0, hdel0, hlen0, hcw0, hwat0, hlm0, hnd0, hdm0, hm0, hQ⟩
  unfold Func.wp kissat_walk_body
  refine wp_call_of_spec (as := [i64]) (bs := []) (Arg.var hp, PUnit.unit) _ ?_
  have hm_w := walk_carve_xin walkWarmupArrs_sub_walk walkArrs_nodup walkWarmupArrs_nodup hm0
  refine hWarmup (hp, ()) m _ X
    ⟨h0, F0, F_cur, ext0, vs0, ArrSet h0 (walkArrs.filter (· ∉ walkWarmupArrs)) vs0 ⋆ R,
      hg0, hb0, hdel0, (fun a ha => hlen0 a (walkWarmupArrs_sub_walk ha)), hcw0, hwat0, hnd0,
      hdm0, hm_w, fun unass1 te1 prop1 unfl1 wlen1 wu1 hl1 qsi1 qss1 ta1 ba1 oom1 fuel1 ext1
        vs1 m1 hg1 hb1 hlen1 hun1 hcw1 hwat1 hnd1 hperm1 hfu1 hfd1 hm1 => ?_⟩
  let h1 := warmupHdr h0 unass1 te1 prop1 unfl1 wlen1 wu1 hl1 qsi1 qss1 ta1 ba1 oom1 fuel1
  have hcfg1 : h0.CfgEq h1 := by cases h0; rfl
  have hm1_walk := walk_merge_xin walkWarmupArrs_sub_walk walkArrs_nodup walkWarmupArrs_nodup
    hcfg1 hun1 hm1
  have hlen1_all : ArrLensOk h1 walkArrs vs1 := walk_arrLensOk_merge hcfg1 hlen0 hlen1 hun1
  have hmx1 : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfg1.symm
  have hal1 : h1.arena_len = h0.arena_len := by cases h0; rfl
  have hdm1 : h1.dense_mode = 0#64 := by cases h0; exact hdm0
  have hlm1 : LitMarksClear h1.max_vars.toNat vs1.lit_mark := by
    have hke : vs1.lit_mark = vs0.lit_mark := hun1 .lit_mark (by decide)
    rw [hmx1, hke]; exact hlm0
  refine wp_call_of_spec (as := [i64]) (bs := []) (Arg.var hp, PUnit.unit) _ ?_
  have hm1_r := walk_carve_x walkRunArrs_sub_walk walkArrs_nodup walkRunArrs_nodup hm1_walk
  refine hWalkRun (hp, ()) m1 _ X
    ⟨h1, F_cur, vs1,
      array64 (hp - 2304#64) ext1 ⋆ ArrSet h1 (walkArrs.filter (· ∉ walkRunArrs)) vs1 ⋆ R,
      hb1, (fun a ha => hlen1_all a (walkRunArrs_sub_walk ha)), hdm1, hcw1.arena,
      hcw1.watches, hlm1, hnd1, hcw1.srch_ok, hwat1, hm1_r,
      fun oom2 wlen2 wu2 nb2 fuel2 wcnt2 vs2 m2 hb2 hlen2 hun2 hva2 hfl2 hlv2 hpt2 har2 hmw2
        hlm2 hnd2 hperm2 hfu2 hsrch2 hwat2 hm2 => ?_⟩
  let h2 := walkRunHdr h1 oom2 wlen2 wu2 nb2 fuel2 wcnt2
  have hcfg2 : h1.CfgEq h2 := by dsimp only [h2]; cases h1; rfl
  have hm2_walk := walk_merge_x walkRunArrs_sub_walk walkArrs_nodup walkRunArrs_nodup
    hcfg2 hun2 hm2
  have hspec_eq : walkRunHdr h1 oom2 wlen2 wu2 nb2 fuel2 wcnt2 = walkHdr h0 unass1 te1 prop1
      unfl1 wlen2 wu2 nb2 hl1 qsi1 qss1 ta1 ba1 oom2 fuel2 wcnt2 := by
    dsimp only [h1]; cases h0; rfl
  have hcfg02 : h0.CfgEq h2 := hcfg1.trans hcfg2
  have hlen2_all : ArrLensOk h2 walkArrs vs2 := walk_arrLensOk_merge hcfg2 hlen1_all hlen2 hun2
  have hun02 : ∀ a, a ∉ walkArrs → vs2 a = vs0 a :=
    walk_unowned_trans (walk_unowned_mono walkWarmupArrs_sub_walk hun1)
      (walk_unowned_mono walkRunArrs_sub_walk hun2)
  have hcv2 : h2.cur_vars = h1.cur_vars := by dsimp only [h2]; cases h1; rfl
  have hal2 : h2.arena_len = h1.arena_len := by dsimp only [h2]; cases h1; rfl
  have hte2 : h2.trail_end = h1.trail_end := by dsimp only [h2]; cases h1; rfl
  have hcl2 : h2.cur_level = h1.cur_level := by dsimp only [h2]; cases h1; rfl
  have hin2 : h2.inconsistent = h1.inconsistent := by dsimp only [h2]; cases h1; rfl
  have hcw2 : CoreWitnessInv F0 F_cur h2 vs2 :=
    walk_coreWitnessInv_of_arenaPermEq hcw1 hcv2 hal2 hte2 hcl2 hin2 hva2 hlv2
      (hun2 .reason (by decide)) (hun2 .trail (by decide)) (hun2 .trail_pos (by decide))
      (hun2 .frame_trail (by decide)) har2 hmw2 hperm2 hsrch2
  have hperm02 : ArenaPermEq h0.arena_len.toNat vs0.arena vs2.arena :=
    walk_arenaPermEq_trans' hperm1 (hal1 ▸ hperm2)
  have hfu02 : h2.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hfu2 hfu1
  have hcl12 : h2.cur_level = h1.cur_level := by dsimp only [h2]; cases h1; rfl
  have hfd02 : h2.cur_level ≠ 0#64 → vs2.frame_dec = vs0.frame_dec := fun hne =>
    (hun2 .frame_dec (by decide)).trans (hfd1 (by rw [← hcl12]; exact hne))
  sym =>
   fsteps_nogrp; ftactic =>
   dsimp only [h2] at hlen2_all hcw2 hwat2 hlm2 hnd2 hfu02 hfd02 hm2_walk
   rw [hspec_eq] at hb2 hlen2_all hcw2 hwat2 hlm2 hnd2 hfu02 hfd02 hm2_walk
   exact hQ unass1 te1 prop1 unfl1 wlen2 wu2 nb2 hl1 qsi1 qss1 ta1 ba1 oom2 fuel2 wcnt2
     ext1 vs2 m2 hg1 hb2 hlen2_all hun02 hcw2 hwat2 hlm2 hnd2 hperm02 hfu02 hfd02 hm2_walk

end LeanQbe.T.Examples.Kissat.Proofs.Walk
