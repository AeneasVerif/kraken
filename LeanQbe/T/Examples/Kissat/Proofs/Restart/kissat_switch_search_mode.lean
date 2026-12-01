/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_switch_search_mode
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_log10_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_swap_averages
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ilog10
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_switch_search_mode` (`Proofs.Restart.kissat_switch_search_mode`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Restart
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Restart

private theorem u32_setWidth64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem heapOk_of_switch {h h1 : FullHdr} {vs : ArrVals}
    {hp1 ps1 : List (BitVec 32)} (hok : SwitchModeOk h vs)
    (hcv : h1.cur_vars = h.cur_vars)
    (hhp : hp1.length = vs.heap.length) (hps : ps1.length = vs.pos.length) :
    HeapOk h1 hp1 ps1 vs.score :=
  { cur_vars_lt := hcv ▸ hok.cur_vars_lt
    hp_len := by rw [hcv, hhp]; exact hok.heap_le
    ps_len := by rw [hcv, hps]; exact hok.pos_le
    sc_len := by rw [hcv]; exact hok.score_le }

private structure SwCtx (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Prop where
  hTrans : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
    SwitchModeHdrMod h h' → vs'.flags = vs.flags →
    vs'.heap.length = vs.heap.length → vs'.pos.length = vs.pos.length →
    vs'.score.length = vs.score.length → vs'.q_stamp.length = vs.q_stamp.length →
    vs'.glue_used.length = 64 → (∀ a, a ∉ switchModeArrs → vs' a = vs a) →
    HInv hp h vs F → HInv hp h' vs' F
  hSwRefl : ∀ h, PSw h h
  hSwTrans : ∀ {a b c}, PSw a b → PSw b c → PSw a c
  hSwMod : ∀ {h h'}, SwitchModeHdrMod h h' → PSw h h'
  hVsRefl : ∀ vs, vs.glue_used.length = 64 → PVs vs vs
  hVsTrans : ∀ {a b c}, PVs a b → PVs b c → PVs a c
  hVsGu : ∀ {vs gu}, vs.glue_used.length = 64 → gu.length = 64 →
    GuPrefixPres vs.glue_used gu → PVs vs { vs with glue_used := gu }
  hVsHeap : ∀ {vs hp ps}, vs.glue_used.length = 64 → hp.length = vs.heap.length →
    ps.length = vs.pos.length → PVs vs { vs with heap := hp, pos := ps }
  hOut : ∀ {h h' vs vs'}, PSw h h' → PVs vs vs' → POut h vs h' vs'

private theorem SwCtx.trans_mod {PSw PVs POut HInv} (ctx : SwCtx PSw PVs POut HInv)
    {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {F : Mem 64 → Prop}
    (hm : SwitchModeHdrMod h h') (hgl : vs.glue_used.length = 64) (hInv : HInv hp h vs F) :
    HInv hp h' vs F :=
  ctx.hTrans hm rfl rfl rfl rfl rfl hgl (fun _ _ => rfl) hInv

private theorem SwCtx.trans_pos {PSw PVs POut HInv} (ctx : SwCtx PSw PVs POut HInv)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {ps' : List (BitVec 32)} {F : Mem 64 → Prop}
    (hps : ps'.length = vs.pos.length) (hgl : vs.glue_used.length = 64) (hInv : HInv hp h vs F) :
    HInv hp h { vs with pos := ps' } F :=
  @SwCtx.hTrans _ _ _ _ ctx hp h h vs { vs with pos := ps' } F (switchModeHdrMod_refl h) rfl rfl
    hps rfl rfl hgl (fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl) hInv

private theorem SwCtx.trans_hp_ps {PSw PVs POut HInv} (ctx : SwCtx PSw PVs POut HInv)
    {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {hp' ps' : List (BitVec 32)}
    {F : Mem 64 → Prop} (hm : SwitchModeHdrMod h h') (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) (hgl : vs.glue_used.length = 64)
    (hInv : HInv hp h vs F) :
    HInv hp h' { vs with heap := hp', pos := ps' } F :=
  @SwCtx.hTrans _ _ _ _ ctx hp h h' vs { vs with heap := hp', pos := ps' } F hm rfl hhp hps rfl
    rfl hgl (fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl) hInv

private theorem m6Geom_set_word {hp : BitVec 64} {ext : List (BitVec 64)}
    (hm6 : M6Geom hp ext) (idx : Nat) (v : BitVec 64) :
    M6Geom hp (ext.set idx v) :=
  ⟨hm6.cfg, by rw [List.length_set]; exact hm6.len⟩

private theorem m6Geom_wm4Write {hp : BitVec 64} {ext : List (BitVec 64)}
    (hm6 : M6Geom hp ext) (v : BitVec 64) :
    M6Geom hp (wm4Write ext v) := by
  by_cases h0 : ext[0]? = some m6Magic
  · simp only [wm4Write, h0, ↓reduceIte]
    exact ⟨hm6.cfg, by rw [List.length_set]; exact hm6.len⟩
  · simp only [wm4Write, h0, ↓reduceIte]
    exact hm6

private theorem idx_mul4_lt {x : BitVec 64} {n m : Nat}
    (hx : x.toNat < n) (hnm : n ≤ m) (hm : m < 2 ^ 32) :
    (x * 4#64).toNat / 4 < m := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    show (x.toNat * 4) % 2 ^ 64 = x.toNat * 4 from Nat.mod_eq_of_lt (by omega),
    Nat.mul_div_cancel _ (by decide)]
  omega

private theorem idx_mul4_m4 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x * 4#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    show (x.toNat * 4) % 2 ^ 64 = x.toNat * 4 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.mul_mod_left _ 4

private theorem setWidth32_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem sub_one_toNat {n : BitVec 64} (h0 : 0 < n.toNat) :
    (n - 1#64).toNat = n.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  rfl

private theorem gu_set64_step {base gu : List (BitVec 32)} (hlen : gu.length = 64)
    (hpre : GuPrefixPres base gu) (idx val : BitVec 64)
    (h36 : 36 ≤ idx.toNat) (hi : idx.toNat < 63) :
    (if idx.toNat < 63 then extSet64List gu idx.toNat val else gu).length = 64 ∧
      GuPrefixPres base (if idx.toNat < 63 then extSet64List gu idx.toNat val else gu) :=
  let u := gu_set64_upd hlen (idx := idx) (val := val) h36 hi
  ⟨u.1, guPres_trans hpre u.2⟩

private theorem switchModeHdrMod_stable1 {h : FullHdr} (dt rp : BitVec 64) :
    SwitchModeHdrMod h (((((((h.set_stable 1#64).set_mode_tick_lim
      (h.search_ticks + dt)).set_mode_saved_ticks h.search_ticks).set_rel_wait
        rp).set_rel_u 1#64).set_rel_v 1#64).set_rel_trigger 0#64) :=
  ⟨1#64, h.search_ticks + dt, h.mode_confl_lim, h.search_ticks, rp, 1#64, 1#64,
    0#64, h.heap_len, h.q_search_idx, h.q_search_stamp, h.switched, h.mode_count,
    h.restart_limit, h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased,
    h.ema_slow_exp, by cases h; rfl⟩

private theorem switchModeHdrMod_qsi {h : FullHdr} (scaled qss : BitVec 64) :
    SwitchModeHdrMod h (((((h.set_stable 0#64).set_mode_confl_lim
      (h.conflicts + scaled)).set_mode_saved_ticks h.search_ticks).set_q_search_idx
        h.q_last).set_q_search_stamp qss) :=
  ⟨0#64, h.mode_tick_lim, h.conflicts + scaled, h.search_ticks, h.rel_wait,
    h.rel_u, h.rel_v, h.rel_trigger, h.heap_len, h.q_last, qss, h.switched,
    h.mode_count, h.restart_limit, h.ema_fast_biased, h.ema_fast_exp,
    h.ema_slow_biased, h.ema_slow_exp, by cases h; rfl⟩

private theorem switchMode_mem_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h switchModeArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.heap vs.heap ⋆
        array (t := i32) h.pos vs.pos ⋆ array64 h.score vs.score ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.glue_used vs.glue_used) := by
  simp only [switchModeArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem switchMode_wm0_step {h : FullHdr} {vs : ArrVals}
    {ps : List (BitVec 32)} {v : BitVec 64}
    (hv : v.toNat < h.cur_vars.toNat) (hps : ps.length = vs.pos.length)
    (hok : SwitchModeOk h vs) :
    ((v * 4#64).toNat / 4 < ps.length ∧ (v * 4#64).toNat % 4 = 0) :=
  ⟨Nat.lt_of_lt_of_le (idx_mul4_lt hv (Nat.le_refl _) hok.cur_vars_lt) (hps ▸ hok.pos_le),
    idx_mul4_m4 (Nat.lt_trans hv hok.cur_vars_lt)⟩

private theorem sw_wm4_reassoc {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  framecalc

private theorem set_heap_len_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_heap_len a).set_heap_len b = h.set_heap_len b := by
  cases h; rfl

private theorem cfgEq_set_heap_len {h h1 : FullHdr} (hc : h.CfgEq h1) (hl' : BitVec 64) :
    h.CfgEq (h1.set_heap_len hl') :=
  hc

private def swJmTarget (old_m new_m : BitVec 64) (Jm : Cont [i64, i64]) :
    Expr Val Cont [] → Expr Val Cont []
  | @Expr.group _ _ _ [ [Ty.bits 64, Ty.bits 64] ] bodies _ =>
    (bodies (Jm, ())).get .here (old_m, new_m, ())
  | _ => .ret ()

private theorem switchMode_after_jm
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop} {WSt : FullHdr → BitVec 64 → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    {hp old_m new_m : BitVec 64} {m1 : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} (Jm : Cont [i64, i64])
    (h1 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals) (F1 : Mem 64 → Prop)
    (h01_core : CoreHdrEq h h1) (hSw01 : PSw h h1) (hm6_1 : M6Geom hp ext1)
    (hfl1 : vs1.flags = vs.flags) (hgl1 : vs1.glue_used.length = 64)
    (hVs01 : PVs vs vs1) (hInv1 : HInv hp h1 vs1 F1)
    (hm1 : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 switchModeArrs vs1 ⋆ F1 ⋆ R) m1)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F' : Mem 64 → Prop) (m' : Mem 64),
      SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ F' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (swJmTarget old_m new_m Jm
      (kissat_switch_search_mode_body Val Cont (hp, ()))) m1 := by
  unfold kissat_switch_search_mode_body
  rw [swJmTarget, Blocks.get_here]
  next =>
    obtain ⟨h2, hh2_eq⟩ : ∃ h2 : FullHdr,
        h2 = (h1.set_switched (h1.switched + 1#64)).set_mode_count (h1.mode_count + 1#64) :=
      ⟨_, rfl⟩
    have hmod12 : SwitchModeHdrMod h1 h2 :=
      hh2_eq ▸ switchModeHdrMod_set_mode_count (switchModeHdrMod_set_switched
        (switchModeHdrMod_refl h1) _) _
    have hc12_core : CoreHdrEq h1 h2 := CoreHdrEq.of_switchModeHdrMod hmod12
    have hSw02 : PSw h h2 := ctx.hSwTrans hSw01 (ctx.hSwMod hmod12)
    have hInv2 : HInv hp h2 vs1 F1 := ctx.trans_mod hmod12 hgl1 hInv1
    rw [ArrSet.congr_hdr (show h1.CfgEq h2 from by rw [hh2_eq]; rfl)] at hm1
    sym => fsteps_nogrp; ftactic => (
      c0_hcall hEmaSwap
      refine ⟨h2, vs1, F1, array64 (hp - 2304#64) ext1 ⋆ R, hgl1, hInv2,
        by rw [hh2_eq]; framecalc, ?_⟩
      intro h3 vs3 F3 m2 h23_core hSw23 hfl3 hVs13 _hgu3 hinit3 _hst3 hInv3 hm2
      have h03_core : CoreHdrEq h h3 := h01_core.trans (hc12_core.trans h23_core)
      have hSw03 : PSw h h3 := ctx.hSwTrans hSw02 hSw23
      have hfl03 : vs3.flags = vs.flags := hfl3.trans hfl1
      have hVs03 : PVs vs vs3 := ctx.hVsTrans hVs01 hVs13
      have hgl3 : vs3.glue_used.length = 64 := hinit3.1
      clear hm1
      sym => fsteps_nogrp; ftactic => (
        c0_hcall hDrInit
        refine ⟨h3, ext1, vs3, F3, R, hm6_1, hInv3, by framecalc, ?_⟩
        intro ext2 m3 hm6_2 _ _ hInv3' hm3
        clear hm2
        have h1_lt : (1#64 * 8#64).toNat / 8 < ext2.length := by rw [hm6_2.len]; decide
        have h1_m8 : (1#64 * 8#64).toNat % 8 = 0 := by decide
        let StIdxInv : BitVec 64 → Mem 64 → Prop := fun idx m' =>
          (idx = 0#64 ∨ idx = 1#64) ∧ ∃ ext2a : List (BitVec 64), M6Geom hp ext2a ∧
            (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext2a ⋆
              ArrSet h3 switchModeArrs vs3 ⋆ F3 ⋆ R) m'
        sym => fsteps_nogrp; ftactic => (
          refine wp_join_state (ts := [i64]) (fun x : BitVec 64 => (x, ())) StIdxInv ?_ ?_
          · intro Jsi idx m3' ⟨hidx, ext2a, hm6_2a, hm3_a⟩
            rw [Blocks.get_here]
            have hidx_lt : ((2#64 + idx) * 8#64).toNat / 8 < ext2a.length := by
              rw [hm6_2a.len]; rcases hidx with rfl | rfl <;> decide
            have hidx_m8 : ((2#64 + idx) * 8#64).toNat % 8 = 0 := by
              rcases hidx with rfl | rfl <;> decide
            sym => fsteps_nogrp; ftactic => (
              rename_i m3b ext2b _hpkb_eq hpkb hm3b
              clear hm3_a
              have hm6_2b : M6Geom hp ext2b := ⟨hm6_2a.cfg, hpkb.trans hm6_2a.len⟩
              refine wp_join0 (fun m' => Q PUnit.unit m') ?_ ?_
              · intro Jst m_end hm_end
                rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hm_end
              · intro Jst hJst
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      let DeltaInv : BitVec 64 → Mem 64 → Prop := fun _ m' =>
                        ∃ ext3 : List (BitVec 64), M6Geom hp ext3 ∧ (Eq (h3.At hp) ⋆
                          array64 (hp - 2304#64) ext3 ⋆ ArrSet h3 switchModeArrs vs3 ⋆ F3 ⋆ R) m'
                      sym => fsteps_nogrp; ftactic => (
                        refine wp_join_state (ts := [i64]) (fun d : BitVec 64 => (d, ()))
                          DeltaInv ?_ ?_
                        · intro Jd delta m4 ⟨ext3, hm6_3, hm4⟩
                          rw [Blocks.get_here]
                          let h4 := h3.set_restart_limit (h3.conflicts + delta)
                          have hmod34 : SwitchModeHdrMod h3 h4 :=
                            switchModeHdrMod_set_restart_limit (switchModeHdrMod_refl h3) _
                          have h04_core : CoreHdrEq h h4 :=
                            h03_core.trans (CoreHdrEq.of_switchModeHdrMod hmod34)
                          have hSw04 : PSw h h4 := ctx.hSwTrans hSw03 (ctx.hSwMod hmod34)
                          have hInv4 : HInv hp h4 vs3 F3 := ctx.trans_mod hmod34 hgl3 hInv3'
                          have hm4' : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                              ArrSet h4 switchModeArrs vs3 ⋆ F3 ⋆ R) m4 :=
                            ArrSet.congr_hdr (show h3.CfgEq h4 from rfl) ▸ hm4
                          clear hm4
                          sym => fsteps_nogrp; ftactic => (
                            c0_hcall hGet64
                            refine ⟨h4, vs3, F3, array64 (hp - 2304#64) ext3 ⋆ R, hgl3, hInv4,
                              by framecalc, ?_⟩
                            clear hm4'
                            let rem := if (56#64 : BitVec 64).toNat < 63 then
                              extGet64Val vs3.glue_used 56 else 0#64
                            sym => fsteps_nogrp; ftactic => (
                              c0_hcall hGet64
                              refine ⟨h4, vs3, F3, array64 (hp - 2304#64) ext3 ⋆ R, hgl3, hInv4,
                                by framecalc, ?_⟩
                              let lc := if (62#64 : BitVec 64).toNat < 63 then
                                extGet64Val vs3.glue_used 62 else 0#64
                              let RemInv : BitVec 64 → Mem 64 → Prop := fun _ m' =>
                                ∃ (vs4 : ArrVals),
                                  vs4.glue_used.length = 64 ∧ vs4.flags = vs.flags ∧
                                  PVs vs vs4 ∧ HInv hp h4 vs4 F3 ∧
                                  (Eq (h4.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                    ArrSet h4 switchModeArrs vs4 ⋆ F3 ⋆ R) m'
                              sym => fsteps_nogrp; ftactic => (
                                refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                                  RemInv ?_ ?_
                                · intro Jr rem1 m5 ⟨vs4, hgl4, hfl4, hVs04, hInv4_vs4, hm5⟩
                                  rw [Blocks.get_here]
                                  sym => fsteps_nogrp; ftactic => (
                                    c0_hcall hSet64
                                    refine ⟨h4, vs4, F3, array64 (hp - 2304#64) ext3 ⋆ R, hgl4,
                                      hInv4_vs4, by framecalc, ?_⟩
                                    intro m6; dsimp only; intro hInv5 hm6_set
                                    clear hm5
                                    have ⟨hgu5_len, hgu5_pre⟩ := gu_set64_upd hgl4
                                      (idx := 62#64) (val := h4.conflicts) (by decide) (by decide)
                                    let gu5 := if (62#64 : BitVec 64).toNat < 63 then
                                      extSet64List vs4.glue_used 62 h4.conflicts else vs4.glue_used
                                    let vs5 := { vs4 with glue_used := gu5 }
                                    have hVs05 : PVs vs vs5 :=
                                      ctx.hVsTrans hVs04 (ctx.hVsGu hgl4 hgu5_len hgu5_pre)
                                    sym => fsteps_nogrp; ftactic => (
                                      refine wp_join0 (fun m' => Q PUnit.unit m') ?_ ?_
                                      · intro Js m_end hm_end
                                        rw [Blocks.get_here]
                                        sym => fsteps_nogrp; ftactic => exact hm_end
                                      · intro Js hJs
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => (
                                              c0_hcall hGet64
                                              refine ⟨h4, vs5, F3, array64 (hp - 2304#64) ext3 ⋆ R,
                                                hgu5_len, hInv5, by framecalc, ?_⟩
                                              let rseq0 := if (60#64 : BitVec 64).toNat < 63 then
                                                extGet64Val gu5 60 else 0#64
                                              sym => fsteps_nogrp; ftactic => (
                                                c0_hcall hSet64
                                                refine ⟨h4, vs5, F3,
                                                  array64 (hp - 2304#64) ext3 ⋆ R,
                                                  hgu5_len, hInv5, by framecalc, ?_⟩
                                                intro m7; dsimp only; intro hInv6 hm7
                                                clear hm6_set
                                                have ⟨hgu6_len, hgu6_pre⟩ := gu_set64_upd hgu5_len
                                                  (idx := 60#64) (val := rseq0 + 1#64)
                                                  (by decide) (by decide)
                                                let gu6 := if (60#64 : BitVec 64).toNat < 63 then
                                                  extSet64List gu5 60 (rseq0 + 1#64) else gu5
                                                let vs6 := { vs5 with glue_used := gu6 }
                                                have hVs06 : PVs vs vs6 := ctx.hVsTrans hVs05
                                                  (ctx.hVsGu hgu5_len hgu6_len hgu6_pre)
                                                sym => fsteps_nogrp; ftactic => (
                                                  refine wp_join_state (ts := [i64])
                                                    (fun q => (q, ())) (fun _ m' => m' = m7) ?_ ?_
                                                  · intro Jq qarg m7' hm7'
                                                    subst m7'; rw [Blocks.get_here]
                                                    sym => fsteps_nogrp; ftactic => (
                                                      c0_hcall hLog; intro lg
                                                      sym => fsteps_nogrp; ftactic => (
                                                        c0_hcall hMul; intro p_rl
                                                        sym => fsteps_nogrp; ftactic => (
                                                          c0_hcall hTo; intro rlen
                                                          sym => fsteps_nogrp; ftactic => (
                                                            refine wp_join_state (ts := [i64])
                                                              (fun r => (r, ()))
                                                              (fun _ m' => m' = m7) ?_ ?_
                                                            · intro Jrl rlen1 m8 hm8
                                                              subst m8; rw [Blocks.get_here]
                                                              sym => fsteps_nogrp; ftactic => (
                                                                c0_hcall hMul; intro p_rd
                                                                sym => fsteps_nogrp; ftactic => (
                                                                  c0_hcall hTo; intro rdelta
                                                                  sym => fsteps_nogrp; ftactic => (
                                                                    c0_hcall hSet64
                                                                    refine ⟨h4, vs6, F3,
                                                                      array64 (hp - 2304#64) ext3 ⋆
                                                                        R,
                                                                      hgu6_len, hInv6,
                                                                      by framecalc, ?_⟩
                                                                    intro m9; dsimp only
                                                                    intro hInv7 hm9; clear hm7
                                                                    have ⟨hgu7_len, hgu7_pre⟩ :=
                                                                      gu_set64_upd hgu6_len
                                                                        (idx := 56#64)
                                                                        (val := rlen1)
                                                                        (by decide) (by decide)
                                                                    let gu7 :=
                                                                      if (56#64 : BitVec 64).toNat
                                                                        < 63 then extSet64List gu6
                                                                        56 rlen1 else gu6
                                                                    let vs7 :=
                                                                      { vs6 with glue_used := gu7 }
                                                                    have hVs07 : PVs vs vs7 :=
                                                                      ctx.hVsTrans hVs06
                                                                        (ctx.hVsGu hgu6_len
                                                                          hgu7_len hgu7_pre)
                                                                    sym =>
                                                                      fsteps_nogrp; ftactic => (
                                                                      c0_hcall hSet64
                                                                      refine ⟨h4, vs7, F3,
                                                                        array64 (hp - 2304#64)
                                                                          ext3 ⋆ R,
                                                                        hgu7_len, hInv7,
                                                                        by framecalc, ?_⟩
                                                                      intro m10; dsimp only
                                                                      intro hInv8 hm10; clear hm9
                                                                      have ⟨hgu8_len, hgu8_pre⟩ :=
                                                                        gu_set64_upd hgu7_len
                                                                          (idx := 58#64)
                                                                          (val :=
                                                                            h4.conflicts + rdelta)
                                                                          (by decide) (by decide)
                                                                      let gu8 :=
                                                                        if (58#64 : BitVec 64).toNat
                                                                          < 63 then
                                                                          extSet64List gu7 58
                                                                            (h4.conflicts + rdelta)
                                                                        else gu7
                                                                      let vs8 := { vs7 with
                                                                        glue_used := gu8 }
                                                                      have hVs08 : PVs vs vs8 :=
                                                                        ctx.hVsTrans hVs07
                                                                          (ctx.hVsGu hgu7_len
                                                                            hgu8_len hgu8_pre)
                                                                      sym =>
                                                                        fsteps_nogrp; ftactic => (
                                                                        exact hQ h4 ext3 vs8 F3 m10
                                                                          ⟨hm6_3, h04_core, hfl4,
                                                                            hgu8_len⟩
                                                                          (ctx.hOut hSw04 hVs08)
                                                                          hInv8 (by framecalc))))))
                                                            · intro Jrl hJrl
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic => rfl
                                                                · ftactic => rfl))))
                                                  · intro Jq hJq
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => rfl
                                                      · ftactic => rfl)))
                                          · ftactic => (
                                              exact hQ h4 ext3 vs5 F3 m6
                                                ⟨hm6_3, h04_core, hfl4, hgu5_len⟩
                                                (ctx.hOut hSw04 hVs05) hInv5 (by framecalc))))
                                · intro Jr hJr
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => (
                                        refine wp_join_state (ts := [i64]) (fun q => (q, ()))
                                          (fun _ m' => (Eq (h4.At hp) ⋆
                                            array64 (hp - 2304#64) ext3 ⋆
                                            ArrSet h4 switchModeArrs vs3 ⋆ F3 ⋆ R) m') ?_ ?_
                                        · intro Jrv q m_rv hm_rv
                                          rw [Blocks.get_here]
                                          sym => fsteps_nogrp; ftactic => (
                                            c0_hcall hSet64
                                            refine ⟨h4, vs3, F3, array64 (hp - 2304#64) ext3 ⋆ R,
                                              hgl3, hInv4, by framecalc, ?_⟩
                                            intro m5; dsimp only; intro hInv_rv hm5
                                            have ⟨hgu_rv_len, hgu_rv_pre⟩ := gu_set64_upd hgl3
                                              (idx := 56#64) (val := q) (by decide) (by decide)
                                            let gu_rv := if (56#64 : BitVec 64).toNat < 63 then
                                              extSet64List vs3.glue_used 56 q else vs3.glue_used
                                            let vs_rv := { vs3 with glue_used := gu_rv }
                                            sym => fsteps_nogrp; ftactic =>
                                              exact ⟨vs_rv, hgu_rv_len, hfl03,
                                                ctx.hVsTrans hVs03
                                                  (ctx.hVsGu hgl3 hgu_rv_len hgu_rv_pre),
                                                hInv_rv, by framecalc⟩)
                                        · intro Jrv hJrv
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => framecalc
                                            · ftactic => framecalc)
                                    · ftactic => exact ⟨vs3, hgl3, hfl03, hVs03, hInv4,
                                        by rw [← ArrSet.congr_hdr (rfl : h3.CfgEq h4)]
                                           framecalc⟩)))
                        · intro Jd hJd
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                refine wp_join_state (ts := [i64]) (fun q => (q, ()))
                                  (fun _ m' => (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext2b ⋆
                                    ArrSet h3 switchModeArrs vs3 ⋆ F3 ⋆ R) m') ?_ ?_
                                · intro Jrc rc m3c hm3c
                                  clear hm3b
                                  rw [Blocks.get_here]
                                  sym => fsteps_nogrp; ftactic => (
                                    c0_hcall hIlog; intro d10 hd10_lo hd10_hi
                                    refine wp_join_state (ts := [i64]) (fun q => (q, ()))
                                      DeltaInv ?_ ?_
                                    · intro Jd2 q m' hm'
                                      rw [Blocks.get_here]
                                      exact hJd _ _ hm'
                                    · intro Jd2 hJd2
                                      exact ⟨fun _ => hJd2 _ _ ⟨ext2b, hm6_2b, by framecalc⟩,
                                        fun _ => hJd2 _ _ ⟨ext2b, hm6_2b, by framecalc⟩⟩)
                                · intro Jrc hJrc
                                  exact ⟨fun _ => hJrc _ _ (by framecalc),
                                    fun _ => hJrc _ _ (by framecalc)⟩)
                            · ftactic => exact ⟨ext2b, hm6_2b, by framecalc⟩))
                  · ftactic =>
                      exact hQ h3 ext2b vs3 F3 m3b
                        ⟨hm6_2b, h03_core, hfl03, hgl3⟩ (ctx.hOut hSw03 hVs03) hInv3'
                        (by framecalc))
          · intro Jsi hJsi
            clear hm3
            sym =>
              fsteps_nogrp
              · ftactic => (
                  rename_i m_e1 pk_e1 _hpk_eq hpk_e1 hm_e1
                  exact ⟨Or.inr rfl, pk_e1, ⟨hm6_2.cfg, hpk_e1.trans hm6_2.len⟩,
                    by framecalc⟩)
              · ftactic => (
                  rename_i m_e1 pk_e1 _hpk_eq hpk_e1 hm_e1
                  exact ⟨Or.inl rfl, pk_e1, ⟨hm6_2.cfg, hpk_e1.trans hm6_2.len⟩,
                    by framecalc⟩))))

private theorem kissat_switch_search_mode_to_focused
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop} {WSt : FullHdr → BitVec 64 → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec) (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} (hst : h.stable ≠ 0#64)
    (hm6 : M6Geom hp ext) (hok : SwitchModeOk h vs) (hInv : HInv hp h vs F)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F' : Mem 64 → Prop) (m' : Mem 64),
      SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ F' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_switch_search_mode_body (hp, ()) m Q X := by
  unfold Func.wp kissat_switch_search_mode_body
  let ModeJoinInv : BitVec 64 × BitVec 64 → Mem 64 → Prop := fun p m1 =>
    p.2 = 0#64 ∧ ∃ (h1 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals)
      (F1 : Mem 64 → Prop),
      CoreHdrEq h h1 ∧ PSw h h1 ∧ M6Geom hp ext1 ∧ vs1.flags = vs.flags ∧
      vs1.glue_used.length = 64 ∧ PVs vs vs1 ∧ HInv hp h1 vs1 F1 ∧
      (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h1 switchModeArrs vs1 ⋆ F1 ⋆ R) m1
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    ModeJoinInv ?_ ?_
  · intro Jm ⟨old_m, new_m⟩ m1 ⟨_, h1, ext1, vs1, F1, h01_core, hSw01, hm6_1,
      hfl1, hgl1, hVs01, hInv1, hm1⟩
    exact switchMode_after_jm ctx Γ hTo hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul Jm
      h1 ext1 vs1 F1 h01_core hSw01 hm6_1 hfl1 hgl1 hVs01 hInv1 hm1 hQ
  · intro Jm hJm
    rw [switchMode_mem_unfold] at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ h ext vs F m ⟨hm6, CoreHdrEq.refl h, rfl, hok.glue_used_len⟩
            (ctx.hOut (ctx.hSwRefl h) (ctx.hVsRefl vs hok.glue_used_len)) hInv
            (by rw [switchMode_mem_unfold]; exact hm)
      · ftactic => (
          let h1 := h.set_stable 0#64
          sym => fsteps_nogrp; ftactic => (
            c0_hcall hNlog; intro nl
            sym => fsteps_nogrp; ftactic => (
              c0_hcall hMul; intro p_mc
              sym => fsteps_nogrp; ftactic => (
                c0_hcall hTo; intro scaled
                let h2 := ((h1.set_mode_confl_lim (h.conflicts + scaled)).set_mode_saved_ticks
                  h.search_ticks).set_q_search_idx h.q_last
                let QsiInv : Mem 64 → Prop := fun m' => ∃ qss : BitVec 64,
                  let h_qss := h2.set_q_search_stamp qss
                  SwitchModeHdrMod h h_qss ∧
                  (Eq (h_qss.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                    ArrSet h_qss switchModeArrs vs ⋆ F ⋆ R) m'
                sym => fsteps_nogrp; ftactic => (
                  refine wp_join0 QsiInv ?_ ?_
                  · intro Jqs m_qs ⟨qss, hmod_qss, hm_qs⟩
                    rw [Blocks.get_here]
                    sym => fsteps_nogrp; ftactic =>
                      exact hJm (1#64, 0#64) _ ⟨rfl, h2.set_q_search_stamp qss, ext, vs, F,
                        CoreHdrEq.of_switchModeHdrMod hmod_qss, ctx.hSwMod hmod_qss, hm6, rfl,
                        hok.glue_used_len, ctx.hVsRefl vs hok.glue_used_len,
                        ctx.trans_mod hmod_qss hok.glue_used_len hInv, hm_qs⟩
                  · intro Jqs hJqs
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                          have hql_lt : h.q_last.toNat < h.cur_vars.toNat := by assumption
                          have hql_qs := Nat.lt_of_lt_of_le
                            (idx_mul4_lt hql_lt (Nat.le_refl _) hok.cur_vars_lt) hok.q_stamp_le
                          have hql_m4 := idx_mul4_m4 (Nat.lt_trans hql_lt hok.cur_vars_lt)
                          sym => fsteps_nogrp; ftactic => (
                            let qss_v := BitVec.setWidth 64 vs.q_stamp[(h.q_last * 4#64).toNat / 4]
                            exact ⟨qss_v, switchModeHdrMod_qsi scaled qss_v, by
                              rw [← ArrSet.congr_hdr (show h.CfgEq (h2.set_q_search_stamp qss_v)
                                from rfl), switchMode_mem_unfold]
                              framecalc⟩))
                      · ftactic =>
                          exact ⟨h.q_search_stamp, switchModeHdrMod_qsi scaled h.q_search_stamp, by
                            have hh2_qss : h2.set_q_search_stamp h.q_search_stamp = h2 := by
                              cases h; rfl
                            rw [← ArrSet.congr_hdr (show h.CfgEq (h2.set_q_search_stamp
                              h.q_search_stamp) from rfl), hh2_qss, switchMode_mem_unfold]
                            framecalc⟩)))))

private abbrev SwSt := BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)

private def SwModeJoinInv (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop) :
    BitVec 64 × BitVec 64 → Mem 64 → Prop := fun p m1 =>
  p.2 = 1#64 ∧ ∃ (h1 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals)
    (F1 : Mem 64 → Prop),
    CoreHdrEq h h1 ∧ PSw h h1 ∧ M6Geom hp ext1 ∧ vs1.flags = vs.flags ∧
    vs1.glue_used.length = 64 ∧ PVs vs vs1 ∧ HInv hp h1 vs1 F1 ∧
    (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 switchModeArrs vs1 ⋆ F1 ⋆ R) m1

private def SwDtInv (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop := fun _ m' =>
  (Eq ((h.set_stable 1#64).At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h switchModeArrs vs ⋆ F ⋆ R) m'

private def SwRpInv (h : FullHdr) (hp dt : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop := fun _ m' =>
  (Eq ((((h.set_stable 1#64).set_mode_tick_lim
    (h.search_ticks + dt)).set_mode_saved_ticks h.search_ticks).At hp) ⋆
    array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m'

private def SwWmInv (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (h1 : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop := fun _ m' =>
  ∃ (hl : BitVec 64) (ext1 : List (BitVec 64)) (h_w : FullHdr) (vs_w : ArrVals)
    (F_w : Mem 64 → Prop),
    CoreHdrEq h1 h_w ∧ PSw h1 h_w ∧ M6Geom hp ext1 ∧ vs_w.flags = vs.flags ∧
    vs_w.heap.length = vs.heap.length ∧ vs_w.pos.length = vs.pos.length ∧
    vs_w.score.length = vs.score.length ∧ vs_w.glue_used.length = 64 ∧ PVs vs vs_w ∧
    HInv hp h_w vs_w F_w ∧
    (Eq ((h_w.set_heap_len hl).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet (h_w.set_heap_len hl) switchModeArrs vs_w ⋆ F_w ⋆ R) m'

private def SwLoopInv (h_w : FullHdr) (hp : BitVec 64) (ext1 : List (BitVec 64))
    (vs_w : ArrVals) (F_w R : Mem 64 → Prop) : SwSt → Mem 64 → Prop := fun (v, hl, hp_l, ps_l) m' =>
  v.toNat ≤ h_w.cur_vars.toNat ∧ hp_l.length = vs_w.heap.length ∧
  ps_l.length = vs_w.pos.length ∧
  (Eq ((h_w.set_heap_len hl).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
    ArrSet (h_w.set_heap_len hl) switchModeArrs { vs_w with heap := hp_l, pos := ps_l } ⋆
    F_w ⋆ R) m'

private def SwPsInv (h h1 : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) : BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
  fun (v, ps_l) m' => v.toNat ≤ h.cur_vars.toNat ∧ ps_l.length = vs.pos.length ∧
    (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h switchModeArrs { vs with pos := ps_l } ⋆ F ⋆ R) m'

private def SwJoinVMem (h h1 : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ (hl' : BitVec 64) (hp' ps' : List (BitVec 32)),
    hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length ∧
    (Eq ((h1.set_heap_len hl').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h switchModeArrs { vs with heap := hp', pos := ps' } ⋆ F ⋆ R) m'

private theorem sw_jv_noop {h h1 : FullHdr} {hp hl : BitVec 64} {ext : List (BitVec 64)}
    {vs : ArrVals} {hp_l ps_l : List (BitVec 32)} {F R : Mem 64 → Prop} {m_r : Mem 64}
    (hhp_l : hp_l.length = vs.heap.length) (hps_l : ps_l.length = vs.pos.length)
    (hm_r : (Eq ((h1.set_heap_len hl).At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.heap hp_l ⋆
        array (t := i32) h.pos ps_l ⋆ array64 h.score vs.score ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆
        array (t := i32) h.glue_used vs.glue_used) ⋆ F ⋆ R) m_r) :
    SwJoinVMem h h1 hp ext vs F R m_r := by
  rw [← switchMode_mem_unfold h { vs with heap := hp_l, pos := ps_l }] at hm_r
  exact ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_r⟩

private def swDummyVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => 0#n
  | .float f => 0#f.width
  | .pair a b => (swDummyVal a, swDummyVal b)

private def swDummyTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (swDummyVal t, swDummyTup ts)

private def swCallRet : (bs : List Ty) → Tup Val bs
  | [Ty.bits 64] => (1#64, ())
  | bs => swDummyTup bs

private def swSkipToJnz (takeTrue : Bool) : Expr Val Cont [] → Expr Val Cont []
  | .let_ (ts := ts) _ k => swSkipToJnz takeTrue (k (swDummyTup ts))
  | .load t _ k => swSkipToJnz takeTrue (k (swDummyVal t))
  | .store _ _ k => swSkipToJnz takeTrue k
  | .jnz _ t e => if takeTrue then t else e
  | e => e

private def swAfterJm : Expr Val Cont [] → Expr Val Cont []
  | @Expr.group _ _ _ [ [Ty.bits 64, Ty.bits 64] ] _ k => k ((fun _ _ => False), ())
  | _ => .ret ()

private def swAfterGroup1 (J : Cont [i64]) : Expr Val Cont [] → Expr Val Cont []
  | .let_ (ts := ts) _ k => swAfterGroup1 J (k (swDummyTup ts))
  | .load t _ k => swAfterGroup1 J (k (swDummyVal t))
  | .store _ _ k => swAfterGroup1 J k
  | @Expr.group _ _ _ [ [Ty.bits 64] ] bodies _ => (bodies (J, ())).get .here (0#64, ())
  | e => e

private def swFeed4 (v0 v1 v2 v3 : BitVec 64) (Jwm : Cont [i64]) :
    Expr Val Cont [] → Expr Val Cont []
  | .let_ (ts := ts) _ k => swFeed4 v0 v1 v2 v3 Jwm (k (swDummyTup ts))
  | .store _ _ k => swFeed4 v0 v1 v2 v3 Jwm k
  | .load (.bits 64) _ k => swFeed4 v1 v2 v3 0#64 Jwm (k v0)
  | .load t _ k => swFeed4 v0 v1 v2 v3 Jwm (k (swDummyVal t))
  | .call _ (bs := bs) _ k => swFeed4 v0 v1 v2 v3 Jwm (k (swCallRet bs))
  | @Expr.group _ _ _ [ [Ty.bits 64] ] _ k => k (Jwm, ())
  | e => e

private def swRmTarget (hp cv fl ptr_hp ptr_ps : BitVec 64) (Jwm : Cont [i64]) :
    Expr Val Cont [] :=
  swSkipToJnz false
    (swFeed4 cv fl ptr_hp ptr_ps Jwm
      (swAfterGroup1 (fun _ _ => False)
        (swAfterGroup1 (fun _ _ => False)
          (swSkipToJnz false
            (swSkipToJnz true
              (swAfterJm (kissat_switch_search_mode_body Val Cont (hp, ()))))))))

private theorem sw_last_off_eq (x : BitVec 32) :
    BitVec.ofNat 64 (4 * x.toNat) = BitVec.setWidth 64 x * 4 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mul_comm]

private theorem sw_last_lt_of_hc {hl cv : BitVec 64} {hp_l : List (BitVec 32)}
    {hb1 : ((hl - 1#64) * 4#64).toNat / 4 < hp_l.length}
    {hb2 : (2 ^ 64 - 1 % 2 ^ 64 + hl.toNat) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < hp_l.length}
    (hc : (hp_l[(2 ^ 64 - 1 % 2 ^ 64 + hl.toNat) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hb2).toNat % 2 ^ 64 < cv.toNat) :
    (BitVec.setWidth 64 (hp_l[((hl - 1#64) * 4#64).toNat / 4]'hb1)).toNat < cv.toNat := by
  rw [BitVec.toNat_setWidth]
  simpa only [BitVec.toNat_mul, BitVec.toNat_sub,
    show (1#64 : BitVec 64).toNat = 1 % 2 ^ 64 from rfl,
    show (4#64 : BitVec 64).toNat = 4 % 2 ^ 64 from rfl] using hc

@[reducible] private def swRmSwapExpr (hp hpos hheap cv v : BitVec 64)
    (last_v p_v : BitVec 32) (Js : Cont []) : Expr Val Cont [] :=
  .group (fun _Js_2 => Blocks.cons (ts := []) (fun _p => .jump Js ()) Blocks.nil) fun Js_1 =>
    .let_ (op1 (.trunc 64 32) (.var v)) fun p =>
      .let_ (op2 (.ne i32) (.var last_v) (.var p.1)) fun p =>
        .jnz (.var p.1)
          (.let_ (op2 (.mul i64) (.var v) (.imm 4)) fun p =>
            .let_ (op2 (.add i64) (.var hpos) (.var p.1)) fun p =>
              .store (t := i32) (.imm 4294967295) (.var p.1)
                (.group
                  (fun _Js_2 => Blocks.cons (ts := []) (fun _p => .jump Js_1.1 ()) Blocks.nil)
                  fun Js_2 =>
                  .let_ (op1 (.zext 32 64) (.var last_v)) fun p =>
                    .let_ (op2 (.ult i64) (.var p.1) (.var cv)) fun p =>
                      .jnz (.var p.1)
                        (.let_ (op1 (.zext 32 64) (.var p_v)) fun p =>
                          .let_ (op2 (.mul i64) (.var p.1) (.imm 4)) fun p =>
                            .let_ (op2 (.add i64) (.var hheap) (.var p.1)) fun p =>
                              .store (t := i32) (.var last_v) (.var p.1)
                                (.let_ (op1 (.zext 32 64) (.var last_v)) fun p =>
                                  .let_ (op2 (.mul i64) (.var p.1) (.imm 4)) fun p =>
                                    .let_ (op2 (.add i64) (.var hpos) (.var p.1)) fun p =>
                                      .store (t := i32) (.var p_v) (.var p.1)
                                        (.call "kissat_bubble_up" (as := [i64, i32]) (bs := [])
                                          (Arg.var hp, Arg.var last_v, ()) fun _ =>
                                          .call "kissat_bubble_down" (as := [i64, i32]) (bs := [])
                                            (Arg.var hp, Arg.var last_v, ()) fun _ =>
                                            .jump Js_2.1 ())))
                        (.jump Js_2.1 ())))
          (.jump Js_1.1 ())

private theorem switchMode_rm_swap
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    {hp : BitVec 64} {Q : Post []} {X : XPost} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} {Js : Cont []}
    {v hl' : BitVec 64} {hp_l ps1 : List (BitVec 32)} {last_v p_v : BitVec 32}
    {m_j1 : Mem 64} (hok : SwitchModeOk h vs) (hc1 : h.CfgEq h1)
    (h1_cv : h1.cur_vars = h.cur_vars) (hInv1 : HInv hp h1 vs F)
    (hJs : ∀ m' : Mem 64, SwJoinVMem h h1 hp ext vs F R m' → Js () m')
    (hhp_l : hp_l.length = vs.heap.length) (hps1 : ps1.length = vs.pos.length)
    (hv_vs_ps : (v * 4#64).toNat / 4 < vs.pos.length) (hv_ps_m4 : (v * 4#64).toNat % 4 = 0)
    (hpv_hp : (BitVec.setWidth 64 p_v * 4#64).toNat / 4 < hp_l.length)
    (hm_j1 : (Eq ((h1.set_heap_len hl').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h switchModeArrs { vs with heap := hp_l, pos := ps1 } ⋆ F ⋆ R) m_j1) :
    wp Γ Q X (swRmSwapExpr hp h.pos h.heap h.cur_vars v last_v p_v Js) m_j1 := by
  unfold swRmSwapExpr
  let h_dec := h1.set_heap_len hl'
  refine wp_join0 (SwJoinVMem h h1 hp ext vs F R) ?_ ?_
  · intro Js_2 m_j2 h_j2
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact h_j2
  · intro Js_2 hJs_2
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hv_ps1 : (v * 4#64).toNat / 4 < ps1.length := hps1 ▸ hv_vs_ps
          rw [switchMode_mem_unfold] at hm_j1
          sym => fsteps_nogrp; ftactic => (
            rename_i _m_p2 ps2 _hps2_eq hps2_len hm_p2
            clear hm_j1 _hps2_eq
            dsimp only at hps2_len hm_p2
            have hps2 : ps2.length = vs.pos.length := hps2_len.trans hps1
            refine wp_join0 (SwJoinVMem h h1 hp ext vs F R) ?_ ?_
            · intro Js2 m_j2 h_j2
              rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic => exact h_j2
            · intro Js2 hJs2
              sym =>
                fsteps_nogrp
                · ftactic => (
                    rename_i _m_h2 hp_2 _hhp2_eq hhp2_len hm_h2
                    clear hm_p2 _hhp2_eq
                    have hhp_2 : hp_2.length = vs.heap.length := hhp2_len.trans hhp_l
                    have hlast_lt : (BitVec.setWidth 64 last_v).toNat < h.cur_vars.toNat := by
                      simpa only [BitVec.toNat_setWidth] using hc
                    have hlast_ps2 := Nat.lt_of_lt_of_le
                      (idx_mul4_lt hlast_lt (Nat.le_refl _) hok.cur_vars_lt) (hps2 ▸ hok.pos_le)
                    have hlast_m4 := idx_mul4_m4 (Nat.lt_trans hlast_lt hok.cur_vars_lt)
                    have hlast_off := sw_last_off_eq last_v
                    sym => fsteps_nogrp; ftactic => (
                      rename_i _m_p3 ps_3 _hps3_eq hps3_len hm_p3
                      clear hm_h2 _hps3_eq
                      have hps_3 : ps_3.length = vs.pos.length := hps3_len.trans hps2
                      let vs_23 : ArrVals := { vs with heap := hp_2, pos := ps_3 }
                      have hInv_23 : HInv hp h_dec vs_23 F := ctx.trans_hp_ps
                        (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h1) hl')
                        hhp_2 hps_3 hok.glue_used_len hInv1
                      have hm_h : (Eq (h_dec.At hp) ⋆ ArrSet h_dec switchModeArrs vs_23 ⋆ F ⋆
                          (array64 (hp - 2304#64) ext ⋆ R)) _m_p3 := by
                        rw [← ArrSet.congr_hdr (cfgEq_set_heap_len hc1 hl'), switchMode_mem_unfold]
                        framecalc
                      clear hm_p3
                      c0_hcall hHeapUp
                      refine ⟨h_dec, vs_23, F, array64 (hp - 2304#64) ext ⋆ R,
                        heapOk_of_switch (vs := vs) hok h1_cv hhp_2 hps_3, hInv_23, hm_h, ?_⟩
                      intro hp_u ps_u m_u hhp_u hps_u
                      dsimp only
                      intro hInv_u hm_u
                      c0_hcall hHeapDown
                      refine ⟨h_dec, { vs_23 with heap := hp_u, pos := ps_u }, F,
                        array64 (hp - 2304#64) ext ⋆ R,
                        heapOk_of_switch (vs := vs) hok h1_cv (hhp_u.trans hhp_2)
                          (hps_u.trans hps_3),
                        hInv_u, hm_u, ?_⟩
                      intro hp_d ps_d m_d hhp_d hps_d
                      dsimp only
                      intro _hInv_d hm_d
                      rw [← ArrSet.congr_hdr (cfgEq_set_heap_len hc1 hl')] at hm_d
                      sym => fsteps_nogrp; ftactic =>
                        exact ⟨hl', hp_d, ps_d, hhp_d.trans (hhp_u.trans hhp_2),
                          hps_d.trans (hps_u.trans hps_3), by framecalc⟩))
                · ftactic => (
                    refine ⟨hl', hp_l, ps2, hhp_l, hps2, ?_⟩
                    rw [switchMode_mem_unfold]; framecalc)))
      · ftactic => exact ⟨hl', hp_l, ps1, hhp_l, hps1, hm_j1⟩

private def SwRmLoopInv (h h1 : FullHdr) (hp : BitVec 64) (ext1 : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) : SwSt → Mem 64 → Prop := fun (v, hl, hp_l, ps_l) m' =>
  v.toNat ≤ h.cur_vars.toNat ∧ hp_l.length = vs.heap.length ∧
  ps_l.length = vs.pos.length ∧
  (Eq ((h1.set_heap_len hl).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
    ArrSet h switchModeArrs { vs with heap := hp_l, pos := ps_l } ⋆ F ⋆ R) m'

private theorem switchMode_stable_rm
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    {hp : BitVec 64} {Q : Post []} {X : XPost} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} {m_wm4 : Mem 64}
    {Jwm : Cont [i64]} (hm6 : M6Geom hp ext) (hok : SwitchModeOk h vs)
    (hc1 : h.CfgEq h1) (h1_cv : h1.cur_vars = h.cur_vars) (hInv1 : HInv hp h1 vs F)
    (hJwm : ∀ (st : BitVec 64) (m' : Mem 64),
      SwWmInv PSw PVs HInv h1 hp vs R st m' → Jwm (st, ()) m')
    (hm_wm4 : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h switchModeArrs vs ⋆ F ⋆ R) m_wm4) :
    wp Γ Q X (swRmTarget hp h.cur_vars h.flags h.heap h.pos Jwm) m_wm4 := by
  sym => fsteps_nogrp; ftactic => (
    refine wp_while_state (ts := [i64]) (fun st : SwSt => (st.1, ()))
      (fun st => h.cur_vars.toNat - st.1.toNat) (SwRmLoopInv h h1 hp ext vs F R) ?_ ?_
    · intro Lr hLr
      exact hLr (0#64, h1.heap_len, vs.heap, vs.pos) _ ⟨Nat.zero_le _, rfl, rfl, by
        rw [show h1.set_heap_len h1.heap_len = h1 from by cases h1; rfl]
        exact hm_wm4⟩
    · intro Lr ⟨v, hl, hp_l, ps_l⟩ m_r hr ih
      obtain ⟨hv_le, hhp_l, hps_l, hm_r⟩ := hr
      clear hm_wm4
      rw [Blocks.get_here]
      let h_cur := h1.set_heap_len hl
      have hv_u32 : v.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hv_le hok.cur_vars_lt
      sym =>
        fsteps_nogrp
        · ftactic => (
            have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
            have hv1_eq : (v + 1#64).toNat = v.toNat + 1 :=
              bv64_add1_toNat (by have := hok.cur_vars_lt; omega)
            have hv_fl := Nat.lt_of_lt_of_le
              (idx_mul4_lt hv_lt (Nat.le_refl _) hok.cur_vars_lt) hok.flags_le
            have hv_fl_m4 := idx_mul4_m4 (Nat.lt_trans hv_lt hok.cur_vars_lt)
            rw [switchMode_mem_unfold] at hm_r
            sym => fsteps_nogrp; ftactic => (
              refine wp_join0 (SwJoinVMem h h1 hp ext vs F R) ?_ ?_
              · intro Jnx m_nx ⟨hl', hp', ps', hhp', hps', hm_nx⟩
                rw [Blocks.get_here]
                exact ih (v + 1#64, hl', hp', ps') m_nx
                  (by dsimp only; rw [hv1_eq]; omega) ⟨by omega, hhp', hps', hm_nx⟩
              · intro Jnx hJnx
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hv_vs_ps : (v * 4#64).toNat / 4 < vs.pos.length :=
                        Nat.lt_of_lt_of_le (idx_mul4_lt hv_lt (Nat.le_refl _) hok.cur_vars_lt)
                          hok.pos_le
                      have hv_ps : (v * 4#64).toNat / 4 < ps_l.length := hps_l ▸ hv_vs_ps
                      have hv_ps_m4 : (v * 4#64).toNat % 4 = 0 :=
                        idx_mul4_m4 (Nat.lt_trans hv_lt hok.cur_vars_lt)
                      sym => fsteps_nogrp; ftactic => (
                        refine wp_join0 (SwJoinVMem h h1 hp ext vs F R) ?_ ?_
                        · intro Js m_j ⟨hl', hp', ps', hhp', hps', hm_j⟩
                          rw [Blocks.get_here]
                          sym => fsteps_nogrp; ftactic => exact ⟨hl', hp', ps', hhp', hps', hm_j⟩
                        · intro Js hJs
                          sym => fsteps_nogrp; ftactic => (
                            refine wp_join0 (SwJoinVMem h h1 hp ext vs F R) ?_ ?_
                            · intro Js1 m_el ⟨hl', hp', ps', hhp', hps', hm_el⟩
                              clear hm_r
                              rw [Blocks.get_here]
                              rw [switchMode_mem_unfold] at hm_el
                              have hv_ps' : (v * 4#64).toNat / 4 < ps'.length := hps' ▸ hv_vs_ps
                              sym => fsteps_nogrp; ftactic =>
                                exact ⟨hl', hp', ps'.set ((v * 4#64).toNat / 4) 0xFFFFFFFF#32, hhp',
                                  by rw [List.length_set]; exact hps', by
                                    rw [switchMode_mem_unfold]; framecalc⟩
                            · intro Js1 hJs1
                              rw [← switchMode_mem_unfold h { vs with heap := hp_l, pos := ps_l }]
                                at hm_r
                              sym =>
                                fsteps_nogrp
                                · ftactic => (
                                    let p_v := ps_l[(v * 4#64).toNat / 4]
                                    have hhl_pos : 0 < hl.toNat := by
                                      first
                                      | assumption
                                      | exact Nat.lt_of_le_of_lt (Nat.zero_le _) (by assumption)
                                    have hhl_le : hl.toNat ≤ h.cur_vars.toNat := by assumption
                                    have hpv_lt : (BitVec.setWidth 64 p_v).toNat < hl.toNat := by
                                      dsimp only [p_v]; rw [BitVec.toNat_setWidth]
                                      simpa [BitVec.toNat_mul] using hc
                                    have hpv_hp := Nat.lt_of_lt_of_le
                                      (idx_mul4_lt hpv_lt hhl_le hok.cur_vars_lt)
                                      (hhp_l ▸ hok.heap_le)
                                    have hpv_m4 := idx_mul4_m4 (Nat.lt_trans hpv_lt
                                      (Nat.lt_of_le_of_lt hhl_le hok.cur_vars_lt))
                                    rw [switchMode_mem_unfold] at hm_r
                                    dsimp only at hm_r ⊢
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => (
                                          have hhl1_lt : (hl - 1#64).toNat < h.cur_vars.toNat := by
                                            rw [sub_one_toNat hhl_pos]; omega
                                          have hhl1_hp := Nat.lt_of_lt_of_le
                                            (idx_mul4_lt hhl1_lt (Nat.le_refl _) hok.cur_vars_lt)
                                            (hhp_l ▸ hok.heap_le)
                                          have hhl1_m4 := idx_mul4_m4
                                            (Nat.lt_trans hhl1_lt hok.cur_vars_lt)
                                          sym => fsteps_nogrp; ftactic => (
                                            clear hm_r
                                            rename_i _m_dec hm_r
                                            let hl' := hl - 1#64
                                            let last_v := hp_l[((hl - 1#64) * 4#64).toNat / 4]
                                            let h_dec := h1.set_heap_len hl'
                                            rw [show (h1.set_heap_len hl).set_heap_len hl' = h_dec
                                              from by cases h1; rfl] at hm_r
                                            refine wp_join0 (fun m' => ∃ ps1,
                                              ps1.length = vs.pos.length ∧
                                              (Eq (h_dec.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                                                ArrSet h switchModeArrs
                                                  { vs with heap := hp_l, pos := ps1 } ⋆ F ⋆ R) m')
                                              ?_ ?_
                                            · intro Js_1 m_j1 ⟨ps1, hps1, hm_j1⟩
                                              clear hm_r
                                              rw [Blocks.get_here]
                                              exact switchMode_rm_swap ctx Γ hHeapUp hHeapDown
                                                hok hc1 h1_cv hInv1 hJs (last_v := last_v)
                                                (p_v := p_v) hhp_l hps1 hv_vs_ps hv_ps_m4
                                                hpv_hp hm_j1
                                            · intro Js_1 hJs_1
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => (
                                                    have hlast_lt :
                                                        (BitVec.setWidth 64 last_v).toNat <
                                                          h.cur_vars.toNat :=
                                                      sw_last_lt_of_hc hc
                                                    have hlast_ps := Nat.lt_of_lt_of_le
                                                      (idx_mul4_lt hlast_lt (Nat.le_refl _)
                                                        hok.cur_vars_lt) (hps_l ▸ hok.pos_le)
                                                    have hlast_m4 := idx_mul4_m4
                                                      (Nat.lt_trans hlast_lt hok.cur_vars_lt)
                                                    have hlast_off := sw_last_off_eq last_v
                                                    dsimp only [last_v] at hlast_ps hlast_m4
                                                    dsimp only [last_v] at hlast_off
                                                    sym => fsteps_nogrp; ftactic => (
                                                      rename_i _m_s ps_s _hps_eq hps_len hm_s
                                                      clear hm_r _hps_eq
                                                      exact ⟨ps_s, hps_len.trans hps_l, by
                                                        rw [switchMode_mem_unfold]; framecalc⟩))
                                                · ftactic =>
                                                    exact ⟨ps_l, hps_l, by
                                                      rw [switchMode_mem_unfold]; framecalc⟩))
                                      · ftactic => exact sw_jv_noop hhp_l hps_l hm_r)
                                · ftactic => exact ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_r⟩
                                · ftactic => exact ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_r⟩
                                · ftactic => exact ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_r⟩)))
                  · ftactic => exact sw_jv_noop hhp_l hps_l hm_r))
        · ftactic => (
            have vs_hlp : HInv hp h1 { vs with heap := hp_l, pos := ps_l } F :=
              ctx.trans_hp_ps (switchModeHdrMod_refl h1) hhp_l hps_l hok.glue_used_len hInv1
            rw [ArrSet.congr_hdr (cfgEq_set_heap_len hc1 hl)] at hm_r
            exact ⟨hl, ext, h1, { vs with heap := hp_l, pos := ps_l }, F, CoreHdrEq.refl h1,
              ctx.hSwRefl h1, hm6, rfl, hhp_l, hps_l, rfl, hok.glue_used_len,
              ctx.hVsHeap hok.glue_used_len hhp_l hps_l, vs_hlp, hm_r⟩))

private theorem kissat_switch_search_mode_to_stable
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop} {WSt : FullHdr → BitVec 64 → Prop}
    {WWm : List (BitVec 64) → BitVec 64 → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" (swWm4GetSpecGen WWm HInv))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (swWm4SetSpecWith PSw PVs HInv))
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    (hHeapPush : Γ.Has "kissat_push_heap" (swPushHeapSpecWith HInv))
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} (hst : h.stable = 0#64)
    (hm6 : M6Geom hp ext) (hok : SwitchModeOk h vs) (hInv : HInv hp h vs F)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F' : Mem 64 → Prop) (m' : Mem 64),
      SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ F' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_switch_search_mode_body (hp, ()) m Q X := by
  unfold Func.wp kissat_switch_search_mode_body
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (SwModeJoinInv PSw PVs HInv h hp vs R) ?_ ?_
  · intro Jm ⟨old_m, new_m⟩ m1 ⟨_, h1, ext1, vs1, F1, h01_core, hSw01, hm6_1,
      hfl1, hgl1, hVs01, hInv1, hm1⟩
    exact switchMode_after_jm ctx Γ hTo hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul Jm
      h1 ext1 vs1 F1 h01_core hSw01 hm6_1 hfl1 hgl1 hVs01 hInv1 hm1 hQ
  · intro Jm hJm
    sym =>
      fsteps_nogrp
      · ftactic => (
          exact hQ h ext vs F m ⟨hm6, CoreHdrEq.refl h, rfl, hok.glue_used_len⟩
            (ctx.hOut (ctx.hSwRefl h) (ctx.hVsRefl vs hok.glue_used_len)) hInv hm)
      · ftactic => (
          clear hm
          sym => fsteps_nogrp; ftactic => (
          refine wp_join_state (ts := [i64]) (fun d : BitVec 64 => (d, ()))
            (SwDtInv h hp ext vs F R) ?_ ?_
          · intro Jdt dt m_dt hm_dt
            dsimp only [SwDtInv] at hm_dt; rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => (
              refine wp_join_state (ts := [i64]) (fun rp : BitVec 64 => (rp, ()))
                (SwRpInv h hp dt ext vs F R) ?_ ?_
              · intro Jrp rp m_rp hm_rp
                dsimp only [SwRpInv] at hm_rp; rw [Blocks.get_here]
                obtain ⟨h1, hh1_eq⟩ : ∃ h1 : FullHdr,
                    h1 = ((((((h.set_stable 1#64).set_mode_tick_lim
                      (h.search_ticks + dt)).set_mode_saved_ticks h.search_ticks).set_rel_wait
                        rp).set_rel_u 1#64).set_rel_v 1#64).set_rel_trigger 0#64 := ⟨_, rfl⟩
                have hmod1 : SwitchModeHdrMod h h1 := hh1_eq ▸ switchModeHdrMod_stable1 dt rp
                have h01_core : CoreHdrEq h h1 := CoreHdrEq.of_switchModeHdrMod hmod1
                have hc1 : h.CfgEq h1 := h01_core.cfg
                have h1_cv : h1.cur_vars = h.cur_vars := h01_core.cur_vars
                have hInv1 : HInv hp h1 vs F := ctx.trans_mod hmod1 hok.glue_used_len hInv
                rw [ArrSet.congr_hdr hc1] at hm_rp
                sym => fsteps_nogrp; ftactic => (
                  clear hm_rp hm_dt
                  c0_hcall hWm4Get
                  refine ⟨h1, ext, vs, F, R, hm6, hInv1, by framecalc, ?_⟩
                  intro wm4 hwm4 hm_wm4
                  sym => fsteps_nogrp; ftactic => (
                    refine wp_join_state (ts := [i64]) (fun v => (v, ()))
                      (SwWmInv PSw PVs HInv h1 hp vs R) ?_ ?_
                    · intro Jwm _v_wm m_wm hwm
                      obtain ⟨hl_w, ext1, h_w, vs_w, F_w, h1w_core, hSw1w, hm6_w,
                        hfl_w, hhp_w, hps_w, hsc_w, hgl_w, hVs_w, hInv_w, hm_w⟩ := hwm
                      have h0w_core : CoreHdrEq h h_w := h01_core.trans h1w_core
                      have hSw0w : PSw h h_w := ctx.hSwTrans (ctx.hSwMod hmod1) hSw1w
                      have hw_cv : h_w.cur_vars = h.cur_vars := h0w_core.cur_vars
                      have hwc : h.CfgEq h_w := h0w_core.cfg
                      clear hm_wm4
                      rw [Blocks.get_here]
                      sym => fsteps_nogrp; ftactic => (
                        refine wp_while_state (ts := [i64]) (fun st : SwSt => (st.1, ()))
                          (fun st => h.cur_vars.toNat - st.1.toNat)
                          (SwLoopInv h_w hp ext1 vs_w F_w R) ?_ ?_
                        · intro Lp hLp
                          exact hLp (0#64, hl_w, vs_w.heap, vs_w.pos) m_wm
                            ⟨Nat.zero_le _, rfl, rfl, hm_w⟩
                        · intro Lp ⟨v, hl, hp_l, ps_l⟩ m_lp hlp ih
                          obtain ⟨hv_le, hhp_l, hps_l, hm_lp⟩ := hlp
                          rw [Blocks.get_here]
                          let h_cur := h_w.set_heap_len hl
                          have hcur_cv : h_cur.cur_vars = h.cur_vars := hw_cv
                          have hc_cur : h.CfgEq h_cur := hwc
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                have hv_lt : v.toNat < h.cur_vars.toNat := by
                                  first
                                  | assumption
                                  | (rw [← hw_cv]; assumption)
                                  | (rw [← hcur_cv]; assumption)
                                have hv_fl := Nat.lt_of_lt_of_le
                                  (idx_mul4_lt hv_lt (Nat.le_refl _) hok.cur_vars_lt)
                                  (hfl_w ▸ hok.flags_le)
                                have hv_fl_m4 := idx_mul4_m4 (Nat.lt_trans hv_lt hok.cur_vars_lt)
                                have hv1_eq : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat
                                  (by have := hok.cur_vars_lt; omega)
                                have hv_u32 : v.toNat < 2 ^ 32 := Nat.lt_trans hv_lt hok.cur_vars_lt
                                let vs_cur := { vs_w with heap := hp_l, pos := ps_l }
                                refine wp_join0 (fun m' => ∃ hl' hp' ps',
                                  hp'.length = vs_w.heap.length ∧ ps'.length = vs_w.pos.length ∧
                                  (Eq ((h_w.set_heap_len hl').At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                                    ArrSet (h_w.set_heap_len hl') switchModeArrs
                                      { vs_w with heap := hp', pos := ps' } ⋆ F_w ⋆ R) m') ?_ ?_
                                · intro Js m_next ⟨hl', hp', ps', hhp', hps', hm_next⟩
                                  rw [Blocks.get_here]
                                  exact ih (v + 1#64, hl', hp', ps') m_next
                                    (by dsimp only; rw [hv1_eq]; omega)
                                    ⟨by rw [hw_cv]; exact by omega, hhp', hps', hm_next⟩
                                · intro Js hJs
                                  rw [ArrSet.congr_hdr hc_cur.symm, switchMode_mem_unfold] at hm_lp
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => (
                                        rw [← switchMode_mem_unfold, ArrSet.congr_hdr hc_cur]
                                          at hm_lp
                                        have hok_p : HeapOk h_cur hp_l ps_l vs_w.score :=
                                          { cur_vars_lt := hcur_cv ▸ hok.cur_vars_lt
                                            hp_len := by
                                              rw [hcur_cv, hhp_l, hhp_w]; exact hok.heap_le
                                            ps_len := by
                                              rw [hcur_cv, hps_l, hps_w]; exact hok.pos_le
                                            sc_len := by rw [hcur_cv, hsc_w]; exact hok.score_le }
                                        have hInv_cur : HInv hp h_cur vs_cur F_w := ctx.trans_hp_ps
                                          (switchModeHdrMod_set_heap_len
                                            (switchModeHdrMod_refl h_w) hl)
                                          hhp_l hps_l hgl_w hInv_w
                                        c0_hcall hHeapPush
                                        refine ⟨h_cur, vs_cur, F_w, array64 (hp - 2304#64) ext1 ⋆ R,
                                          hok_p, hInv_cur, by framecalc, ?_⟩
                                        intro hl' hp' ps' m_hp hhp' hps'
                                        dsimp only
                                        intro _hInv_hp hm_hp
                                        dsimp only [h_cur] at hm_hp
                                        rw [set_heap_len_idem] at hm_hp
                                        sym => fsteps_nogrp; ftactic =>
                                          exact ⟨hl', hp', ps', hhp'.trans hhp_l,
                                            hps'.trans hps_l, by framecalc⟩)
                                    · ftactic => (
                                        rw [← switchMode_mem_unfold, ArrSet.congr_hdr hc_cur]
                                          at hm_lp
                                        exact ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_lp⟩))
                            · ftactic => (
                                have hfin_mod := switchModeHdrMod_set_heap_len
                                  (switchModeHdrMod_refl h_w) hl
                                have hInv_fin : HInv hp h_cur
                                    { vs_w with heap := hp_l, pos := ps_l } F_w :=
                                  ctx.trans_hp_ps
                                    (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h_w) hl)
                                    hhp_l hps_l hgl_w hInv_w
                                sym => fsteps_nogrp; ftactic =>
                                  exact hJm (0#64, 1#64) _ ⟨rfl, h_cur, ext1,
                                    { vs_w with heap := hp_l, pos := ps_l }, F_w,
                                    h0w_core.trans (CoreHdrEq.set_heap_len h_w hl),
                                    ctx.hSwTrans hSw0w (ctx.hSwMod hfin_mod), hm6_w, hfl_w,
                                    hgl_w, ctx.hVsTrans hVs_w
                                      (ctx.hVsHeap hgl_w hhp_l hps_l),
                                    hInv_fin, hm_lp⟩))
                    · intro Jwm hJwm
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            sym => fsteps_nogrp; ftactic => (
                              refine wp_while_state (ts := [i64]) (fun st => (st.1, ()))
                                (fun st => h.cur_vars.toNat - st.1.toNat)
                                (SwPsInv h h1 hp ext vs F R) ?_ ?_
                              · intro Lz hLz
                                rw [ArrSet.congr_hdr hc1.symm] at hm_wm4
                                exact hLz (0#64, vs.pos) _ ⟨Nat.zero_le _, rfl, hm_wm4⟩
                              · intro Lz ⟨v, ps_l⟩ m_z hps ih
                                obtain ⟨hv_le, hps_l, hm_z⟩ := hps
                                clear hm_wm4
                                rw [Blocks.get_here]
                                rw [switchMode_mem_unfold] at hm_z
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => (
                                      have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                                      have hv_bd := switchMode_wm0_step hv_lt hps_l hok
                                      have hv1_eq : (v + 1#64).toNat = v.toNat + 1 :=
                                        bv64_add1_toNat (by have := hok.cur_vars_lt; omega)
                                      sym => fsteps_nogrp; ftactic =>
                                        exact ih (v + 1#64, ps_l.set ((v * 4#64).toNat / 4)
                                          0xFFFFFFFF#32) _ (by dsimp only; rw [hv1_eq]; omega)
                                          ⟨by omega, by rw [List.length_set]; exact hps_l, by
                                            rw [switchMode_mem_unfold]; framecalc⟩)
                                  · ftactic => (
                                      let h1_0 := h1.set_heap_len 0#64
                                      let vs_ps := { vs with pos := ps_l }
                                      have hInv_ps : HInv hp h1_0 vs_ps F :=
                                        ctx.trans_hp_ps
                                          (switchModeHdrMod_set_heap_len
                                            (switchModeHdrMod_refl h1) 0#64)
                                          rfl hps_l hok.glue_used_len hInv1
                                      have hSw10 : PSw h1 h1_0 := ctx.hSwMod
                                        (switchModeHdrMod_set_heap_len
                                          (switchModeHdrMod_refl h1) 0#64)
                                      sym => fsteps_nogrp; ftactic => (
                                        c0_hcall hWm4Set
                                        refine ⟨h1_0, ext, vs_ps, F, R, hm6, hok.glue_used_len,
                                          hInv_ps, by
                                          rw [← ArrSet.congr_hdr (show h.CfgEq h1_0 from hc1),
                                            switchMode_mem_unfold]
                                          clear hm_z; framecalc, ?_⟩
                                        intro h_w ext' vs_w F_w m_s h_w_core hSw_w hm6_w _hext
                                          hgl_w hhp_w hps_w hsc_w _hqs_w hfl_w hVs_w hInv_w hm_s
                                        have hhl_self : h_w.set_heap_len h_w.heap_len = h_w := by
                                          cases h_w; rfl
                                        sym => fsteps_nogrp; ftactic =>
                                          exact ⟨h_w.heap_len, ext', h_w, vs_w, F_w,
                                            (CoreHdrEq.set_heap_len h1 0#64).trans h_w_core,
                                            ctx.hSwTrans hSw10 hSw_w, hm6_w, hfl_w,
                                            hhp_w, hps_w.trans hps_l, hsc_w, hgl_w,
                                            ctx.hVsTrans (ctx.hVsHeap hok.glue_used_len rfl hps_l)
                                              hVs_w,
                                            hInv_w, by rw [hhl_self]; exact hm_s⟩))))
                        · ftactic => (
                            rw [ArrSet.congr_hdr hc1.symm] at hm_wm4
                            exact switchMode_stable_rm ctx Γ hHeapUp hHeapDown hm6 hok hc1 h1_cv
                              hInv1 hJwm hm_wm4)))
              · intro Jrp hJrp
                clear hm_dt
                sym =>
                  fsteps_nogrp
                  · ftactic => (unfold SwRpInv; framecalc)
                  · ftactic => (unfold SwRpInv; framecalc)
                  · ftactic => (unfold SwRpInv; framecalc))
          · intro Jdt hJdt
            sym =>
              fsteps_nogrp
              · ftactic => (unfold SwDtInv; framecalc)
              · ftactic => (unfold SwDtInv; framecalc)))

/-- Framed soundness proof of `kissat_switch_search_mode` parameterized over `WWm`/`W2a`/`WSt`. -/
public theorem kissat_switch_search_mode_wp_framedGen
    (WWm : List (BitVec 64) → BitVec 64 → Prop)
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop) (WSt : FullHdr → BitVec 64 → Prop)
    (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hTrans : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
      SwitchModeHdrMod h h' → vs'.flags = vs.flags →
      vs'.heap.length = vs.heap.length → vs'.pos.length = vs.pos.length →
      vs'.score.length = vs.score.length → vs'.q_stamp.length = vs.q_stamp.length →
      vs'.glue_used.length = 64 → (∀ a, a ∉ switchModeArrs → vs' a = vs a) →
      HInv hp h vs F → HInv hp h' vs' F)
    (hSwRefl : ∀ h, PSw h h) (hSwTrans : ∀ {a b c}, PSw a b → PSw b c → PSw a c)
    (hSwMod : ∀ {h h'}, SwitchModeHdrMod h h' → PSw h h')
    (hVsRefl : ∀ vs, vs.glue_used.length = 64 → PVs vs vs)
    (hVsTrans : ∀ {a b c}, PVs a b → PVs b c → PVs a c)
    (hVsGu : ∀ {vs gu}, vs.glue_used.length = 64 → gu.length = 64 →
      GuPrefixPres vs.glue_used gu → PVs vs { vs with glue_used := gu })
    (hVsHeap : ∀ {vs hp ps}, vs.glue_used.length = 64 → hp.length = vs.heap.length →
      ps.length = vs.pos.length → PVs vs { vs with heap := hp, pos := ps })
    (hOut : ∀ {h h' vs vs'}, PSw h h' → PVs vs vs' → POut h vs h' vs')
    (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" (swWm4GetSpecGen WWm HInv))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (swWm4SetSpecWith PSw PVs HInv))
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    (hHeapPush : Γ.Has "kissat_push_heap" (swPushHeapSpecWith HInv))
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec) :
    ∀ xs m Q X, switchModeSpecWith POut HInv xs m Q X →
      Func.wp Γ kissat_switch_search_mode_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, hok, hInv, hm, hQ⟩
  let ctx : SwCtx PSw PVs POut HInv :=
    ⟨@hTrans, hSwRefl, @hSwTrans, @hSwMod, hVsRefl, @hVsTrans, @hVsGu, @hVsHeap, @hOut⟩
  by_cases hst : h.stable = 0#64
  · exact kissat_switch_search_mode_to_stable ctx Γ hWm4Get hWm4Set hHeapUp hHeapDown hHeapPush
      hTo hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul hst hm6 hok hInv hm hQ
  · exact kissat_switch_search_mode_to_focused ctx Γ hNlog hTo hEmaSwap hDrInit hIlog hGet64
      hSet64 hLog hMul hst hm6 hok hInv hm hQ

/-- Framed soundness proof of `kissat_switch_search_mode` against `switchModeSpecWith`. -/
public theorem kissat_switch_search_mode_wp_framed
    (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hTrans : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
      SwitchModeHdrMod h h' → vs'.flags = vs.flags →
      vs'.heap.length = vs.heap.length → vs'.pos.length = vs.pos.length →
      vs'.score.length = vs.score.length → vs'.q_stamp.length = vs.q_stamp.length →
      vs'.glue_used.length = 64 → (∀ a, a ∉ switchModeArrs → vs' a = vs a) →
      HInv hp h vs F → HInv hp h' vs' F)
    (hSwRefl : ∀ h, PSw h h) (hSwTrans : ∀ {a b c}, PSw a b → PSw b c → PSw a c)
    (hSwMod : ∀ {h h'}, SwitchModeHdrMod h h' → PSw h h')
    (hVsRefl : ∀ vs, vs.glue_used.length = 64 → PVs vs vs)
    (hVsTrans : ∀ {a b c}, PVs a b → PVs b c → PVs a c)
    (hVsGu : ∀ {vs gu}, vs.glue_used.length = 64 → gu.length = 64 →
      GuPrefixPres vs.glue_used gu → PVs vs { vs with glue_used := gu })
    (hVsHeap : ∀ {vs hp ps}, vs.glue_used.length = 64 → hp.length = vs.heap.length →
      ps.length = vs.pos.length → PVs vs { vs with heap := hp, pos := ps })
    (hOut : ∀ {h h' vs vs'}, PSw h h' → PVs vs vs' → POut h vs h' vs')
    (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" (swWm4GetSpecWith HInv))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (swWm4SetSpecWith PSw PVs HInv))
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    (hHeapPush : Γ.Has "kissat_push_heap" (swPushHeapSpecWith HInv))
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecWith PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecWith HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec) :
    ∀ xs m Q X, switchModeSpecWith POut HInv xs m Q X →
      Func.wp Γ kissat_switch_search_mode_body xs m Q X :=
  kissat_switch_search_mode_wp_framedGen (fun ext r => r = wm4Read ext) M6ExtW2aPres
    (fun h' nm => h'.stable = if nm ≠ 0#64 then 1#64 else 0#64) PSw PVs POut HInv @hTrans
    hSwRefl @hSwTrans @hSwMod hVsRefl @hVsTrans @hVsGu @hVsHeap @hOut Γ
    hWm4Get hWm4Set hHeapUp hHeapDown hHeapPush hNlog hTo hEmaSwap hDrInit
    hIlog hGet64 hSet64 hLog hMul

/-- Soundness proof of `kissat_switch_search_mode` against `switchModeSpec`. -/
public theorem kissat_switch_search_mode_wp (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hWm4Set : Γ.Has "kissat_set_watermark4" setWatermark4Spec)
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hHeapDown : Γ.Has "kissat_bubble_down" bubbleDownSpec)
    (hHeapPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" swapAveragesSpec)
    (hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec)
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec)
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec) :
    ∀ xs m Q X, switchModeSpec xs m Q X →
      Func.wp Γ kissat_switch_search_mode_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hok, hm, hQ⟩
  refine kissat_switch_search_mode_wp_framed
    SwitchModeHdrMod SwitchVsEq (fun h vs h' vs' => SwitchModeHdrMod h h' ∧ SwitchVsEq vs vs')
    (fun _ _ _ F => F = emp)
    (fun _ _ _ _ _ _ _ _ rfl => rfl)
    switchModeHdrMod_refl (fun a b => SwitchModeHdrMod.trans a b) id
    (fun _ hgl => SwitchVsEq.refl hgl) (fun a b => SwitchVsEq.trans a b)
    (fun hgl hlen hpre => ⟨rfl, rfl, rfl, rfl, rfl, hlen, hpre,
      fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl⟩)
    (fun hgl hhp hps => ⟨hhp, hps, rfl, rfl, rfl, hgl, guPres_refl _,
      fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl⟩)
    (fun a b => ⟨a, b⟩)
    Γ (swWm4Get_of_small hWm4Get) (swWm4Set_of_small hWm4Set) (swHeapUp_of_small hHeapUp)
    (swHeapDown_of_small hHeapDown) (swPushHeap_of_small hHeapPush) hNlog hTo
    (swEmaSwap_of_small hEmaSwap) (swDrInit_of_small hDrInit) hIlog
    (swGet64_of_small hGet64) (swSet64_of_small hSet64) hLog hMul
    (hp, ()) m Q X ⟨h, ext, vs, emp, R, hm6, hok, rfl, by framecalc, ?_⟩
  intro h' ext' vs' F' m' hflex ⟨hmod, hvs⟩ rfl hm'
  exact hQ h' ext' vs' m' ⟨hflex.m6, switchModeHdrMod_to_post hmod, hvs.2.2.2.2.2.2.1,
    hvs.2.2.2.2.2.1, hvs.1, hvs.2.1, ⟨hvs.2.2.1, hvs.2.2.2.1, hvs.2.2.2.2.1⟩,
    hvs.2.2.2.2.2.2.2⟩ (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Restart
