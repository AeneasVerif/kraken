/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_workspace
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_deactivate_variable
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_fresh_variable
import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_classify
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Shims for `Kissat.Src.Internal` Tail (`Proof.Internal.Shim`)

Bridges legacy `FullMem` / `FullM6HdrMem` contracts in `Proof.Internal.Spec` to canonical
FrameCalc proofs `Proofs.Internal.kissat_*_wp_gen` and `kissat_init_state_wp`, retiring
`Proof/Internal/Wp2.lean` and `Proof/Internal/Wp3.lean` (`0` C0 steppers).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Internal.Shim

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec (FullHdr FullHdrCfg KissatDimacs)
open LeanQbe.T.Examples.Kissat.Spec.Internal (deactivateMem)
open LeanQbe.T.Examples.Kissat.Src (fullM6ExtWords fullM6ExtBytes fullM6HdrTotalBytes)
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Internal.Spec (fullUpdateClassifyFidSpec
  fullInitFreshVarSpec fullSetInactiveSpec fullCalcExtCapM5Spec fullCalcScrCapM5Spec
  fullM6MemInitExactSpec)
open LeanQbe.T.Examples.Kissat.Proofs.Internal (IfvArrs ifvMem IfvCompat IfvPushCall DeactCompat
  DeactHeapCall DeactDownCall kissat_classify_wp_gen kissat_init_fresh_variable_wp_gen
  kissat_deactivate_variable_wp_gen kissat_init_state_impl_wp_gen kissat_init_state_wp_gen
  kissat_init_workspace_wp_gen)

/-! ## 1. `kissat_classify_shim` -/

private def ClsState (c : FullCfg) (s₀ : FullState) (R₀ : Mem 64 → Prop)
    (hp : BitVec 64) (hd : FullHdr) (ext₀ ext : List (BitVec 64))
    (R' : Mem 64 → Prop) : Prop :=
  ∃ (s : FullState),
    hp = c.hdr ∧ M6HdrExtOk ext ∧ s.core = s₀.core ∧ s.LengthsOk c ∧
    M6HdrScratchPres s₀ s ∧
    (M6HdrExtInitOk ext₀ → M6HdrExtInitOk ext ∧ M6ExtW2bPres ext₀ ext) ∧
    hd = toFullHdr c s ∧ R' = (FullArrs c s ⋆ R₀)

private theorem cls_m6Mem_eq {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆ (FullArrs c s ⋆ R)) =
      (FullM6HdrMem c ext s ⋆ R) := by
  rw [← fullM6HdrMem_hdr_ext c ext s R]

private theorem scratchPres_trans {s₀ s₁ s₂ : FullState}
    (h₀₁ : M6HdrScratchPres s₀ s₁) (h₁₂ : M6HdrScratchPres s₁ s₂) :
    M6HdrScratchPres s₀ s₂ := by
  rcases h₀₁ with ⟨⟨⟨hl1, he1⟩, hw1a, hw2a, htm1, hsb1, ha1, hr1, hss1⟩, hd1, hdl1⟩
  rcases h₁₂ with ⟨⟨⟨hl2, he2⟩, hw1b, hw2b, htm2, hsb2, ha2, hr2, hss2⟩, hd2, hdl2⟩
  exact ⟨⟨⟨hl2.trans hl1, he2.trans he1⟩, hw1b.trans hw1a, hw2b.trans hw2a,
    htm2.trans htm1, hsb2.trans hsb1, ha2.trans ha1, hr2.trans hr1, hss2.trans hss1⟩,
    hd2.trans hd1, hdl2.trans hdl1⟩

theorem kissat_classify_shim (Γ : Env)
    (hGet : ∀ a m Q X, m6HdrW2aSpec [] [i64] a m Q X →
      Γ "kissat_get_watermark4" [i64] [i64] a m Q X)
    (hSet : ∀ a m Q X, m6HdrW2aSpec [i64] [] a m Q X →
      Γ "kissat_set_watermark4" [i64, i64] [] a m Q X) :
    ∀ a m Q X, fullUpdateClassifyFidSpec a m Q X →
      Func.wp Γ kissat_classify_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hsp
  obtain ⟨c, ext₀, s₀, R₀, rfl, hcfg, hext₀, hlen₀, hm, hQ⟩ := m6HdrW2aSpec_elim hsp
  let Pre : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop :=
    fun hp' hd ext R' => hp' = c.hdr ∧ ext = ext₀ ∧ hd = toFullHdr c s₀ ∧ R' = (FullArrs c s₀ ⋆ R₀)
  let Mid : BitVec 64 → FullHdr → FullHdr → BitVec 64 → List (BitVec 64) → List (BitVec 64) →
      (Mem 64 → Prop) → (Mem 64 → Prop) → Prop :=
    fun hp' _ hd1 _ ext0 ext1 _ R1 => ClsState c s₀ R₀ hp' hd1 ext0 ext1 R1
  let Done : BitVec 64 → FullHdr → FullHdr → List (BitVec 64) → List (BitVec 64) →
      (Mem 64 → Prop) → (Mem 64 → Prop) → Prop :=
    fun hp' _ hd2 ext0 ext2 _ R2 => ClsState c s₀ R₀ hp' hd2 ext0 ext2 R2
  refine kissat_classify_wp_gen Γ (Pre := Pre) (Mid := Mid) (Done := Done)
    ?_ ?_ ⟨rfl, rfl, rfl, rfl⟩ ((congrFun cls_m6Mem_eq m).mpr hm) ?_
  · rintro _ _ _ _ m' Q' X' ⟨rfl, rfl, rfl, rfl⟩ hm' hk
    refine hGet (c.hdr, ()) m' Q' X' (m6HdrW2aSpec_of rfl hcfg hext₀ hlen₀
      ((congrFun cls_m6Mem_eq m').mp hm') ?_)
    rintro ⟨w0, ⟨⟩⟩ ext1 s1 m1 hcore1 hlen1 hpr1 hext1 himpl1 hm1
    exact hk w0 (toFullHdr c s1) ext1 (FullArrs c s1 ⋆ R₀) m1
      ⟨s1, rfl, hext1, hcore1, hlen1, hpr1, himpl1, rfl, rfl⟩
      ((congrFun cls_m6Mem_eq m1).mpr hm1)
  · rintro _ _ _ w0 _ ext1 _ _ val m1 Q' X'
      ⟨s1, rfl, hext1, hcore1, hlen1, hpr1, himpl1, rfl, rfl⟩ _ hm1 hk
    refine hSet (c.hdr, val, ()) m1 Q' X' (m6HdrW2aSpec_of rfl hcfg hext1 hlen1
      ((congrFun cls_m6Mem_eq m1).mp hm1) ?_)
    rintro ⟨⟩ ext2 s2 m2 hcore2 hlen2 hpr2 hext2 himpl2 hm2
    exact hk (toFullHdr c s2) ext2 (FullArrs c s2 ⋆ R₀) m2
      ⟨s2, rfl, hext2, hcore2.trans hcore1, hlen2, scratchPres_trans hpr1 hpr2,
        fun hi => let ⟨hi1, hw1⟩ := himpl1 hi; let ⟨hi2, hw2⟩ := himpl2 hi1
          ⟨hi2, M6ExtW2bPres.trans hw1 hw2⟩, rfl, rfl⟩
      ((congrFun cls_m6Mem_eq m2).mpr hm2)
  · rintro _ ext2 _ m2 ⟨s2, _, hext2, hcore2, hlen2, hpr2, himpl2, rfl, rfl⟩ hm2
    exact hQ () ext2 s2 m2 hcore2 hlen2 hpr2 hext2 himpl2 ((congrFun cls_m6Mem_eq m2).mp hm2)

/-! ## 2. `kissat_init_fresh_variable_shim` & `kissat_deactivate_variable_shim` -/

private theorem cur_vars_toNat_eq (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
  have hmx : c.max_vars < 2 * dimacsBound := c.hmaxv
  unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  dsimp only [toFullHdr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem cur_vars_lt32 (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    (toFullHdr c s).cur_vars.toNat < 2 ^ 32 := by
  rw [cur_vars_toNat_eq c s hlen]
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have := hlen.core_ok.cur_vars_le; omega

private def ifvFields : List ArrayField :=
  [.vals, .mrk, .phases, .phases_target, .phases_best, .walk_best, .flags, .lvl,
   .rsns, .wvec, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

private def ifvToArrs (s : FullState) : IfvArrs :=
  ⟨s.core.vals, s.core.mrk, s.scratch.phases, s.scratch.phases_target,
   s.scratch.phases_best, s.scratch.walk_best, s.core.flags, s.core.lvl, s.core.rsns,
   s.core.wvec, s.scratch.q_prev, s.scratch.q_next, s.scratch.q_stamp,
   s.scratch.heap, s.scratch.pos, s.scratch.score⟩

private def withIfvArrs (s : FullState) (a : IfvArrs) : FullState :=
  { core := { s.core with
      vals := a.vals, mrk := a.mrk, flags := a.fl, lvl := a.lvl,
      rsns := a.rsns, wvec := a.wvec }
    scratch := { s.scratch with
      phases := a.ph, phases_target := a.ptgt, phases_best := a.pbst,
      walk_best := a.wbst, q_prev := a.qp, q_next := a.qn, q_stamp := a.qs,
      heap := a.hp, pos := a.ps, score := a.sc } }

private theorem ifvMem_cfg_eq (c : FullCfg) (s₀ : FullState) (h : FullHdr) (a : IfvArrs)
    (hc : h.cfg = (toFullHdr c s₀).cfg) :
    ifvMem c.hdr h a =
      (Eq (h.At c.hdr) ⋆ array (t := i8) c.pVals a.vals ⋆ array (t := i8) c.pMark a.mrk ⋆
        array (t := i8) c.pPhases a.ph ⋆ array (t := i8) c.pPhasesTarget a.ptgt ⋆
        array (t := i8) c.pPhasesBest a.pbst ⋆ array (t := i8) c.pWalkBest a.wbst ⋆
        array (t := i32) c.pFlags a.fl ⋆ array (t := i32) c.pLevel a.lvl ⋆
        array (t := i32) c.pReason a.rsns ⋆ array (t := i32) c.pWvec a.wvec ⋆
        array (t := i32) c.pQPrev a.qp ⋆ array (t := i32) c.pQNext a.qn ⋆
        array (t := i32) c.pQStamp a.qs ⋆ array (t := i32) c.pHeap a.hp ⋆
        array (t := i32) c.pPos a.ps ⋆ array64 c.pScore a.sc) := by
  have e1 : h.values = c.pVals := congrArg FullHdrCfg.values hc
  have e2 : h.mark = c.pMark := congrArg FullHdrCfg.mark hc
  have e3 : h.phases = c.pPhases := congrArg FullHdrCfg.phases hc
  have e4 : h.phases_target = c.pPhasesTarget := congrArg FullHdrCfg.phases_target hc
  have e5 : h.phases_best = c.pPhasesBest := congrArg FullHdrCfg.phases_best hc
  have e6 : h.walk_best = c.pWalkBest := congrArg FullHdrCfg.walk_best hc
  have e7 : h.flags = c.pFlags := congrArg FullHdrCfg.flags hc
  have e8 : h.level = c.pLevel := congrArg FullHdrCfg.level hc
  have e9 : h.reason = c.pReason := congrArg FullHdrCfg.reason hc
  have e10 : h.watch_vec = c.pWvec := congrArg FullHdrCfg.watch_vec hc
  have e11 : h.q_prev = c.pQPrev := congrArg FullHdrCfg.q_prev hc
  have e12 : h.q_next = c.pQNext := congrArg FullHdrCfg.q_next hc
  have e13 : h.q_stamp = c.pQStamp := congrArg FullHdrCfg.q_stamp hc
  have e14 : h.heap = c.pHeap := congrArg FullHdrCfg.heap hc
  have e15 : h.pos = c.pPos := congrArg FullHdrCfg.pos hc
  have e16 : h.score = c.pScore := congrArg FullHdrCfg.score hc
  unfold ifvMem Spec.Internal.initFreshVarMem
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]

private theorem ifvMem_pack_full (c : FullCfg) (s₀ : FullState) (h : FullHdr) (a : IfvArrs)
    (R : Mem 64 → Prop) (hc : h.cfg = (toFullHdr c s₀).cfg) :
    (ifvMem c.hdr h a ⋆ (hole c s₀ ifvFields ⋆ R)) =
      (FullMem c ((withIfvArrs s₀ a).withHdr h) ⋆ R) := by
  let s1 := (withIfvArrs s₀ a).withHdr h
  have hc' : (toFullHdr c (withIfvArrs s₀ a)).CfgEq h := by
    unfold FullHdr.CfgEq; dsimp [toFullHdr, withIfvArrs]; exact hc
  have hhdr : toFullHdr c s1 = h := toFullHdr_withHdr hc'
  have hhole : hole c s1 ifvFields = hole c s₀ ifvFields := by
    rw [hole_withHdr]
    exact hole_congr fun x hx => by
      cases x <;> first | exact absurd (by decide) hx | rfl
  rw [fullMem_open c s1 ifvFields (by decide) R, hhdr, hhole, ifvMem_cfg_eq c s₀ h a hc]
  dsimp only [ifvFields, sepL_with, List.map, arrAt,
    ArrayField.ptr, ArrayField.get, ArrayField.elemTy, s1, withIfvArrs]
  simp only [withHdr_core_vals, withHdr_core_mrk, withHdr_scratch_phases,
    withHdr_scratch_phases_target, withHdr_scratch_phases_best, withHdr_scratch_walk_best,
    withHdr_core_flags, withHdr_core_lvl, withHdr_core_rsns, withHdr_core_wvec,
    withHdr_scratch_q_prev, withHdr_scratch_q_next, withHdr_scratch_q_stamp,
    withHdr_scratch_heap, withHdr_scratch_pos, withHdr_scratch_score, ← array64_eq_array]
  funext m; apply propext; constructor <;> (intro hm; exact sep_ac hm)

private theorem withIfv_lengthsOk (c : FullCfg) (s₀ : FullState) (h : FullHdr) (a : IfvArrs)
    (hlen : s₀.LengthsOk c) (hc : IfvCompat (toFullHdr c s₀) h (ifvToArrs s₀) a) :
    ((withIfvArrs s₀ a).withHdr h).LengthsOk c := by
  rcases hc with ⟨_, hcv, hal, hwl, hte, hpr, htl, hmc, _, _,
    l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  dsimp only [toFullHdr] at hcv hal hwl hte hpr htl hmc
  have h_cv : ((withIfvArrs s₀ a).withHdr h).core.cur_vars = s₀.core.cur_vars := by
    simp only [withHdr_core_cur_vars, withIfvArrs, hcv, ↓reduceIte]
  have h_al : ((withIfvArrs s₀ a).withHdr h).core.arena_len = s₀.core.arena_len := by
    simp only [withHdr_core_arena_len, withIfvArrs, hal, ↓reduceIte]
  have h_wl : ((withIfvArrs s₀ a).withHdr h).core.wlen = s₀.core.wlen := by
    simp only [withHdr_core_wlen, withIfvArrs, hwl, ↓reduceIte]
  have h_te : ((withIfvArrs s₀ a).withHdr h).core.trail_end = s₀.core.trail_end := by
    simp only [withHdr_core_trail_end, withIfvArrs, hte, ↓reduceIte]
  have h_pr : ((withIfvArrs s₀ a).withHdr h).core.propagated = s₀.core.propagated := by
    simp only [withHdr_core_propagated, withIfvArrs, hpr, ↓reduceIte]
  have h_tl : ((withIfvArrs s₀ a).withHdr h).core.tmp_len = s₀.core.tmp_len := by
    simp only [withHdr_core_tmp_len, withIfvArrs, htl, ↓reduceIte]
  have h_mc : ((withIfvArrs s₀ a).withHdr h).core.min_clr_len = s₀.core.min_clr_len := by
    simp only [withHdr_core_min_clr_len, withIfvArrs, hmc, ↓reduceIte]
  exact LengthsOk.of_set hlen
    (fun fld => by
      cases fld <;> simp only [ArrayField.get, withIfvArrs] <;>
        first | rfl | exact l1 | exact l2 | exact l3 | exact l4 | exact l5 | exact l6 |
          exact l7 | exact l8 | exact l9 | exact l10 | exact l11 | exact l12 | exact l13 |
          exact l14 | exact l15 | exact l16)
    (by omega) (by rw [h_cv]; exact hlen.core_ok.cur_vars_le)
    (by rw [h_al]; exact hlen.core_ok.arena_len_le) (by rw [h_wl]; exact hlen.core_ok.wlen_le)
    (by rw [h_te, h_cv]; exact hlen.core_ok.trail_end_le)
    (by rw [h_pr, h_te]; exact hlen.core_ok.propagated_le)
    (by rw [h_tl]; exact hlen.core_ok.tmp_len_le) (by rw [h_mc]; exact hlen.core_ok.min_clr_len_le)

private theorem ifvCompat_refl (h : FullHdr) (a : IfvArrs) : IfvCompat h h a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ifvCompat_trans {h0 h1 h2 : FullHdr} {a0 a1 a2 : IfvArrs}
    (h01 : IfvCompat h0 h1 a0 a1) (h12 : IfvCompat h1 h2 a1 a2) : IfvCompat h0 h2 a0 a2 := by
  rcases h01 with ⟨a1', a2', a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26⟩
  rcases h12 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
    b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26⟩
  exact ⟨b1.trans a1', b2.trans a2', b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11,
    b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16,
    b17.trans a17, b18.trans a18, b19.trans a19, b20.trans a20, b21.trans a21,
    b22.trans a22, b23.trans a23, b24.trans a24, b25.trans a25, b26.trans a26⟩

theorem kissat_init_fresh_variable_shim (Γ : Env)
    (hHeapPush : ∀ a m Q X, fullHeapPushSpec a m Q X →
      Γ "kissat_push_heap" [i64, i32] [] a m Q X) :
    ∀ a m Q X, Proof.Internal.Spec.fullInitFreshVarSpec a m Q X →
      Func.wp Γ kissat_init_fresh_variable_body a m Q X := by
  rintro ⟨p, fv, ⟨⟩⟩ m Q X ⟨c, s₀, R₀, rfl, hlen₀, hfv, hm, hQ⟩
  let P : BitVec 64 → FullHdr → IfvArrs → (Mem 64 → Prop) → Prop :=
    fun p' h' a' R' => p' = c.hdr ∧ IfvCompat (toFullHdr c s₀) h' (ifvToArrs s₀) a' ∧
      R' = (hole c s₀ ifvFields ⋆ R₀)
  have hPush : IfvPushCall Γ P := by
    rintro p' fv' h' a' R' m' Q' X' ⟨rfl, hcomp, rfl⟩ _ _ _ _ _ hm' hk
    let s_mid := (withIfvArrs s₀ a').withHdr h'
    have hlen_mid := withIfv_lengthsOk c s₀ h' a' hlen₀ hcomp
    have hm_mid := (congrFun (ifvMem_pack_full c s₀ h' a' R₀ hcomp.1) m').mp hm'
    refine hHeapPush (c.hdr, fv', ()) m' Q' X' ⟨c, s_mid, R₀, rfl, hlen_mid, hm_mid, ?_⟩
    rintro ⟨⟩ sp mp hcp hlsp ⟨_, hp', ps', hl', hsc⟩ hmp
    dsimp only [PreservesCoreSlice, fullSafetySlice] at hcp
    have hhdr_sp : toFullHdr c sp = h'.set_heap_len (BitVec.ofNat 64 hl') := by
      have hc' : (toFullHdr c (withIfvArrs s₀ a')).CfgEq h' := by
        unfold FullHdr.CfgEq; dsimp [toFullHdr, withIfvArrs]; exact hcomp.1
      have hmid_hdr : toFullHdr c s_mid = h' := toFullHdr_withHdr hc'
      rw [← hmid_hdr]; dsimp only [toFullHdr, FullHdr.set_heap_len]; rw [hcp, hsc]
    have hhole_eq : hole c sp ifvFields = hole c s₀ ifvFields := by
      rw [hole_congr (s' := sp) (s := s_mid)]
      · rw [hole_withHdr]; exact hole_congr fun x hx => by
          cases x <;> first | exact absurd hx (by decide) | rfl
      · intro x hx
        cases x <;> simp only [ArrayField.get] <;>
          first | (rw [hcp]; done) | (rw [hsc]; done) | exact absurd (by decide) hx
    have harrs_eq : ifvToArrs sp = { a' with hp := hp', ps := ps' } := by
      simp only [ifvToArrs, hcp, hsc, s_mid, withHdr_core_vals, withHdr_core_mrk,
        withHdr_core_flags, withHdr_core_lvl, withHdr_core_rsns, withHdr_core_wvec,
        withHdr_scratch_phases, withHdr_scratch_phases_target, withHdr_scratch_phases_best,
        withHdr_scratch_walk_best, withHdr_scratch_q_prev, withHdr_scratch_q_next,
        withHdr_scratch_q_stamp, withHdr_scratch_score, withIfvArrs]
    have hmp' : (ifvMem c.hdr (h'.set_heap_len (BitVec.ofNat 64 hl'))
        { a' with hp := hp', ps := ps' } ⋆ (hole c s₀ ifvFields ⋆ R₀)) mp := by
      rw [← hhdr_sp, ← harrs_eq, ← hhole_eq]
      change (FullMem c sp ⋆ R₀) mp at hmp
      rw [fullMem_open c sp ifvFields (by decide) R₀] at hmp
      dsimp only [ifvMem, Spec.Internal.initFreshVarMem, ifvFields, ifvToArrs, sepL_with,
        List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy] at hmp ⊢
      simp only [← array64_eq_array] at hmp ⊢
      exact sep_ac hmp
    have hhp' : sp.scratch.heap = hp' := congrArg FullScratch.heap hsc
    have hps' : sp.scratch.pos = ps' := congrArg FullScratch.pos hsc
    exact hk (BitVec.ofNat 64 hl') hp' ps' mp
      ((congrArg List.length hhp'.symm).trans
        (hlsp.scratch_ok.heap_len_arr.trans hlen_mid.scratch_ok.heap_len_arr.symm))
      ((congrArg List.length hps'.symm).trans
        (hlsp.scratch_ok.pos_len.trans hlen_mid.scratch_ok.pos_len.symm)) hmp'
  have hm_ifv : (ifvMem c.hdr (toFullHdr c s₀) (ifvToArrs s₀) ⋆
      (hole c s₀ ifvFields ⋆ R₀)) m := by
    have h1 : (withIfvArrs s₀ (ifvToArrs s₀)) = s₀ := by
      rcases s₀ with ⟨⟨⟩, ⟨⟩⟩; rfl
    have hm_open := (congrFun (ifvMem_pack_full c s₀ (toFullHdr c s₀)
      (ifvToArrs s₀) R₀ rfl) m).mpr (by simpa only [h1, withHdr_toFullHdr] using hm)
    simpa only [h1, withHdr_toFullHdr] using hm_open
  have hcompat : ∀ p' h0 h1 a0 a1 R', IfvCompat h0 h1 a0 a1 → P p' h0 a0 R' → P p' h1 a1 R' := by
    rintro _ _ _ _ _ _ hc ⟨rfl, hc0, rfl⟩
    exact ⟨rfl, ifvCompat_trans hc0 hc, rfl⟩
  have hcv32 := cur_vars_lt32 c s₀ hlen₀
  have hcv_eq := cur_vars_toNat_eq c s₀ hlen₀
  refine kissat_init_fresh_variable_wp_gen Γ P hPush hcompat hcv32 (by omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.vals_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.wvec_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.mrk_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.phases_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.phases_target_len;
        have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.phases_best_len;
        have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.walk_best_len;
        have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.flags_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.lvl_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.rsns_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.q_prev_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.q_next_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.q_stamp_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.heap_len_arr;
        have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.pos_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.score_len; have := hlen₀.core_ok.cur_vars_le; omega)
    ⟨rfl, ifvCompat_refl _ _, rfl⟩ hm_ifv ?_
  intro unass' hl' qf' ql' vals' mrk' ph' ptgt' pbst' wbst' fl' lvl' rsns' wvec'
    qp' qn' qs' hp' ps' sc' m'
    lv lm lph lpt lpb lwb lfl llv lrs lwv lqp lqn lqs lhp lps lsc
    hv0 hv1 hvo hm0' hmo hl0 hlo hr0 hro hw0 hwo hm'
  let sc_fin : FullScratch :=
    { s₀.scratch with
      heap_len := hl'.toNat, q_first := qf', q_last := ql',
      phases := ph', phases_target := ptgt', phases_best := pbst', walk_best := wbst',
      q_prev := qp', q_next := qn', q_stamp := qs', heap := hp', pos := ps', score := sc' }
  let s_fin : FullState :=
    { core := { s₀.core with
        vals := vals', mrk := mrk', flags := fl', lvl := lvl', rsns := rsns', wvec := wvec',
        unassigned := unass' }
      scratch := sc_fin }
  have hlen_fin : s_fin.LengthsOk c :=
    LengthsOk.of_set hlen₀ (fun fld => by
      cases fld <;> simp only [ArrayField.get, s_fin, sc_fin] <;>
        first | rfl | exact lv | exact lm | exact lph | exact lpt | exact lpb | exact lwb |
          exact lfl | exact llv | exact lrs | exact lwv | exact lqp | exact lqn | exact lqs |
          exact lhp | exact lps | exact lsc)
      (by dsimp only [s_fin]; have := hlen₀.core_ok.cur_vars_le; have := c.hmaxv
          unfold dimacsBound at this; omega)
      hlen₀.core_ok.cur_vars_le hlen₀.core_ok.arena_len_le hlen₀.core_ok.wlen_le
      hlen₀.core_ok.trail_end_le hlen₀.core_ok.propagated_le hlen₀.core_ok.tmp_len_le
      hlen₀.core_ok.min_clr_len_le
  have hhdr_fin : toFullHdr c s_fin = ((((toFullHdr c s₀).set_unassigned
      unass').set_heap_len hl').set_q_first qf').set_q_last ql' := by
    dsimp only [toFullHdr, FullHdr.set_unassigned, FullHdr.set_heap_len,
      FullHdr.set_q_first, FullHdr.set_q_last, s_fin, sc_fin]
    rw [bv_ofNat_toNat_eq hl']
  have hhole_fin : hole c s_fin ifvFields = hole c s₀ ifvFields :=
    hole_congr fun x hx => by
      cases x <;> simp only [ArrayField.get, s_fin, sc_fin] <;>
        first | rfl | exact absurd hx (by decide)
  have hm_fin : (FullMem c s_fin ⋆ R₀) m' := by
    rw [fullMem_open c s_fin ifvFields (by decide) R₀, hhdr_fin, hhole_fin]
    dsimp only [ifvFields, sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy, s_fin, sc_fin]
    simp only [← array64_eq_array]
    dsimp only [Spec.Internal.initFreshVarMem] at hm'
    exact sep_ac hm'
  exact hQ vals' mrk' fl' lvl' rsns' wvec' unass' sc_fin m' hlen_fin ⟨rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl hv0 hv1
    (fun l hl hne => hvo l (by rw [hlen₀.core_ok.vals_len]; exact hl) hne)
    hm0' (fun v hv hne => hmo v (by rw [hlen₀.core_ok.mrk_len]; exact hv) hne)
    hl0 (fun v hv hne => hlo v (by rw [hlen₀.core_ok.lvl_len]; exact hv) hne)
    hr0 (fun v hv hne => hro v (by rw [hlen₀.core_ok.rsns_len]; exact hv) hne)
    hw0 (fun i hi hne => hwo i (by rw [hlen₀.core_ok.wvec_len]; exact hi) hne)
    hm_fin

private def deactFields : List ArrayField :=
  [.vals, .flags, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

private def withDeactState (s : FullState) (fl qp qn qs hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (vals : List (BitVec 8)) : FullState :=
  { core := { s.core with vals := vals, flags := fl }
    scratch := { s.scratch with
      q_prev := qp, q_next := qn, q_stamp := qs, heap := hp, pos := ps, score := sc } }

private theorem deactMem_cfg_eq (c : FullCfg) (s₀ : FullState) (h : FullHdr)
    (vals : List (BitVec 8)) (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (hc : h.cfg = (toFullHdr c s₀).cfg) :
    deactivateMem c.hdr h vals fl qp qn qs hp ps sc =
      (Eq (h.At c.hdr) ⋆ array (t := i8) c.pVals vals ⋆ array (t := i32) c.pFlags fl ⋆
        array (t := i32) c.pQPrev qp ⋆ array (t := i32) c.pQNext qn ⋆
        array (t := i32) c.pQStamp qs ⋆ array (t := i32) c.pHeap hp ⋆
        array (t := i32) c.pPos ps ⋆ array64 c.pScore sc) := by
  have e1 : h.values = c.pVals := congrArg FullHdrCfg.values hc
  have e2 : h.flags = c.pFlags := congrArg FullHdrCfg.flags hc
  have e3 : h.q_prev = c.pQPrev := congrArg FullHdrCfg.q_prev hc
  have e4 : h.q_next = c.pQNext := congrArg FullHdrCfg.q_next hc
  have e5 : h.q_stamp = c.pQStamp := congrArg FullHdrCfg.q_stamp hc
  have e6 : h.heap = c.pHeap := congrArg FullHdrCfg.heap hc
  have e7 : h.pos = c.pPos := congrArg FullHdrCfg.pos hc
  have e8 : h.score = c.pScore := congrArg FullHdrCfg.score hc
  unfold deactivateMem; rw [e1, e2, e3, e4, e5, e6, e7, e8]

private theorem deactMem_pack_full (c : FullCfg) (s₀ : FullState) (h : FullHdr)
    (vals : List (BitVec 8)) (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) (hc : h.cfg = (toFullHdr c s₀).cfg) :
    (deactivateMem c.hdr h vals fl qp qn qs hp ps sc ⋆ (hole c s₀ deactFields ⋆ R)) =
      (FullMem c ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h) ⋆ R) := by
  let s1 := (withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h
  have hc' : (toFullHdr c (withDeactState s₀ fl qp qn qs hp ps sc vals)).CfgEq h := by
    unfold FullHdr.CfgEq; dsimp [toFullHdr, withDeactState]; exact hc
  have hhdr : toFullHdr c s1 = h := toFullHdr_withHdr hc'
  have hhole : hole c s1 deactFields = hole c s₀ deactFields := by
    rw [hole_withHdr]
    exact hole_congr fun x hx => by
      cases x <;> first | exact absurd (by decide) hx | rfl
  rw [fullMem_open c s1 deactFields (by decide) R, hhdr, hhole,
    deactMem_cfg_eq c s₀ h vals fl qp qn qs hp ps sc hc]
  dsimp only [deactFields, sepL_with, List.map, arrAt,
    ArrayField.ptr, ArrayField.get, ArrayField.elemTy, s1, withDeactState]
  simp only [withHdr_core_vals, withHdr_core_flags, withHdr_scratch_q_prev,
    withHdr_scratch_q_next, withHdr_scratch_q_stamp, withHdr_scratch_heap,
    withHdr_scratch_pos, withHdr_scratch_score, ← array64_eq_array]
  funext m; apply propext; constructor <;> (intro hm; exact sep_ac hm)

private theorem deactCompat_toNat_core (c : FullCfg) (s₀ : FullState) (h : FullHdr)
    (heq : h = (((((((toFullHdr c s₀).set_unassigned h.unassigned).set_q_search_idx
      h.q_search_idx).set_q_search_stamp h.q_search_stamp).set_q_first h.q_first).set_q_last
      h.q_last).set_heap_len h.heap_len)) :
    h.cfg = (toFullHdr c s₀).cfg ∧ h.cur_vars = (toFullHdr c s₀).cur_vars ∧
    h.arena_len = (toFullHdr c s₀).arena_len ∧ h.wlen = (toFullHdr c s₀).wlen ∧
    h.trail_end = (toFullHdr c s₀).trail_end ∧ h.propagated = (toFullHdr c s₀).propagated ∧
    h.tmp_len = (toFullHdr c s₀).tmp_len ∧ h.min_clr_len = (toFullHdr c s₀).min_clr_len ∧
    h.extend_len = (toFullHdr c s₀).extend_len ∧ h.ant_sz = (toFullHdr c s₀).ant_sz ∧
    h.res_sz = (toFullHdr c s₀).res_sz := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [heq]; cases toFullHdr c s₀; rfl)

private theorem withDeact_lengthsOk (c : FullCfg) (s₀ : FullState) (h : FullHdr)
    {vals : List (BitVec 8)} {fl qp qn qs hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    (hlen : s₀.LengthsOk c)
    (hc : DeactCompat (toFullHdr c s₀) h s₀.core.vals vals s₀.core.flags fl
      s₀.scratch.q_prev qp s₀.scratch.q_next qn s₀.scratch.q_stamp qs
      s₀.scratch.heap hp s₀.scratch.pos ps s₀.scratch.score sc) :
    ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).LengthsOk c := by
  rcases hc with ⟨heq, l1e, l2, l3, l4, l5e, l6, l7, l8e⟩
  have l1 : vals.length = s₀.core.vals.length := congrArg List.length l1e
  have l5 : qs.length = s₀.scratch.q_stamp.length := congrArg List.length l5e
  have l8 : sc.length = s₀.scratch.score.length := congrArg List.length l8e
  obtain ⟨_, hcv, hal, hwl, hte, hpr, htl, hmc, _, _, _⟩ :=
    deactCompat_toNat_core c s₀ h heq
  dsimp only [toFullHdr] at hcv hal hwl hte hpr htl hmc
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have h_cv : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.cur_vars =
      s₀.core.cur_vars := by simp only [withHdr_core_cur_vars, withDeactState, hcv, ↓reduceIte]
  have h_al : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.arena_len =
      s₀.core.arena_len := by simp only [withHdr_core_arena_len, withDeactState, hal, ↓reduceIte]
  have h_wl : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.wlen =
      s₀.core.wlen := by simp only [withHdr_core_wlen, withDeactState, hwl, ↓reduceIte]
  have h_te : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.trail_end =
      s₀.core.trail_end := by simp only [withHdr_core_trail_end, withDeactState, hte, ↓reduceIte]
  have h_pr : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.propagated =
      s₀.core.propagated := by simp only [withHdr_core_propagated, withDeactState, hpr, ↓reduceIte]
  have h_tl : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.tmp_len =
      s₀.core.tmp_len := by simp only [withHdr_core_tmp_len, withDeactState, htl, ↓reduceIte]
  have h_mc : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core.min_clr_len =
      s₀.core.min_clr_len := by
    simp only [withHdr_core_min_clr_len, withDeactState, hmc, ↓reduceIte]
  exact LengthsOk.of_set hlen
    (fun fld => by
      cases fld <;> simp only [ArrayField.get, withDeactState] <;>
        first | rfl | exact l1 | exact l2 | exact l3 | exact l4 | exact l5 | exact l6 |
          exact l7 | exact l8)
    (by omega) (by rw [h_cv]; exact hlen.core_ok.cur_vars_le)
    (by rw [h_al]; exact hlen.core_ok.arena_len_le) (by rw [h_wl]; exact hlen.core_ok.wlen_le)
    (by rw [h_te, h_cv]; exact hlen.core_ok.trail_end_le)
    (by rw [h_pr, h_te]; exact hlen.core_ok.propagated_le)
    (by rw [h_tl]; exact hlen.core_ok.tmp_len_le) (by rw [h_mc]; exact hlen.core_ok.min_clr_len_le)

private theorem withDeact_core_and_pres (c : FullCfg) (s₀ : FullState) (h : FullHdr)
    {vals : List (BitVec 8)} {fl qp qn qs hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    (hc : DeactCompat (toFullHdr c s₀) h s₀.core.vals vals s₀.core.flags fl
      s₀.scratch.q_prev qp s₀.scratch.q_next qn s₀.scratch.q_stamp qs
      s₀.scratch.heap hp s₀.scratch.pos ps s₀.scratch.score sc) :
    let s_mid := (withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h
    s_mid.core = { s₀.core with flags := fl, unassigned := h.unassigned } ∧
    FullProbeScratchPres s₀ s_mid := by
  rcases hc with ⟨heq, hvals, _, _, _, _, _, _, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, hext_b, hant_b, hres_b⟩ := deactCompat_toNat_core c s₀ h heq
  dsimp only [toFullHdr] at hext_b hant_b hres_b
  have h_core : ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h).core =
      { s₀.core with flags := fl, unassigned := h.unassigned } := by
    rw [heq]
    rcases s₀ with ⟨⟨d_cur, d_val, cur_vars, unassigned, arena_len, wlen, wusable,
      arena_garbage, first_reducible, num_irred, num_redundant, num_binary, unflushed, probing,
      trail_end, propagated, cur_level, fuel, confl_ref, confl_type, confl_lit0, confl_lit1,
      tmp_cnt, tmp_len, min_clr_len, min_clr_full, oom, dense_mode, inconsistent,
      vals0, lit_mark, mrk, flags0, lvl, rsns, trl, trail_pos, tmp, min_clr, frame_trail,
      frame_dec, wvec, repr, min_stk, arena, wstk⟩, scr⟩
    subst hvals
    dsimp only [FullState.withHdr, withDeactState, toFullHdr, FullHdr.set_unassigned,
      FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, FullHdr.set_q_first,
      FullHdr.set_q_last, FullHdr.set_heap_len]
    simp only [↓reduceIte]
    rfl
  have h_pres : FullProbeScratchPres s₀
      ((withDeactState s₀ fl qp qn qs hp ps sc vals).withHdr h) := by
    refine ⟨⟨rfl, ?_⟩, rfl, rfl, rfl, rfl, hant_b, hres_b, rfl⟩
    simp only [withHdr_scratch_extend_len, withDeactState, hext_b, ↓reduceIte]
  exact ⟨h_core, h_pres⟩

private theorem fullProbeScratchPres_trans {s0 s1 s2 : FullState}
    (h01 : FullProbeScratchPres s0 s1) (h12 : FullProbeScratchPres s1 s2) :
    FullProbeScratchPres s0 s2 :=
  ⟨⟨h12.1.1.trans h01.1.1, h12.1.2.trans h01.1.2⟩,
   h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1, h12.2.2.2.1.trans h01.2.2.2.1,
   h12.2.2.2.2.1.trans h01.2.2.2.2.1, h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1,
   h12.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.2⟩

private theorem deactCompat_refl (h : FullHdr) (vals : List (BitVec 8))
    (fl qp qn qs hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    DeactCompat h h vals vals fl fl qp qp qn qn qs qs hp hp ps ps sc sc :=
  ⟨by cases h; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem deactCompat_trans {h0 h1 h2 : FullHdr} {vals0 vals1 vals2 : List (BitVec 8)}
    {fl0 fl1 fl2 qp0 qp1 qp2 qn0 qn1 qn2 qs0 qs1 qs2 hp0 hp1 hp2 ps0 ps1 ps2 : List (BitVec 32)}
    {sc0 sc1 sc2 : List (BitVec 64)}
    (h01 : DeactCompat h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1)
    (h12 : DeactCompat h1 h2 vals1 vals2 fl1 fl2 qp1 qp2 qn1 qn2 qs1 qs2 hp1 hp2 ps1 ps2 sc1 sc2) :
    DeactCompat h0 h2 vals0 vals2 fl0 fl2 qp0 qp2 qn0 qn2 qs0 qs2 hp0 hp2 ps0 ps2 sc0 sc2 :=
  ⟨by rw [h12.1, h01.1]; cases h0; rfl,
   h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1, h12.2.2.2.1.trans h01.2.2.2.1,
   h12.2.2.2.2.1.trans h01.2.2.2.2.1, h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1,
   h12.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.2.1,
   h12.2.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.2.2⟩

theorem kissat_deactivate_variable_shim (Γ : Env)
    (hUp : ∀ a m Q X, fullHeapUpSpec a m Q X →
      Γ "kissat_bubble_up" [i64, i32] [] a m Q X)
    (hDown : ∀ a m Q X, fullHeapDownSpec a m Q X →
      Γ "kissat_bubble_down" [i64, i32] [] a m Q X) :
    ∀ a m Q X, Proof.Internal.Spec.fullSetInactiveSpec a m Q X →
      Func.wp Γ kissat_deactivate_variable_body a m Q X := by
  rintro ⟨p, v, flag, ⟨⟩⟩ m Q X ⟨c, s₀, R₀, rfl, hlen₀, hm, hQ⟩
  let P : BitVec 64 → FullHdr → List (BitVec 8) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 64) → (Mem 64 → Prop) → Prop :=
    fun p' h' vals' fl' qp' qn' qs' hp' ps' sc' R' =>
      p' = c.hdr ∧ v.toNat < s₀.core.cur_vars ∧
      DeactCompat (toFullHdr c s₀) h' s₀.core.vals vals' s₀.core.flags fl'
        s₀.scratch.q_prev qp' s₀.scratch.q_next qn' s₀.scratch.q_stamp qs'
        s₀.scratch.heap hp' s₀.scratch.pos ps' s₀.scratch.score sc' ∧
      R' = (hole c s₀ deactFields ⋆ R₀)
  have hDeactPack : ∀ h' vals' fl' qp' qn' qs' hp' ps' sc' (sp : FullState) mp,
      DeactCompat (toFullHdr c s₀) h' s₀.core.vals vals' s₀.core.flags fl'
        s₀.scratch.q_prev qp' s₀.scratch.q_next qn' s₀.scratch.q_stamp qs'
        s₀.scratch.heap hp' s₀.scratch.pos ps' s₀.scratch.score sc' →
      sp.core = ((withDeactState s₀ fl' qp' qn' qs' hp' ps' sc' vals').withHdr h').core →
      sp.scratch = { ((withDeactState s₀ fl' qp' qn' qs' hp' ps' sc' vals').withHdr h').scratch
        with heap := sp.scratch.heap, pos := sp.scratch.pos } →
      (FullMem c sp ⋆ R₀) mp →
      (deactivateMem c.hdr h' vals' fl' qp' qn' qs' sp.scratch.heap sp.scratch.pos sc' ⋆
        (hole c s₀ deactFields ⋆ R₀)) mp := by
    intro h' vals' fl' qp' qn' qs' hp' ps' sc' sp mp hcomp hcp hsp hmp
    let s_mid := (withDeactState s₀ fl' qp' qn' qs' hp' ps' sc' vals').withHdr h'
    have hhdr_sp : toFullHdr c sp = h' := by
      have hc' : (toFullHdr c (withDeactState s₀ fl' qp' qn' qs' hp' ps' sc' vals')).CfgEq h' := by
        unfold FullHdr.CfgEq; dsimp [toFullHdr, withDeactState]
        exact (deactCompat_toNat_core c s₀ h' hcomp.1).1
      have hmid_hdr : toFullHdr c s_mid = h' := toFullHdr_withHdr hc'
      rcases sp with ⟨spc, sps⟩; dsimp only at hcp hsp
      rw [← hmid_hdr]; dsimp only [toFullHdr]; rw [hcp, hsp]
    have hhole_eq : hole c sp deactFields = hole c s₀ deactFields := by
      rw [hole_congr (s' := sp) (s := s_mid)]
      · rw [hole_withHdr]; exact hole_congr fun x hx => by
          cases x <;> first | exact absurd hx (by decide) | rfl
      · intro x hx
        cases x <;> simp only [ArrayField.get] <;>
          first | (rw [hcp]; done) | (rw [hsp]; done) | exact absurd (by decide) hx
    rw [← hhdr_sp, ← hhole_eq]
    rw [fullMem_open c sp deactFields (by decide) R₀] at hmp
    dsimp only [deactFields, sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get,
      ArrayField.elemTy, deactivateMem, toFullHdr] at hmp ⊢
    rw [hcp, hsp] at hmp ⊢
    simp only [withHdr_core_vals, withHdr_core_flags, withHdr_scratch_q_prev,
      withHdr_scratch_q_next, withHdr_scratch_q_stamp, withHdr_scratch_score,
      withDeactState, ← array64_eq_array] at hmp ⊢
    exact sep_ac hmp
  have hUpCall : DeactHeapCall "kissat_bubble_up" Γ P := by
    rintro p' v' h' vals' fl' qp' qn' qs' hp' ps' sc' R' m' Q' X'
      ⟨rfl, _, hcomp, rfl⟩ _ _ _ _ _ hm' hk
    let s_mid := (withDeactState s₀ fl' qp' qn' qs' hp' ps' sc' vals').withHdr h'
    have hcfg' := (deactCompat_toNat_core c s₀ h' hcomp.1).1
    have hlen_mid := withDeact_lengthsOk c s₀ h' hlen₀ hcomp
    have hm_mid := (congrFun (deactMem_pack_full c s₀ h' vals' fl' qp' qn' qs' hp' ps' sc' R₀
      hcfg') m').mp hm'
    refine hUp (c.hdr, v', ()) m' Q' X' ⟨c, s_mid, R₀, rfl, hlen_mid, hm_mid, ?_⟩
    rintro ⟨⟩ sp mp hcp hlsp ⟨_, hp'', ps'', hsc⟩ hmp
    have hsp : sp.scratch =
        { s_mid.scratch with heap := sp.scratch.heap, pos := sp.scratch.pos } := by
      simp only [hsc]
    have hmp' := hDeactPack h' vals' fl' qp' qn' qs' hp' ps' sc' sp mp hcomp hcp hsp hmp
    exact hk sp.scratch.heap sp.scratch.pos mp
      (hlsp.scratch_ok.heap_len_arr.trans hlen_mid.scratch_ok.heap_len_arr.symm)
      (hlsp.scratch_ok.pos_len.trans hlen_mid.scratch_ok.pos_len.symm) hmp'
  have hDownCall : DeactDownCall Γ P (Q ()) := by
    rintro p' v' h' vals' fl' qp' qn' qs' hp' ps' sc' R' m' Q' X'
      ⟨rfl, hvlt, hcomp, rfl⟩ _ _ _ _ _ hm' _ hk2
    let s_mid := (withDeactState s₀ fl' qp' qn' qs' hp' ps' sc' vals').withHdr h'
    have hcfg' := (deactCompat_toNat_core c s₀ h' hcomp.1).1
    have hlen_mid := withDeact_lengthsOk c s₀ h' hlen₀ hcomp
    have hm_mid := (congrFun (deactMem_pack_full c s₀ h' vals' fl' qp' qn' qs' hp' ps' sc' R₀
      hcfg') m').mp hm'
    obtain ⟨hmid_core, hmid_pres⟩ := withDeact_core_and_pres c s₀ h' hcomp
    refine hDown (c.hdr, v', ()) m' Q' X' ⟨c, s_mid, R₀, rfl, hlen_mid, hm_mid, ?_⟩
    rintro ⟨⟩ sp mp hcp hlsp ⟨_, hpr⟩ hmp
    dsimp only [PreservesCoreSlice, fullSafetySlice] at hcp
    have hsp_core : sp.core = { s₀.core with flags := fl', unassigned := h'.unassigned } :=
      hcp.trans hmid_core
    have hsp_pres : FullProbeScratchPres s₀ sp := fullProbeScratchPres_trans hmid_pres hpr
    let s_fin_st : FullState :=
      { core := { s₀.core with flags := fl', unassigned := h'.unassigned }
        scratch := sp.scratch }
    have hsp_eq : sp = s_fin_st := congrArg (FullState.mk · sp.scratch) hsp_core
    have hmp' : (FullMem c s_fin_st ⋆ R₀) mp := by rwa [← hsp_eq]
    have hlsp' : FullState.LengthsOk c s_fin_st := by rwa [← hsp_eq]
    have hQ' := hQ
    rw [ite_eq_right (Nat.not_le_of_lt hvlt)] at hQ'
    exact hk2 mp (hQ' fl' h'.unassigned sp.scratch mp hlsp' hsp_pres hmp')
  have hm_open : (deactivateMem c.hdr (toFullHdr c s₀) s₀.core.vals s₀.core.flags
      s₀.scratch.q_prev s₀.scratch.q_next s₀.scratch.q_stamp s₀.scratch.heap
      s₀.scratch.pos s₀.scratch.score ⋆ (hole c s₀ deactFields ⋆ R₀)) m := by
    have h1 : withDeactState s₀ s₀.core.flags s₀.scratch.q_prev s₀.scratch.q_next
        s₀.scratch.q_stamp s₀.scratch.heap s₀.scratch.pos s₀.scratch.score s₀.core.vals = s₀ := by
      rcases s₀ with ⟨⟨⟩, ⟨⟩⟩; rfl
    have h2 := (congrFun (deactMem_pack_full c s₀ (toFullHdr c s₀) s₀.core.vals s₀.core.flags
      s₀.scratch.q_prev s₀.scratch.q_next s₀.scratch.q_stamp s₀.scratch.heap s₀.scratch.pos
      s₀.scratch.score R₀ rfl) m).mpr (by simpa only [h1, withHdr_toFullHdr] using hm)
    simpa only [h1, withHdr_toFullHdr] using h2
  have hcompat : ∀ p' h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1
      sc0 sc1 R',
      DeactCompat h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1 →
      P p' h0 vals0 fl0 qp0 qn0 qs0 hp0 ps0 sc0 R' →
      P p' h1 vals1 fl1 qp1 qn1 qs1 hp1 ps1 sc1 R' := by
    rintro p' h0 h1 vals0 vals1 fl0 fl1 qp0 qp1 qn0 qn1 qs0 qs1 hp0 hp1 ps0 ps1 sc0 sc1 R'
      hc ⟨rfl, hvlt, hc0, rfl⟩
    exact ⟨rfl, hvlt, deactCompat_trans hc0 hc, rfl⟩
  have hcv32 := cur_vars_lt32 c s₀ hlen₀
  have hcv_eq := cur_vars_toNat_eq c s₀ hlen₀
  refine kissat_deactivate_variable_wp_gen Γ P hUpCall hDownCall hcompat hcv32
    (by rw [hcv_eq]; have := hlen₀.core_ok.vals_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.core_ok.flags_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.q_prev_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.q_next_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.q_stamp_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.heap_len_arr;
        have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.pos_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (by rw [hcv_eq]; have := hlen₀.scratch_ok.score_len; have := hlen₀.core_ok.cur_vars_le; omega)
    (fun hv => ⟨rfl, by rwa [← hcv_eq], deactCompat_refl _ _ _ _ _ _ _ _ _, rfl⟩) hm_open ?_
  rw [hcv_eq]
  by_cases hvlt : s₀.core.cur_vars ≤ v.toNat
  · rw [ite_eq_left hvlt] at hQ ⊢
    exact hQ
  · rw [ite_eq_right hvlt] at hQ ⊢
    intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' lfl lqp lqn lhp lps hm'
    let h' := ((((((toFullHdr c s₀).set_unassigned unass').set_q_search_idx qsi').set_q_search_stamp
      qss').set_q_first qf').set_q_last ql').set_heap_len hl'
    have hcomp : DeactCompat (toFullHdr c s₀) h' s₀.core.vals s₀.core.vals s₀.core.flags fl'
        s₀.scratch.q_prev qp' s₀.scratch.q_next qn' s₀.scratch.q_stamp s₀.scratch.q_stamp
        s₀.scratch.heap hp' s₀.scratch.pos ps' s₀.scratch.score s₀.scratch.score :=
      ⟨by dsimp only [h']; cases toFullHdr c s₀; rfl, rfl, lfl, lqp, lqn, rfl, lhp, lps, rfl⟩
    let s_fin := (withDeactState s₀ fl' qp' qn' s₀.scratch.q_stamp hp' ps'
      s₀.scratch.score s₀.core.vals).withHdr h'
    have hlen_fin := withDeact_lengthsOk c s₀ h' hlen₀ hcomp
    obtain ⟨hcore_fin, hpres_fin⟩ := withDeact_core_and_pres c s₀ h' hcomp
    have hcfg' : h'.cfg = (toFullHdr c s₀).cfg := by
      dsimp only [h']; cases toFullHdr c s₀; rfl
    have hm_fin := (congrFun (deactMem_pack_full c s₀ h' s₀.core.vals fl' qp' qn'
      s₀.scratch.q_stamp hp' ps' s₀.scratch.score R₀ hcfg') m').mp hm'
    have h_un : h'.unassigned = unass' := by dsimp only [h']; rfl
    have hs_eq : s_fin =
        { core := { s₀.core with flags := fl', unassigned := h'.unassigned }
          scratch := s_fin.scratch } :=
      congrArg (FullState.mk · s_fin.scratch) hcore_fin
    exact hQ fl' h'.unassigned s_fin.scratch m' (hs_eq ▸ hlen_fin) hpres_fin (hs_eq ▸ hm_fin)

/-! ## 3. `kissat_init_state_impl_shim` & `kissat_init_state_shim` -/

private theorem last_learned_getD_ff_of_zero {xs : List (BitVec 32)}
    (h : ∀ i < 16, xs[i]?.getD 0#32 = 0xFFFFFFFF#32) :
    ∀ i < 8, xs[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := fun i hi => by
  have hi16 := h i (by omega)
  cases hx : xs[i]? with
  | none => rfl
  | some v => rw [hx, Option.getD_some] at hi16; simp [hi16]

private structure FullInitArrs (c : FullCfg) where
  (vals lit_mark mrk walk_vals phases phases_target phases_best walk_best : List (BitVec 8))
  (flags lvl rsns trl trail_pos tmp min_clr frame_trail frame_dec wvec repr min_stk :
    List (BitVec 32))
  (arena wstk heap pos shrink_stk q_prev q_next q_stamp : List (BitVec 32))
  (wsort work_stk1 work_stk2 tarjan_mark tarjan_reach : List (BitVec 32))
  (score sim_sig : List (BitVec 64))
  (glue_used last_learned delayed red_refs extend_stk scratch_buf : List (BitVec 32))
  ok : vals.length = 2 * c.max_vars ∧ lit_mark.length = 2 * c.max_vars ∧
    mrk.length = c.max_vars ∧ walk_vals.length = 2 * c.max_vars ∧
    phases.length = c.max_vars ∧ phases_target.length = c.max_vars ∧
    phases_best.length = c.max_vars ∧ walk_best.length = c.max_vars ∧
    flags.length = c.max_vars ∧ lvl.length = c.max_vars ∧ rsns.length = c.max_vars ∧
    trl.length = c.max_vars ∧ trail_pos.length = c.max_vars ∧ tmp.length = c.max_vars ∧
    min_clr.length = c.max_vars ∧ frame_trail.length = c.max_vars + 1 ∧
    frame_dec.length = c.max_vars + 1 ∧ wvec.length = 4 * c.max_vars ∧
    repr.length = 2 * c.max_vars ∧ min_stk.length = 2 * c.minDepth ∧
    arena.length = c.arena_cap ∧ wstk.length = c.wcap ∧ heap.length = c.max_vars ∧
    pos.length = c.max_vars ∧ shrink_stk.length = c.max_vars ∧ q_prev.length = c.max_vars ∧
    q_next.length = c.max_vars ∧ q_stamp.length = c.max_vars ∧ wsort.length = 2 * c.max_vars ∧
    work_stk1.length = 2 * c.max_vars ∧ work_stk2.length = 2 * c.max_vars ∧
    tarjan_mark.length = 2 * c.max_vars ∧ tarjan_reach.length = 2 * c.max_vars ∧
    score.length = c.max_vars ∧ sim_sig.length = c.max_vars ∧ glue_used.length = 64 ∧
    last_learned.length = 16 ∧ delayed.length = 3 * c.delayed_cap ∧
    red_refs.length = c.red_cap ∧ extend_stk.length = c.extend_cap ∧
    scratch_buf.length = c.scratch_cap

private def initFullState (c : FullCfg) (d_cur d_val fuel : BitVec 64) (a : FullInitArrs c) :
    FullState :=
  { core :=
      { d_cur := d_cur, d_val := d_val, cur_vars := c.mv, unassigned := 0#64, arena_len := 0,
        wlen := 1, wusable := 0#64, arena_garbage := 0#64, first_reducible := 0xFFFFFFFF#64,
        num_irred := 0#64, num_redundant := 0#64, num_binary := 0#64, unflushed := 0#64,
        probing := 0#64, trail_end := 0, propagated := 0, cur_level := 0, fuel := fuel,
        confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, confl_lit0 := 0#64, confl_lit1 := 0#64,
        tmp_cnt := 0, tmp_len := 0, min_clr_len := 0, min_clr_full := 0#64, oom := 0#64,
        dense_mode := 0#64, inconsistent := 0#64, vals := a.vals, lit_mark := a.lit_mark,
        mrk := a.mrk, flags := a.flags, lvl := a.lvl, rsns := a.rsns, trl := a.trl,
        trail_pos := a.trail_pos, tmp := a.tmp, min_clr := a.min_clr,
        frame_trail := a.frame_trail, frame_dec := a.frame_dec, wvec := a.wvec, repr := a.repr,
        min_stk := a.min_stk, arena := a.arena, wstk := a.wstk }
    scratch :=
      { heap_len := 0, scinc := 0x3FF0000000000000#64, rel_period := 1024#64,
        rel_limit := 1048576#64, rel_wait := 1024#64, rel_u := 1#64, rel_v := 1#64,
        rel_trigger := 0#64, conflicts := 0#64, learned_lits := 0#64, min_removed := 0#64,
        delayed_len := 0, stable := 0#64, switched := 0#64, mode_count := 0#64,
        mode_confl_lim := 1000#64, mode_tick_lim := 0#64, mode_saved_ticks := 0#64,
        search_ticks := 0#64, q_first := 0xFFFFFFFF#64, q_last := 0xFFFFFFFF#64,
        q_search_idx := 0xFFFFFFFF#64, q_search_stamp := 0#64, q_cur_stamp := 0#64,
        target_assigned := 0#64, best_assigned := 0#64, rephase_limit := 1000#64, rephased := 0#64,
        reduce_limit := 1000#64, reductions := 0#64, tier1 := 2#64, tier2 := 6#64,
        restarts := 0#64, restart_limit := 1#64, ema_fast_biased := 0#64,
        ema_fast_exp := 0x3FF0000000000000#64, ema_slow_biased := 0#64,
        ema_slow_exp := 0x3FF0000000000000#64, extend_len := 0,
        rng_state := 0x9E3779B97F4A7C15#64 ^^^ (BitVec.ofNat 64 c.mv + 1#64),
        chrono_levels := 100#64, otfs_cnt := 0#64, eager_sub_cnt := 0#64, probe_limit := 2000#64,
        probings := 0#64, elim_limit := 5000#64, eliminations := 0#64, elim_bound := 0#64,
        iterating := 0#64, hbr_cnt := 0#64, trans_cnt := 0#64, viv_cnt := 0#64, subst_cnt := 0#64,
        cong_cnt := 0#64, sweep_cnt := 0#64, bve_cnt := 0#64, bce_cnt := 0#64, bva_cnt := 0#64,
        walk_cnt_stat := 0#64, fwd_sub_cnt := 0#64, fwd_str_cnt := 0#64, ant_sz := 0#64,
        res_sz := 0#64, walk_vals := a.walk_vals, phases := a.phases,
        phases_target := a.phases_target, phases_best := a.phases_best, walk_best := a.walk_best,
        heap := a.heap, pos := a.pos, shrink_stk := a.shrink_stk, q_prev := a.q_prev,
        q_next := a.q_next, q_stamp := a.q_stamp, wsort := a.wsort, work_stk1 := a.work_stk1,
        work_stk2 := a.work_stk2, tarjan_mark := a.tarjan_mark, tarjan_reach := a.tarjan_reach,
        score := a.score, sim_sig := a.sim_sig, glue_used := a.glue_used,
        last_learned := a.last_learned, delayed := a.delayed, red_refs := a.red_refs,
        extend_stk := a.extend_stk, scratch_buf := a.scratch_buf } }

private theorem reg_peel {a b : BitVec 64} {n1 n2 n : Nat} {m : Mem 64} (hm : region a n m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hle : n1 + n2 ≤ 2 ^ 64 := by omega) : (region a n1 ⋆ region b n2) m := by
  subst hb hn
  rwa [← region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n1 + n2) rfl hle] at hm

private theorem peel_step_i8 {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : ((A ⋆ Q) ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hk : k ≤ n1 := by omega) (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 8), xs.length = k ∧
      (((A ⋆ array (t := i8) a xs) ⋆ (Q ⋆ region (a + BitVec.ofNat 64 k) (n1 - k))) ⋆
        region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => by
      have hp := sep_mono (fun _ h => region_to_array_i8 k (by omega) h)
        (reg_peel (n1 := k) (n2 := n1 - k) h1)
      simp only [sep_ex_l, sep_pure_l] at hp; exact hp) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1; exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_step_i32 {A Q : Mem 64 → Prop} {a b : BitVec 64} (k n1 n2 n : Nat)
    {m : Mem 64} (hm : ((A ⋆ Q) ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 n1 = b := by rfl) (hn : n = n1 + n2 := by omega)
    (hk : 4 * k ≤ n1 := by omega) (hle : n1 + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧
      (((A ⋆ array (t := i32) a xs) ⋆ (Q ⋆ region (a + BitVec.ofNat 64 (4 * k)) (n1 - 4 * k))) ⋆
        region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => by
      have hp := sep_mono (fun _ h => region_to_array_i32 k (by omega) h)
        (reg_peel (n1 := 4 * k) (n2 := n1 - 4 * k) h1)
      simp only [sep_ex_l, sep_pure_l] at hp; exact hp) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1; exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_step_exact_i32 {A : Mem 64 → Prop} {a b : BitVec 64} (k n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 (4 * k) = b := by rfl) (hn : n = 4 * k + n2 := by omega)
    (hle : 4 * k + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ ((A ⋆ array (t := i32) a xs) ⋆ region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => region_to_array_i32 k (by omega) h1) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1; exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_step_exact_i64 {A : Mem 64 → Prop} {a b : BitVec 64} (k n2 n : Nat)
    {m : Mem 64} (hm : (A ⋆ region a n) m)
    (hb : a + BitVec.ofNat 64 (8 * k) = b := by rfl) (hn : n = 8 * k + n2 := by omega)
    (hle : 8 * k + n2 ≤ 2 ^ 64 := by omega) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ ((A ⋆ array64 a xs) ⋆ region b n2) m := by
  have hm1 := sep_mono_r (fun _ hr =>
    sep_mono (fun _ h1 => region_to_array64 k (by omega) h1) (reg_peel hr hb hn hle)) hm
  simp only [sep_ex_l, sep_ex_r, sep_pure_l, sep_pure_r] at hm1
  obtain ⟨xs, hl, hm2⟩ := hm1; exact ⟨xs, hl, sep_ac hm2⟩

private theorem peel_bytes_block (c : FullCfg) {m : Mem 64}
    (hm : region (c.hdr + BitVec.ofNat 64 1152) (c.avail - 1152) m) :
    ∃ vals wvals lmrk mrk ph ptgt pbst wbst : List (BitVec 8),
      vals.length = 2 * c.max_vars ∧ wvals.length = 2 * c.max_vars ∧
      lmrk.length = 2 * c.max_vars ∧ mrk.length = c.max_vars ∧ ph.length = c.max_vars ∧
      ptgt.length = c.max_vars ∧ pbst.length = c.max_vars ∧ wbst.length = c.max_vars ∧
      ((((array (t := i8) c.pVals vals ⋆ array (t := i8) c.pLitMark lmrk ⋆
          array (t := i8) c.pMark mrk) ⋆
         (array (t := i8) c.pWalkVals wvals ⋆ array (t := i8) c.pPhases ph ⋆
          array (t := i8) c.pPhasesTarget ptgt ⋆ array (t := i8) c.pPhasesBest pbst ⋆
          array (t := i8) c.pWalkBest wbst)) ⋆ c.padBytes) ⋆
        region c.pFlags (c.avail - (1152 + 3 * valsBytes c.max_vars +
          5 * markBytes c.max_vars))) m := by
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hfit := c.havail_fit; have hsz := c.hsize; have hfx := fullFixedBytes_lt c.hmaxv
  have hv := valsBytes_ge c.max_vars; have hmk := markBytes_ge c.max_vars
  have hfb : fullFixedBytes c.max_vars = 1472 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars + 80 * c.max_vars +
      8 * c.minDepth := rfl
  have hle : fullFixedBytes c.max_vars ≤ c.avail := by omega
  have h0 : ((emp ⋆ emp) ⋆ region c.pVals (c.avail - 1152)) m := by
    rw [emp_sep, emp_sep]; exact hm
  let vb := valsBytes c.max_vars; let mb := markBytes c.max_vars
  let rem1 := c.avail - 1152 - vb
  obtain ⟨vals, hv1, h1⟩ := peel_step_i8 (b := c.pWalkVals) (2 * c.max_vars) vb rem1
    (c.avail - 1152) h0 (by rfl) (by omega) hv (by omega)
  obtain ⟨wvals, hv2, h2⟩ := peel_step_i8 (b := c.pLitMark) (2 * c.max_vars) vb (rem1 - vb)
    rem1 h1 (by rfl) (by omega) hv (by omega)
  obtain ⟨lmrk, hv3, h3⟩ := peel_step_i8 (b := c.pMark) (2 * c.max_vars) vb (rem1 - 2 * vb)
    (rem1 - vb) h2 (by rfl) (by omega) hv (by omega)
  obtain ⟨mrk, hm1, h4⟩ := peel_step_i8 (b := c.pPhases) c.max_vars mb
    (rem1 - 2 * vb - mb) (rem1 - 2 * vb) h3 (by rfl) (by omega) hmk (by omega)
  obtain ⟨ph, hm2, h5⟩ := peel_step_i8 (b := c.pPhasesTarget) c.max_vars mb
    (rem1 - 2 * vb - 2 * mb) (rem1 - 2 * vb - mb) h4 (by rfl) (by omega) hmk (by omega)
  obtain ⟨ptgt, hm3, h6⟩ := peel_step_i8 (b := c.pPhasesBest) c.max_vars mb
    (rem1 - 2 * vb - 3 * mb) (rem1 - 2 * vb - 2 * mb) h5 (by rfl) (by omega) hmk (by omega)
  obtain ⟨pbst, hm4, h7⟩ := peel_step_i8 (b := c.pWalkBest) c.max_vars mb
    (rem1 - 2 * vb - 4 * mb) (rem1 - 2 * vb - 3 * mb) h6 (by rfl) (by omega) hmk (by omega)
  obtain ⟨wbst, hm5, h8⟩ := peel_step_i8 (b := c.pFlags) c.max_vars mb
    (c.avail - (1152 + 3 * vb + 5 * mb)) (rem1 - 2 * vb - 4 * mb) h7
    (by rfl) (by omega) hmk (by omega)
  simp only [emp_sep] at h8
  refine ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst, hv1, hv2, hv3, hm1, hm2, hm3, hm4, hm5, ?_⟩
  unfold FullCfg.padBytes; dsimp only [vb, mb] at h8
  exact sep_mono2 (sep_mono2 (fun _ h => sep_ac h)
    (fun _ h => by simp only [sep_assoc] at h ⊢; exact h)) (fun _ h => h) m h8

private theorem peel_u32_5_block (max_v k1 k2 k3 k4 k5 : Nat)
    (a1 a2 a3 a4 a5 b : BitVec 64) {rtot rnext : Nat} {m : Mem 64}
    (ha2 : a2 = a1 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha3 : a3 = a2 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha4 : a4 = a3 + BitVec.ofNat 64 (u32FullBytes max_v))
    (ha5 : a5 = a4 + BitVec.ofNat 64 (u32FullBytes max_v))
    (hb : b = a5 + BitVec.ofNat 64 (u32FullBytes max_v))
    (hm : region a1 rtot m)
    (hk1 : 4 * k1 ≤ u32FullBytes max_v := by omega)
    (hk2 : 4 * k2 ≤ u32FullBytes max_v := by omega)
    (hk3 : 4 * k3 ≤ u32FullBytes max_v := by omega)
    (hk4 : 4 * k4 ≤ u32FullBytes max_v := by omega)
    (hk5 : 4 * k5 ≤ u32FullBytes max_v := by omega)
    (hrem : 5 * u32FullBytes max_v + rnext = rtot := by omega)
    (hle : rtot ≤ 2 ^ 64 := by omega) :
    ∃ x1 x2 x3 x4 x5 : List (BitVec 32),
      x1.length = k1 ∧ x2.length = k2 ∧ x3.length = k3 ∧ x4.length = k4 ∧ x5.length = k5 ∧
      ((array (t := i32) a1 x1 ⋆ array (t := i32) a2 x2 ⋆ array (t := i32) a3 x3 ⋆
        array (t := i32) a4 x4 ⋆ array (t := i32) a5 x5) ⋆
       (region (a1 + BitVec.ofNat 64 (4 * k1)) (u32FullBytes max_v - 4 * k1) ⋆
        region (a2 + BitVec.ofNat 64 (4 * k2)) (u32FullBytes max_v - 4 * k2) ⋆
        region (a3 + BitVec.ofNat 64 (4 * k3)) (u32FullBytes max_v - 4 * k3) ⋆
        region (a4 + BitVec.ofNat 64 (4 * k4)) (u32FullBytes max_v - 4 * k4) ⋆
        region (a5 + BitVec.ofNat 64 (4 * k5)) (u32FullBytes max_v - 4 * k5)) ⋆
       region b rnext) m := by
  let ub := u32FullBytes max_v
  have h0 : ((emp ⋆ emp) ⋆ region a1 rtot) m := by rw [emp_sep, emp_sep]; exact hm
  obtain ⟨x1, hx1, h1⟩ := peel_step_i32 (b := a2) k1 ub (4 * ub + rnext) rtot h0
    ha2.symm (by omega) hk1 (by omega)
  obtain ⟨x2, hx2, h2⟩ := peel_step_i32 (b := a3) k2 ub (3 * ub + rnext) (4 * ub + rnext) h1
    ha3.symm (by omega) hk2 (by omega)
  obtain ⟨x3, hx3, h3⟩ := peel_step_i32 (b := a4) k3 ub (2 * ub + rnext) (3 * ub + rnext) h2
    ha4.symm (by omega) hk3 (by omega)
  obtain ⟨x4, hx4, h4⟩ := peel_step_i32 (b := a5) k4 ub (ub + rnext) (2 * ub + rnext) h3
    ha5.symm (by omega) hk4 (by omega)
  obtain ⟨x5, hx5, h5⟩ := peel_step_i32 (b := b) k5 ub rnext (ub + rnext) h4
    hb.symm (by omega) hk5 (by omega)
  simp only [emp_sep] at h5
  exact ⟨x1, x2, x3, x4, x5, hx1, hx2, hx3, hx4, hx5, sep_ac h5⟩

private theorem peel_tail_block (c : FullCfg) {m : Mem 64}
    (hm : region c.pWvec (c.avail - (1152 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars)) m) :
    ∃ (wvec repr wsort ws1 ws2 tmk trc : List (BitVec 32))
      (sc sig : List (BitVec 64))
      (mstk gu ll ar wstk del red ext sbuf : List (BitVec 32)),
      (wvec.length = 4 * c.max_vars ∧ repr.length = 2 * c.max_vars ∧
        wsort.length = 2 * c.max_vars ∧ ws1.length = 2 * c.max_vars ∧
        ws2.length = 2 * c.max_vars ∧ tmk.length = 2 * c.max_vars ∧
        trc.length = 2 * c.max_vars ∧ sc.length = c.max_vars ∧
        sig.length = c.max_vars ∧ mstk.length = 2 * c.minDepth ∧
        gu.length = 64 ∧ ll.length = 16 ∧ ar.length = c.arena_cap ∧
        wstk.length = c.wcap ∧ del.length = 3 * c.delayed_cap ∧
        red.length = c.red_cap ∧ ext.length = c.extend_cap ∧ sbuf.length = c.scratch_cap) ∧
      ((array (t := i32) c.pWvec wvec ⋆ array (t := i32) c.pRepr repr ⋆
        array (t := i32) c.pMinStk mstk ⋆
        array (t := i32) c.pArena ar ⋆ array (t := i32) c.pWstk wstk) ⋆
       ((array (t := i32) c.pWsort wsort ⋆ array (t := i32) c.pWorkStk1 ws1 ⋆
          array (t := i32) c.pWorkStk2 ws2 ⋆ array (t := i32) c.pTarjanMark tmk ⋆
          array (t := i32) c.pTarjanReach trc) ⋆
        (array64 c.pScore sc ⋆ array64 c.pSimSig sig ⋆
          array (t := i32) c.pGlueUsed gu ⋆ array (t := i32) c.pLastLearned ll) ⋆
        (array (t := i32) c.pDelayed del ⋆ array (t := i32) c.pRedRefs red ⋆
          array (t := i32) c.pExtendStk ext ⋆ array (t := i32) c.pScratchBuf sbuf)) ⋆
       region c.pSlack c.slack) m := by
  have hmx := c.hmaxv; have ha := c.harena; have hw := c.hwcap; have hd := c.hdel
  have hr := c.hred; have he := c.hext; have hs := c.hscr
  unfold dimacsBound at hmx ha hw hd hr he hs
  have hfit := c.havail_fit; have hsz := c.hsize; have hmd := fullMinDepthOf_le c.max_vars
  have hfb : fullFixedBytes c.max_vars = 1472 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars + 80 * c.max_vars +
      8 * c.minDepth := rfl
  have hslk : c.slack = c.avail - (fullFixedBytes c.max_vars + 4 * c.arena_cap + 4 * c.wcap +
      12 * c.delayed_cap + 4 * c.red_cap + 4 * c.extend_cap + 4 * c.scratch_cap) := rfl
  let r0 := c.avail - (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars +
    15 * u32FullBytes c.max_vars)
  have h0 : (emp ⋆ region c.pWvec r0) m := by rw [emp_sep]; exact hm
  obtain ⟨wvec, l1, h1⟩ := peel_step_exact_i32 (b := c.pRepr) (4 * c.max_vars)
    (r0 - 16 * c.max_vars) r0 h0 (by unfold FullCfg.pRepr; rw [show 4 * (4 * c.max_vars) =
      16 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨repr, l2, h2⟩ := peel_step_exact_i32 (b := c.pWsort) (2 * c.max_vars)
    (r0 - 24 * c.max_vars) (r0 - 16 * c.max_vars) h1 (by unfold FullCfg.pWsort; rw [show
      4 * (2 * c.max_vars) = 8 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨wsort, l3, h3⟩ := peel_step_exact_i32 (b := c.pWorkStk1) (2 * c.max_vars)
    (r0 - 32 * c.max_vars) (r0 - 24 * c.max_vars) h2 (by unfold FullCfg.pWorkStk1; rw [show
      4 * (2 * c.max_vars) = 8 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨ws1, l4, h4⟩ := peel_step_exact_i32 (b := c.pWorkStk2) (2 * c.max_vars)
    (r0 - 40 * c.max_vars) (r0 - 32 * c.max_vars) h3 (by unfold FullCfg.pWorkStk2; rw [show
      4 * (2 * c.max_vars) = 8 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨ws2, l5, h5⟩ := peel_step_exact_i32 (b := c.pTarjanMark) (2 * c.max_vars)
    (r0 - 48 * c.max_vars) (r0 - 40 * c.max_vars) h4 (by unfold FullCfg.pTarjanMark; rw [show
      4 * (2 * c.max_vars) = 8 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨tmk, l6, h6⟩ := peel_step_exact_i32 (b := c.pTarjanReach) (2 * c.max_vars)
    (r0 - 56 * c.max_vars) (r0 - 48 * c.max_vars) h5 (by unfold FullCfg.pTarjanReach; rw [show
      4 * (2 * c.max_vars) = 8 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨trc, l7, h7⟩ := peel_step_exact_i32 (b := c.pScore) (2 * c.max_vars)
    (r0 - 64 * c.max_vars) (r0 - 56 * c.max_vars) h6 (by unfold FullCfg.pScore; rw [show
      4 * (2 * c.max_vars) = 8 * c.max_vars by omega]) (by omega) (by omega)
  obtain ⟨sc, l8, h8⟩ := peel_step_exact_i64 (b := c.pSimSig) c.max_vars
    (r0 - 72 * c.max_vars) (r0 - 64 * c.max_vars) h7 rfl (by omega) (by omega)
  obtain ⟨sig, l9, h9⟩ := peel_step_exact_i64 (b := c.pMinStk) c.max_vars
    (r0 - 80 * c.max_vars) (r0 - 72 * c.max_vars) h8 rfl (by omega) (by omega)
  let r10 := r0 - 80 * c.max_vars
  obtain ⟨mstk, l10, h10⟩ := peel_step_exact_i32 (b := c.pGlueUsed) (2 * c.minDepth)
    (r10 - 8 * c.minDepth) r10 h9 (by unfold FullCfg.pGlueUsed; rw [show
      4 * (2 * c.minDepth) = 8 * c.minDepth by omega]) (by omega) (by omega)
  obtain ⟨gu, l11, h11⟩ := peel_step_exact_i32 (b := c.pLastLearned) 64
    (r10 - 8 * c.minDepth - 256) (r10 - 8 * c.minDepth) h10 rfl (by omega) (by omega)
  obtain ⟨ll, l12, h12⟩ := peel_step_exact_i32 (b := c.pArena) 16
    (r10 - 8 * c.minDepth - 320) (r10 - 8 * c.minDepth - 256) h11 rfl (by omega) (by omega)
  let r13 := r10 - 8 * c.minDepth - 320
  obtain ⟨ar, l13, h13⟩ := peel_step_exact_i32 (b := c.pWstk) c.arena_cap
    (r13 - 4 * c.arena_cap) r13 h12 rfl (by omega) (by omega)
  obtain ⟨wstk, l14, h14⟩ := peel_step_exact_i32 (b := c.pDelayed) c.wcap
    (r13 - 4 * c.arena_cap - 4 * c.wcap) (r13 - 4 * c.arena_cap) h13 rfl (by omega) (by omega)
  obtain ⟨del, l15, h15⟩ := peel_step_exact_i32 (b := c.pRedRefs) (3 * c.delayed_cap)
    (4 * c.red_cap + 4 * c.extend_cap + 4 * c.scratch_cap + c.slack)
    (r13 - 4 * c.arena_cap - 4 * c.wcap) h14 (by unfold FullCfg.pRedRefs; rw [show
      4 * (3 * c.delayed_cap) = 12 * c.delayed_cap by omega]) (by omega) (by omega)
  obtain ⟨red, l16, h16⟩ := peel_step_exact_i32 (b := c.pExtendStk) c.red_cap
    (4 * c.extend_cap + 4 * c.scratch_cap + c.slack)
    (4 * c.red_cap + 4 * c.extend_cap + 4 * c.scratch_cap + c.slack) h15 rfl (by omega) (by omega)
  obtain ⟨ext, l17, h17⟩ := peel_step_exact_i32 (b := c.pScratchBuf) c.extend_cap
    (4 * c.scratch_cap + c.slack) (4 * c.extend_cap + 4 * c.scratch_cap + c.slack)
    h16 rfl (by omega) (by omega)
  obtain ⟨sbuf, l18, h18⟩ := peel_step_exact_i32 (b := c.pSlack) c.scratch_cap c.slack
    (4 * c.scratch_cap + c.slack) h17 rfl (by omega) (by omega)
  refine ⟨wvec, repr, wsort, ws1, ws2, tmk, trc, sc, sig, mstk, gu, ll, ar, wstk, del, red,
    ext, sbuf, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩,
    ?_⟩
  simp only [emp_sep] at h18
  exact sep_mono2 (fun _ h => sep_ac h) (fun _ h => h) m h18

private theorem sep_assoc3_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := sep_ac h

private theorem full_avail_to_arrays (c : FullCfg) {m : Mem 64}
    (hm : region (c.hdr + BitVec.ofNat 64 1152) (c.avail - 1152) m) :
    ∃ a : FullInitArrs c, (FullCoreArrays c (initFullState c 0#64 0#64 0#64 a).core ⋆
      FullScratchArrays c (initFullState c 0#64 0#64 0#64 a).scratch ⋆ c.pad) m := by
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hfit := c.havail_fit; have hsz := c.hsize; have hfx := fullFixedBytes_lt c.hmaxv
  have hu4 := u32FullBytes_ge4 c.max_vars; have hu := u32FullBytes_ge c.max_vars
  have hfb : fullFixedBytes c.max_vars = 1472 + 3 * valsBytes c.max_vars +
      5 * markBytes c.max_vars + 15 * u32FullBytes c.max_vars + 80 * c.max_vars +
      8 * c.minDepth := rfl
  let ub := u32FullBytes c.max_vars
  let r15 := c.avail - (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars + 15 * ub)
  have h15le : 1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars + 15 * ub ≤ c.avail := by
    dsimp only [ub]; omega
  have hrem0_eq : c.avail - (1152 + 3 * valsBytes c.max_vars + 5 * markBytes c.max_vars) =
      15 * ub + r15 := by dsimp only [r15, ub]; omega
  have h15_264 : 15 * ub + r15 ≤ 2 ^ 64 := by dsimp only [r15]; omega
  have h10_264 : 10 * ub + r15 ≤ 2 ^ 64 := by omega
  have h5_264 : 5 * ub + r15 ≤ 2 ^ 64 := by omega
  have hrem15 : 5 * u32FullBytes c.max_vars + (10 * ub + r15) = 15 * ub + r15 := by
    dsimp only [ub]; omega
  have hrem10 : 5 * u32FullBytes c.max_vars + (5 * ub + r15) = 10 * ub + r15 := by
    dsimp only [ub]; omega
  obtain ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    hv1, hv2, hv3, hm1, hm2, hm3, hm4, hm5, h_b⟩ := peel_bytes_block c hm
  rw [hrem0_eq] at h_b
  have h_u1m := sep_mono_r (fun _ hr =>
    peel_u32_5_block c.max_vars c.max_vars c.max_vars c.max_vars c.max_vars c.max_vars
      c.pFlags c.pLevel c.pReason c.pTrail c.pTrailPos c.pTmp (rtot := 15 * ub + r15)
      (rnext := 10 * ub + r15) rfl rfl rfl rfl rfl hr hu4 hu4 hu4 hu4 hu4 hrem15 h15_264) h_b
  simp only [sep_ex_r, sep_pure_r] at h_u1m
  obtain ⟨fl, lvl, rsns, trl, tpos, lfl, llv, lrs, ltr, ltp, h_u1⟩ := h_u1m
  have h_u2m := sep_mono_r (fun _ hr =>
    peel_u32_5_block c.max_vars c.max_vars c.max_vars c.max_vars c.max_vars c.max_vars
      c.pTmp c.pHeap c.pPos c.pMinClr c.pShrinkStk c.pQPrev (rtot := 10 * ub + r15)
      (rnext := 5 * ub + r15) rfl rfl rfl rfl rfl hr hu4 hu4 hu4 hu4 hu4 hrem10 h10_264)
    (sep_assoc3_l h_u1)
  simp only [sep_ex_r, sep_pure_r] at h_u2m
  obtain ⟨tmp, hp, pos, mclr, shrk, ltmp, lhp, lps, lmc, lsh, h_u2⟩ := h_u2m
  have h_u3m := sep_mono_r (fun _ hr =>
    peel_u32_5_block c.max_vars c.max_vars c.max_vars c.max_vars (c.max_vars + 1) (c.max_vars + 1)
      c.pQPrev c.pQNext c.pQStamp c.pFrameTrail c.pFrameDec c.pWvec (rtot := 5 * ub + r15)
      (rnext := r15) rfl rfl rfl rfl rfl hr hu4 hu4 hu4 hu hu rfl h5_264)
    (sep_assoc3_l h_u2)
  simp only [sep_ex_r, sep_pure_r] at h_u3m
  obtain ⟨qp, qn, qs, ftrl, fdec, lqp, lqn, lqs, lft, lfd, h_u3⟩ := h_u3m
  have h_tlm := sep_mono_r (fun _ hr => peel_tail_block c hr) (sep_assoc3_l h_u3)
  simp only [sep_ex_r, sep_pure_r] at h_tlm
  obtain ⟨wvec, repr, wsort, ws1, ws2, tmk, trc, sc, sig, mstk, gu, ll, ar, wstk, del, red,
    ext, sbuf, ⟨lwv, lrp, lws, l1, l2, ltm, ltrc, lsc, lsg, lms, lgu, lll, lar, lwk, ldl, lrd,
      lex, lsb⟩, hm_comb⟩ := h_tlm
  let a : FullInitArrs c :=
    ⟨vals, lmrk, mrk, wvals, ph, ptgt, pbst, wbst, fl, lvl, rsns, trl, tpos, tmp, mclr, ftrl,
      fdec, wvec, repr, mstk, ar, wstk, hp, pos, shrk, qp, qn, qs, wsort, ws1, ws2, tmk, trc, sc,
      sig, gu, ll, del, red, ext, sbuf, ⟨hv1, hv3, hm1, hv2, hm2, hm3, hm4, hm5, lfl, llv, lrs,
      ltr, ltp, ltmp, lmc, lft, lfd, lwv, lrp, lms, lar, lwk, lhp, lps, lsh, lqp, lqn, lqs, lws,
      l1, l2, ltm, ltrc, lsc, lsg, lgu, lll, ldl, lrd, lex, lsb⟩⟩
  refine ⟨a, ?_⟩
  unfold FullCoreArrays FullCoreByteArrs FullCoreU32A FullCoreU32B FullCoreDynArrs
    FullScratchArrays FullScrByteArrs FullScrU32A FullScrWksArrs FullScrMetaArrs FullScrDynArrs
    FullCfg.pad FullCfg.padU32A FullCfg.padU32B FullCfg.padU32C
  exact sep_ac hm_comb

private def fullHdrTailWords (h : FullHdr) : List (BitVec 64) :=
  [ h.arena_cap, h.wcap, h.arena_len, h.wlen, h.values, h.mark, h.level, h.reason, h.trail,
    h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits, h.trail_end, h.propagated,
    h.cur_level, h.fuel, h.confl_ref, h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score, h.phases,
    h.min_stk, h.min_clr, h.heap_len, h.scinc, h.min_depth, h.min_clr_len, h.min_clr_full,
    h.rel_period, h.rel_limit, h.rel_wait, h.rel_u, h.rel_v, h.rel_trigger, h.conflicts,
    h.learned_lits, h.min_removed, h.trail_pos, h.q_prev, h.q_next, h.q_stamp, h.phases_target,
    h.phases_best, h.wsort, h.shrink_stk, h.red_refs, h.glue_used, h.red_cap, h.delayed_cap,
    h.delayed_len, h.wusable, h.arena_garbage, h.first_reducible, h.num_irred, h.num_redundant,
    h.num_binary, h.unflushed, h.probing, h.confl_type, h.confl_lit0, h.confl_lit1, h.stable,
    h.switched, h.mode_count, h.mode_confl_lim, h.mode_tick_lim, h.mode_saved_ticks,
    h.search_ticks, h.q_first, h.q_last, h.q_search_idx, h.q_search_stamp, h.q_cur_stamp,
    h.target_assigned, h.best_assigned, h.rephase_limit, h.rephased, h.reduce_limit, h.reductions,
    h.tier1, h.tier2, h.restarts, h.restart_limit, h.ema_fast_biased, h.ema_fast_exp,
    h.ema_slow_biased, h.ema_slow_exp, h.oom, h.max_vars, h.cur_vars, h.bva_cap, h.unassigned,
    h.flags, h.lit_mark, h.repr, h.sim_sig, h.frame_trail, h.frame_dec, h.work_stk1, h.work_stk2,
    h.tarjan_mark, h.tarjan_reach, h.walk_vals, h.walk_best, h.extend_stk, h.extend_cap,
    h.extend_len, h.scratch_buf, h.scratch_cap, h.last_learned, h.rng_state, h.chrono_levels,
    h.otfs_cnt, h.eager_sub_cnt, h.probe_limit, h.probings, h.elim_limit, h.eliminations,
    h.elim_bound, h.dense_mode, h.inconsistent, h.iterating, h.hbr_cnt, h.trans_cnt, h.viv_cnt,
    h.subst_cnt, h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt, h.bva_cnt, h.walk_cnt_stat,
    h.fwd_sub_cnt, h.fwd_str_cnt, h.ant_sz, h.res_sz ]

private theorem fullHdrAt_eq_dimacs_array64 (hp : BitVec 64) (h : FullHdr) :
    Eq (h.At hp) = (Eq (h.d.At hp) ⋆ array64 (hp + 32) (fullHdrTailWords h)) := by
  have hto : FullHdr.toBytes h = h.d.toBytes ++ bytesOf (t := i64) (fullHdrTailWords h) := by
    unfold FullHdr.toBytes KissatDimacs.toBytes fullHdrTailWords bytesOf toBits Ty.bytes Ty.size i64
    simp only [List.append_assoc]; rfl
  have hlen_w : (fullHdrTailWords h).length = 140 := rfl
  have hfit : 8 * (fullHdrTailWords h).length ≤ 2 ^ 64 := by rw [hlen_w]; decide
  have hlen_d := KissatDimacs.toBytes_length h.d
  have hsplit := FC.bytes_prefix hp (FullHdr.toBytes h) 32
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; decide)
  rw [hto, List.take_left' hlen_d, List.drop_left' hlen_d,
    show (BitVec.ofNat 64 32 : BitVec 64) = 32 from rfl] at hsplit
  rw [show Eq (h.At hp) = bytes hp (FullHdr.toBytes h) from rfl, hto, hsplit,
    show bytes hp h.d.toBytes = Eq (h.d.At hp) from rfl, array64_eq_array]
  congr 1; funext m; apply propext; constructor
  · intro hm; have hb := array_bytes (t := i64) (hp + 32) (fullHdrTailWords h) hfit
    change (bytesOf (t := i64) (fullHdrTailWords h)).At (hp + 32) = m at hm; rwa [hm] at hb
  · intro hm; exact (array_eq_bytesOf (t := i64) (hp + 32) _ hfit hm).symm

private theorem dimacsState_eq_At (p mv nc cur val : BitVec 64) :
    dimacsState p mv nc cur val =
      Eq (({ mv := mv, nc := nc, cur := cur, val := val : KissatDimacs }).At p) := by
  have hbytes :
      bytes64 [mv, nc, cur, val] =
        ({ mv := mv, nc := nc, cur := cur, val := val : KissatDimacs }).toBytes := by
    simp [bytes64, KissatDimacs.toBytes]
  have hbytesOf : bytesOf (t := i64) [mv, nc, cur, val] = bytes64 [mv, nc, cur, val] := by
    simp [bytesOf, bytes64, Ty.bytes, Ty.size, i64, toBits]
  funext m; apply propext; constructor
  · intro hm
    rw [dimacsState, array64_eq_array] at hm
    have heq := array_eq_bytesOf (t := i64) p [mv, nc, cur, val]
      (by simp [Ty.bytes, Ty.size, i64]) hm
    rw [hbytesOf, hbytes] at heq
    exact heq.symm
  · intro hm
    change ({ mv := mv, nc := nc, cur := cur, val := val : KissatDimacs }).At p = m at hm
    subst hm
    change array64 p [mv, nc, cur, val] _
    dsimp only [KissatDimacs.At]
    rw [← hbytes]
    exact array64_bytes p [mv, nc, cur, val] (by simp)

private theorem parseHeaderSpec_le (Γ : Env)
    (hHdr : ∀ a m Q X, Dimacs.Spec.kissatParseHeaderSpec a m Q X →
      Γ "kissat_parse_header" [i64, i64, i64] [.bool] a m Q X) :
    Γ.Has "kissat_parse_header" Spec.Dimacs.kissatParseHeaderSpec := by
  rintro ⟨cnf_ptr, cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnfBytes, R, rfl, hcfit, hm, hcont⟩
  refine hHdr _ m Q X ⟨d.mv, d.nc, d.cur, d.val, cnfBytes, R, rfl, hcfit, ?_, ?_⟩
  · rwa [dimacsState_eq_At]
  · cases hparse : parseHeader cnfBytes with
    | none =>
      rw [hparse] at hcont
      intro mv' nc' cur' val' m' hm'
      rw [dimacsState_eq_At] at hm'
      exact hcont ⟨mv', nc', cur', val'⟩ m' hm'
    | some val =>
      rcases val with ⟨mv, nc, rest⟩
      rw [hparse] at hcont
      intro j m' hmv hnc hj hdrop hm'
      rw [dimacsState_eq_At] at hm'
      exact hcont j m' hmv hnc hj hdrop hm'

private theorem initStateImpl_post_tail {Γ : Env}
    (hArenas : ∀ a m Q X, fullInitArenasSpec a m Q X →
      Γ "kissat_init_arenas" [i64, i64, i64, i64] [] a m Q X)
    (hInitHdr : ∀ a m Q X, fullInitHdrSpec a m Q X →
      Γ "kissat_init_header" [i64, i64, i64, i64] [] a m Q X)
    (hZt1 : ∀ a m Q X, fullZeroTables1Spec a m Q X → Γ "kissat_zero_tables_part1" [i64] [] a m Q X)
    (hZt2 : ∀ a m Q X, fullZeroTables2Spec a m Q X → Γ "kissat_zero_tables_part2" [i64] [] a m Q X)
    {cnf_ptr hdr_addr avail fuel max_v dc ec sc dn : BitVec 64}
    {cnfBytes rest : List UInt8} {R : Mem 64 → Prop} {mv nc j : Nat}
    {hd0 : FullHdr} {Q : Post [.bool]} {X : XPost} {m2 : Mem 64}
    (hfit : hdr_addr.toNat + avail.toNat < 2 ^ 64)
    (hd_eq : hd0.d = ⟨BitVec.ofNat 64 mv, BitVec.ofNat 64 nc,
      cnf_ptr + BitVec.ofNat 64 j, BitVec.ofNat 64 nc⟩)
    (hmv_bd : mv < dimacsBound) (hnc_bd : nc < dimacsBound)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : cnfBytes.drop j = rest)
    (hmv_le : mv ≤ max_v.toNat) (hmx_bd : max_v.toNat < 2 * dimacsBound)
    (hdc_bd : dc.toNat < dimacsBound) (hec_bd : ec.toNat < dimacsBound)
    (hsc_bd : sc.toNat < dimacsBound)
    (hsz_max : fullFixedBytes max_v.toNat + nc * 40 + 136 ≤ avail.toNat)
    (hdn_eq : dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat)
    (hdn_le : dn.toNat + 40 ≤ avail.toNat - fullFixedBytes max_v.toNat)
    (hm2 : (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).toBytes.At
        hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆ (region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆ R))) m2)
    (hQtrue : ∀ (c : FullCfg) (s : FullState) (j : Nat) (rest : List UInt8) (m' : Mem 64),
      c.hdr = hdr_addr → c.avail = avail.toNat → parseHeader cnfBytes = some (c.mv, c.nc, rest) →
      j ≤ cnfBytes.length → cnfBytes.drop j = rest → FullSparseInv c (shiftDownCnf CNF.empty) s →
      s.core.cur_vars = c.mv → s.core.d_cur = cnf_ptr + BitVec.ofNat 64 j →
      s.core.arena_len = 0 → s.core.wlen = 1 → s.core.trail_end = 0 →
      s.core.propagated = 0 → s.core.cur_level = 0 → s.core.fuel = fuel →
      s.core.unflushed = 0#64 → s.core.probing = 0#64 → s.core.min_clr_len = 0 →
      s.core.min_clr_full = 0#64 → s.core.oom = 0#64 → s.core.inconsistent = 0#64 →
      s.core.vals = List.replicate (2 * c.max_vars) 0#8 →
      s.core.wvec = List.replicate (4 * c.max_vars) 0#32 →
      s.core.mrk = List.replicate c.max_vars 0#8 →
      s.core.lit_mark = List.replicate (2 * c.max_vars) 0#8 →
      s.scratch.extend_len = 0 → (bytes cnf_ptr cnfBytes ⋆ FullMem c s ⋆ R) m' →
      Q (true, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
        (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v,
          Arg.var (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn),
          PUnit.unit)
        fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_header"
          (Arg.var hdr_addr, Arg.var (BitVec.ofNat 64 mv), Arg.var max_v, Arg.var fuel, PUnit.unit)
          fun _ =>
          Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1"
            (Arg.var hdr_addr, PUnit.unit)
            fun _ =>
            Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
              (Arg.var hdr_addr, PUnit.unit)
              fun _ => Expr.ret (Arg.imm true, PUnit.unit)) m2 := by
  let hd1 := ((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc
  let ws1 := fullHdrTailWords hd1
  have hhd1_d : hd1.d = hd0.d := by dsimp only [hd1]; cases hd0; rfl
  have hws1_len : ws1.length = 140 := rfl
  have h52_ws1 : ws1[52]? = some dc := by dsimp only [ws1, fullHdrTailWords, hd1]; cases hd0; rfl
  have h109_ws1 : ws1[109]? = some ec := by dsimp only [ws1, fullHdrTailWords, hd1]; cases hd0; rfl
  have h112_ws1 : ws1[112]? = some sc := by dsimp only [ws1, fullHdrTailWords, hd1]; cases hd0; rfl
  have h52_d : ws1[52]? = some (BitVec.ofNat 64 dc.toNat) := by
    rw [h52_ws1, bv_ofNat_toNat_eq dc]
  have h109_d : ws1[109]? = some (BitVec.ofNat 64 ec.toNat) := by
    rw [h109_ws1, bv_ofNat_toNat_eq ec]
  have h112_d : ws1[112]? = some (BitVec.ofNat 64 sc.toNat) := by
    rw [h112_ws1, bv_ofNat_toNat_eq sc]
  have hdm_eq : Eq (hd1.d.At hdr_addr) = dimacsState hdr_addr (BitVec.ofNat 64 mv)
      (BitVec.ofNat 64 nc) (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 nc) := by
    rw [hhd1_d, hd_eq]
    exact (dimacsState_eq_toBytes hdr_addr (BitVec.ofNat 64 mv) (BitVec.ofNat 64 nc)
      (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 nc)).symm
  have hm_arr : (array64 (hdr_addr + 32) ws1 ⋆ (region (hdr_addr + 1152#64) (avail.toNat - 1152) ⋆
      bytes cnf_ptr cnfBytes ⋆ dimacsState hdr_addr (BitVec.ofNat 64 mv) (BitVec.ofNat 64 nc)
      (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 nc) ⋆ R)) m2 := by
    change (Eq (hd1.At hdr_addr) ⋆ _) m2 at hm2
    rw [fullHdrAt_eq_dimacs_array64 hdr_addr hd1, hdm_eq] at hm2
    exact sep_ac hm2
  have hfx_lt : fullFixedBytes max_v.toNat < 2 ^ 64 :=
    Nat.lt_trans (fullFixedBytes_lt hmx_bd) (by decide)
  have hf_bv : (BitVec.ofNat 64 (fullFixedBytes max_v.toNat)).toNat =
      fullFixedBytes max_v.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfx_lt]
  have hrem_to : (avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat)).toNat =
      avail.toNat - fullFixedBytes max_v.toNat := by
    rw [BitVec.toNat_sub, hf_bv]; omega
  let adyn := avail - BitVec.ofNat 64 (fullFixedBytes max_v.toNat) - dn
  have hadyn_to : adyn.toNat = avail.toNat - fullFixedBytes max_v.toNat - dn.toNat := by
    dsimp only [adyn]; rw [BitVec.toNat_sub, hrem_to]; omega
  apply wp_call_of_spec; apply hArenas
  change fullInitArenasSpec (hdr_addr, hdr_addr, max_v, adyn, ()) m2 _ _
  refine ⟨ws1, dc.toNat, ec.toNat, sc.toNat, _, rfl, hws1_len, hmx_bd, hdc_bd, hec_bd, hsc_bd,
    h52_d, h109_d, h112_d, by rw [hadyn_to, hdn_eq]; omega, hm_arr, ?_⟩
  intro acap wcap rcap ws2 m3 hws2l hac hwc hrc hsum hwpos hws2 hm3
  rw [hadyn_to] at hsum hwpos
  have hwcap_pos : 1 ≤ wcap := hwpos (by omega)
  let c : FullCfg :=
    { hdr := hdr_addr, avail := avail.toNat, mv := mv, max_vars := max_v.toNat,
      bva_cap := max_v.toNat - mv, nc := nc, arena_cap := acap, wcap := wcap,
      delayed_cap := dc.toNat, red_cap := rcap, extend_cap := ec.toNat, scratch_cap := sc.toNat,
      hbva := by omega, hmv := hmv_bd, hmaxv := hmx_bd, hnc := hnc_bd, harena := hac,
      hwcap := hwc, hdel := hdc_bd, hred := hrc, hext := hec_bd, hscr := hsc_bd,
      havail_fit := hfit, hsize := by rw [hdn_eq] at hsum; omega }
  apply wp_call_of_spec; apply hInitHdr
  change fullInitHdrSpec (hdr_addr, BitVec.ofNat 64 mv, max_v, fuel, ()) m3 _ _
  have hws2_c := hws2 c rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨c, ws2, _, rfl, rfl, (bv_ofNat_toNat_eq max_v).symm, hws2l, fun s0 i hi => ?_, hm3, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold hdrTailWords HdrWordField.tailChunk0 HdrWordField.tailChunk1
      HdrWordField.tailChunk2 HdrWordField.tailChunk3
    repeat rcases hws2_c with ⟨h_, hws2_c⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro s_hdr m4 hcv hal hwl hte hpr hcl htl hfu hunf hpb hmcl hmcf hoom hdm hinc hel hm4
    have hm4a : (region (c.hdr + BitVec.ofNat 64 1152) (c.avail - 1152) ⋆
        (bytes cnf_ptr cnfBytes ⋆ dimacsState c.hdr (BitVec.ofNat 64 mv)
          (BitVec.ofNat 64 nc) (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 nc) ⋆
          array64 (c.hdr + 32) (hdrTailWords c s_hdr) ⋆ R)) m4 := sep_ac hm4
    have hm4b := sep_mono (fun _ h_reg => full_avail_to_arrays c h_reg) hm4a
    obtain ⟨arrs, hcomb⟩ := sep_ex_l.mp hm4b
    let s_pre : FullState :=
      { core := { s_hdr.core with
          d_cur := cnf_ptr + BitVec.ofNat 64 j, d_val := BitVec.ofNat 64 nc,
          vals := arrs.vals, lit_mark := arrs.lit_mark, mrk := arrs.mrk, flags := arrs.flags,
          lvl := arrs.lvl, rsns := arrs.rsns, trl := arrs.trl, trail_pos := arrs.trail_pos,
          tmp := arrs.tmp, min_clr := arrs.min_clr, frame_trail := arrs.frame_trail,
          frame_dec := arrs.frame_dec, wvec := arrs.wvec, repr := arrs.repr,
          min_stk := arrs.min_stk, arena := arrs.arena, wstk := arrs.wstk },
        scratch := { s_hdr.scratch with
          walk_vals := arrs.walk_vals, phases := arrs.phases, phases_target := arrs.phases_target,
          phases_best := arrs.phases_best, walk_best := arrs.walk_best, heap := arrs.heap,
          pos := arrs.pos, shrink_stk := arrs.shrink_stk, q_prev := arrs.q_prev,
          q_next := arrs.q_next, q_stamp := arrs.q_stamp, wsort := arrs.wsort,
          work_stk1 := arrs.work_stk1, work_stk2 := arrs.work_stk2,
          tarjan_mark := arrs.tarjan_mark, tarjan_reach := arrs.tarjan_reach,
          score := arrs.score, sim_sig := arrs.sim_sig, glue_used := arrs.glue_used,
          last_learned := arrs.last_learned, delayed := arrs.delayed, red_refs := arrs.red_refs,
          extend_stk := arrs.extend_stk, scratch_buf := arrs.scratch_buf } }
    have h_pre_ht : hdrTailWords c s_pre = hdrTailWords c s_hdr := by
      simp only [hdrTailWords, HdrWordField.tailChunk0, HdrWordField.tailChunk1,
        HdrWordField.tailChunk2, HdrWordField.tailChunk3, s_pre]
    have hm_pre_full : (FullMem c s_pre ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m4 := by
      change (FullCoreArrays c s_pre.core ⋆ FullScratchArrays c s_pre.scratch ⋆ c.pad ⋆ _) m4
        at hcomb
      unfold FullMem; rw [h_pre_ht]; exact sep_ac hcomb
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19,
      o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36, o37, o38,
      o39, o40, o41⟩ := arrs.ok
    have hlen_pre : s_pre.LengthsOk c :=
      ⟨⟨o1, o2, o3, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22,
        by simp [s_pre, hcv], by simp [s_pre, hcv]; omega, by simp [s_pre, hal],
        by simp [s_pre, hwl]; exact hwcap_pos, by simp [s_pre, hte],
        by simp [s_pre, hpr, hte], by simp [s_pre, htl], by simp [s_pre, hmcl]⟩,
       ⟨o4, o5, o6, o7, o8, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34,
        o35, o36, o37, o38, o39, o40, o41⟩⟩
    apply wp_call_of_spec; apply hZt1
    change fullZeroTables1Spec (c.hdr, ()) m4 _ _
    refine ⟨c, s_pre, bytes cnf_ptr cnfBytes ⋆ R, rfl, hlen_pre, hm_pre_full,
      fun wstk' mstk' repr' sc1 m5 hwstk' hmstk' hrepr' hsc1 hext1 hll1 hm5 => ?_⟩
    let s_1 : FullState :=
      { s_pre with
        core := { s_pre.core with
          vals := List.replicate (2 * c.max_vars) 0#8,
          lit_mark := List.replicate (2 * c.max_vars) 0#8,
          wvec := List.replicate (4 * c.max_vars) 0#32, wstk := wstk',
          min_stk := mstk', repr := repr' }
        scratch := sc1 }
    have hlen1 : s_1.LengthsOk c :=
      ⟨{ hlen_pre.core_ok with
          vals_len := by simp [s_1], lit_mark_len := by simp [s_1], wvec_len := by simp [s_1],
          repr_len := hrepr', min_stk_len := hmstk', wstk_len_arr := hwstk' }, hsc1⟩
    apply wp_call_of_spec; apply hZt2
    change fullZeroTables2Spec (c.hdr, ()) m5 _ _
    refine ⟨c, s_1, bytes cnf_ptr cnfBytes ⋆ R, rfl, hlen1, hm5,
      fun flags' fdec' sc2 m6 hfl' hfd' hsc2 hpres2 hm6 => ?_⟩
    dsimp only; rw [wp_ret]
    let s_2 : FullState :=
      { s_1 with
        core := { s_1.core with
          mrk := List.replicate c.max_vars 0#8, flags := flags',
          lvl := List.replicate c.max_vars 0#32, rsns := List.replicate c.max_vars 0xFFFFFFFF#32,
          frame_trail := List.replicate (c.max_vars + 1) 0#32, frame_dec := fdec' }
        scratch := sc2 }
    have hlen2 : s_2.LengthsOk c :=
      ⟨{ hlen1.core_ok with
          mrk_len := by simp [s_2], flags_len := hfl', lvl_len := by simp [s_2],
          rsns_len := by simp [s_2], frame_trail_len := by simp [s_2],
          frame_dec_len := hfd' }, hsc2⟩
    have hll2 : ∀ i < 8, s_2.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      intro i hi8; dsimp only [s_2]; rw [hpres2.1]; exact last_learned_getD_ff_of_zero hll1 i hi8
    have hext2 : s_2.scratch.extend_len = 0 := by
      dsimp only [s_2]; rw [hpres2.2, hext1]; exact hel
    have hinv2 := fullInv_init_sparse (F0 := shiftDownCnf CNF.empty) hlen2
      hinc hal rfl hte hcl (by simp [s_2]) rfl rfl rfl hll2 hext2 hdm
    rw [sep_comm_l, ← sep_assoc] at hm6
    exact hQtrue c s_2 j rest m6 rfl rfl hparse hj hdrop hinv2 hcv rfl hal hwl hte hpr hcl
      hfu hunf hpb hmcl hmcf hoom hinc rfl rfl rfl rfl hext2 hm6

theorem kissat_init_state_impl_shim (Γ : Env)
    (hHdr : ∀ a m Q X, Dimacs.Spec.kissatParseHeaderSpec a m Q X →
      Γ "kissat_parse_header" [i64, i64, i64] [.bool] a m Q X)
    (hFixed : ∀ a m Q X, fullFixedBytesSpec a m Q X → Γ "kissat_fixed_bytes" [i64] [i64] a m Q X)
    (hMaxV : ∀ a m Q X, fullCalcMaxVSpec a m Q X →
      Γ "kissat_calc_max_vars" [i64, i64, i64, i64] [i64] a m Q X)
    (hExt : ∀ a m Q X, fullCalcExtCapM5Spec a m Q X →
      Γ "kissat_calc_extend_cap" [i64] [i64] a m Q X)
    (hScr : ∀ a m Q X, fullCalcScrCapM5Spec a m Q X →
      Γ "kissat_calc_scratch_cap" [i64] [i64] a m Q X)
    (hArenas : ∀ a m Q X, fullInitArenasSpec a m Q X →
      Γ "kissat_init_arenas" [i64, i64, i64, i64] [] a m Q X)
    (hInitHdr : ∀ a m Q X, fullInitHdrSpec a m Q X →
      Γ "kissat_init_header" [i64, i64, i64, i64] [] a m Q X)
    (hZt1 : ∀ a m Q X, fullZeroTables1Spec a m Q X → Γ "kissat_zero_tables_part1" [i64] [] a m Q X)
    (hZt2 : ∀ a m Q X, fullZeroTables2Spec a m Q X →
      Γ "kissat_zero_tables_part2" [i64] [] a m Q X) :
    ∀ a m Q X, fullInitStateSpec a m Q X → Func.wp Γ kissat_init_state_impl_body a m Q X := by
  rintro ⟨cnf_ptr, cend, hdr_addr, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hcfit, hfit, h1152, hm, hQfalse, hQtrue⟩
  refine kissat_init_state_impl_wp_gen Γ (parseHeaderSpec_le Γ hHdr) hFixed hMaxV hExt hScr
    hcend hcfit hfit h1152 hm hQfalse ?_
  intro max_v dc ec sc dn mv nc j rest hd0 m2 hd_eq hmv hnc hparse hj hdrop hmv_le hmax_lt
    hdc hec hsc hsz_max hdn_eq hdn_le hm2
  exact initStateImpl_post_tail hArenas hInitHdr hZt1 hZt2 hfit hd_eq hmv hnc hparse hj hdrop
    hmv_le hmax_lt hdc hec hsc hsz_max hdn_eq hdn_le hm2 hQtrue

theorem kissat_init_state_shim (Γ : Env)
    (hInitM5 : ∀ a m Q X, fullInitStateSpec a m Q X →
      Γ "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool] a m Q X) :
    ∀ a m Q X, fullInitStateSpec a m Q X → Func.wp Γ kissat_init_state_body a m Q X :=
  kissat_init_state_wp_gen Γ fullInitStateSpec hInitM5

/-! ## 4. `kissat_init_workspace_shim` -/

private theorem sep_init_split {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C) ⋆ R) m) : (A ⋆ C ⋆ (B ⋆ R)) m := sep_ac h

private theorem sep_init_merge {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ R)) m) : (A ⋆ (B ⋆ C) ⋆ R) m := sep_ac h

private theorem sep_init_pull_ext {A F E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ F ⋆ (E ⋆ R)) m) : (E ⋆ (A ⋆ F ⋆ R)) m := sep_ac h

private theorem sep_init_pack {E A F R : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ F ⋆ R)) m) : ((E ⋆ F) ⋆ (A ⋆ R)) m := sep_ac h

private theorem sep_init_unpack {H A R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ R)) m) : (A ⋆ H ⋆ R) m := sep_ac h

private theorem mem_init_ext_fit : 8 * fullM6ExtWords ≤ 2 ^ 64 := by
  unfold fullM6ExtWords; decide

theorem kissat_init_workspace_shim (Γ : Env)
    (hInitState : ∀ a m Q X, Proof.Internal.Spec.fullInitStateSpec a m Q X →
      Γ "kissat_init_state" [i64, i64, i64, i64, i64] [.bool] a m Q X)
    (hHdrInit : ∀ a m Q X, m6HdrInitSpec a m Q X → Γ "kissat_tiers_init" [i64] [] a m Q X) :
    ∀ a m Q X, Proof.Internal.Spec.fullM6MemInitExactSpec a m Q X →
      Func.wp Γ kissat_init_workspace_body a m Q X := by
  rintro ⟨cnf_ptr, cend, work_base, avail, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, R, hcend, hfit, hwfit, hm, hFail, hOk⟩
  refine Proofs.Internal.kissat_init_workspace_wp_gen Γ hwfit hm
    (fun hlt => hFail m hm (Or.inl hlt)) fun hge3456 hhdr_to hsub_eq hreg hsplit => ?_
  have hav_le : avail.toNat ≤ 2 ^ 64 := Nat.le_of_lt avail.isLt
  have hsum_av : fullM6ExtBytes + (avail.toNat - fullM6ExtBytes) = avail.toNat :=
    Nat.add_sub_of_le (Nat.le_trans (by decide : fullM6ExtBytes ≤ fullM6HdrTotalBytes) hge3456)
  have hhdr_bv : work_base + (2304 : BitVec 64) = work_base + BitVec.ofNat 64 fullM6ExtBytes := by
    unfold fullM6ExtBytes; rfl
  rw [show (2304 : Nat) = fullM6ExtBytes from rfl] at hhdr_to hsub_eq hreg hsplit
  apply wp_call_of_spec; apply hInitState
  change fullInitStateSpec (cnf_ptr, cend, work_base + 2304, avail - 2304, fuel, ()) m _ _
  have hex_b : fullM6ExtBytes = 2304 := by unfold fullM6ExtBytes; decide
  refine ⟨cnfBytes, region work_base fullM6ExtBytes ⋆ R, hcend, hfit,
    by rw [hhdr_to, hsub_eq, Nat.add_assoc, hsum_av]; exact hwfit,
    by rw [hsub_eq]; omega, hsplit, ?_, ?_⟩
  · intro m1 hm1 hfail1
    refine wp_jnz_of (fun hc => by cases hc) (fun _ => ?_)
    rw [wp_ret]
    have hre : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m1 := by
      have hm2 : (bytes cnf_ptr cnfBytes ⋆ (region work_base fullM6ExtBytes ⋆
          region (work_base + BitVec.ofNat 64 fullM6ExtBytes) (avail.toNat - fullM6ExtBytes)) ⋆
          R) m1 := by rw [hsub_eq, hhdr_bv] at hm1; exact sep_init_merge hm1
      rw [region_merge_eq (a := work_base) (n1 := fullM6ExtBytes)
        (n2 := avail.toNat - fullM6ExtBytes) (n := avail.toNat) hsum_av hav_le] at hm2
      exact hm2
    exact hFail m1 hre (Or.inr fun mv nc rest hp => by
      have := hfail1 mv nc rest hp; rwa [hsub_eq] at this)
  · intro c s j rest m1 hchdr hcavail hparse hj hdrop hsp hcv hdcur hal hwl hte hpr hcl
      hfu _ hprob _ _ hoom hinc hvals hwvec _ _ _ hm1
    have hcfg : FullM6HdrCfgOk c := by
      unfold FullM6HdrCfgOk; rw [hchdr, hhdr_to]; exact Nat.le_add_left ..
    have hwa : m6ExtAddr c.hdr = work_base := by rw [hchdr]; exact m6ExtAddr_of_add_imm work_base
    have hm1' : (region work_base (8 * fullM6ExtWords) ⋆
        (bytes cnf_ptr cnfBytes ⋆ FullMem c s ⋆ R)) m1 := by
      have h0 := sep_init_pull_ext hm1
      simpa only [show fullM6ExtBytes = 8 * fullM6ExtWords from rfl] using h0
    have hm2 := sep_mono (fun _ (hr : region work_base (8 * fullM6ExtWords) _) =>
      region_to_array64 fullM6ExtWords mem_init_ext_fit hr) hm1'
    obtain ⟨ext0, hm3⟩ := sep_ex_l.mp hm2
    obtain ⟨hext0_len, hm4⟩ := sep_pure_l.mp hm3
    have hm_ext : (FullM6HdrMem c ext0 s ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m1 := by
      have h1 : (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆
          (bytes cnf_ptr cnfBytes ⋆ FullMem c s ⋆ R)) m1 := by
        rw [hwa]; exact hm4
      unfold FullM6HdrMem; exact sep_init_pack h1
    refine wp_jnz_of (fun _ => ?_) (fun hc => by cases hc)
    apply wp_call_of_spec; apply hHdrInit
    change m6HdrInitSpec (work_base + 2304, ()) m1 _ _
    refine ⟨c, ext0, s, bytes cnf_ptr cnfBytes ⋆ R, hchdr.symm, hcfg, hext0_len,
      hsp.lengths, hm_ext, fun ext1 m2 hinit1 hm2 => ?_⟩
    dsimp only; rw [wp_ret, ← hchdr]
    exact hOk c ext1 s j rest m2 (hchdr.trans hhdr_bv) (by rwa [hsub_eq] at hcavail) hcfg
      hinit1 hparse hj hdrop ⟨hcfg, hinit1.toOk, hsp⟩ hcv hdcur hal hwl hte hpr hcl hfu
      hoom hinc hprob hvals hwvec (sep_init_unpack hm2)

end LeanQbe.T.Examples.Kissat.Proof.Internal.Shim