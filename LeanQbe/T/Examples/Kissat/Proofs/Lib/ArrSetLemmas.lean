/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetSimpAttr
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Per-Tag Kissat `ArrSet` Rewrite Pack (`Proofs.Lib.ArrSetLemmas`)

Per-tag `rfl` rewrite lemmas for all `41` `ArrayFieldTag` constructors across
`ArrayFieldTag.ptr`, `ArrayFieldTag.elemTy`, `ArrVals.get`, `ArrVals.set`, `arrAtom`, and
`expectedArrLen`, registered under `@[arrset_simp]` so `simp only [..., arrset_simp]` never
synthesizes 41-arm matcher `congr_eq_*` equations into downstream `.olean` artifacts.
-/

set_option autoImplicit false

attribute [arrset_simp] LeanQbe.T.Examples.Kissat.Spec.ArrVals.coe_eq_get

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

public theorem densePropArrs_nodup : densePropArrs.Nodup := by decide
public theorem denseUnitArrs_nodup : denseUnitArrs.Nodup := by decide
public theorem resumeSparseArrs_nodup : resumeSparseArrs.Nodup := by decide
public theorem enterDenseArrs_nodup : enterDenseArrs.Nodup := by decide

public theorem expectedArrLen_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') (a : ArrayFieldTag) :
    expectedArrLen h' a = expectedArrLen h a := by
  cases a <;> first
    | rfl
    | exact congrArg (fun c : FullHdrCfg => c.max_vars.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => 2 * c.max_vars.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.max_vars.toNat + 1) hc
    | exact congrArg (fun c : FullHdrCfg => 4 * c.max_vars.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => 2 * c.min_depth.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.arena_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.wcap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => 3 * c.delayed_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.red_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.extend_cap.toNat) hc
    | exact congrArg (fun c : FullHdrCfg => c.scratch_cap.toNat) hc

public theorem Level0WitnessInv.lvl_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
  hw.vals_lvl_zero _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

public theorem Level0WitnessInv.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hw.vals_level0_sound _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

public theorem Level0WitnessInv.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

public theorem CoreWitnessInv.lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat) :
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat :=
  hw.vals_lvl_le _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi)

public theorem CoreWitnessInv.level0_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.trail[i]?.getD 0#32).toNat]) :=
  hw.vals_level0_sound _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

public theorem CoreWitnessInv.level0_rsn_none {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (i : Nat) (hi : i < h.trail_end.toNat)
    (hl0 : (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) :
    vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt i hi) (hw.trail_vals_true i hi) hl0

namespace DenseHdrFrame

public theorem refl (h : FullHdr) : DenseHdrFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : DenseHdrFrame h₁ h₂) (h₂₃ : DenseHdrFrame h₂ h₃) : DenseHdrFrame h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.tmp_len.trans h₁₂.tmp_len,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.extend_len.trans h₁₂.extend_len,
   h₂₃.delayed_len.trans h₁₂.delayed_len, h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

end DenseHdrFrame

namespace DensePropFrame

public theorem refl (h : FullHdr) (vs : ArrVals) : DensePropFrame h h vs vs :=
  ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

public theorem trans {h₁ h₂ h₃ : FullHdr} {vs₁ vs₂ vs₃ : ArrVals}
    (h₁₂ : DensePropFrame h₁ h₂ vs₁ vs₂) (h₂₃ : DensePropFrame h₂ h₃ vs₂ vs₃) :
    DensePropFrame h₁ h₃ vs₁ vs₃ :=
  ⟨h₁₂.hdr.trans h₂₃.hdr, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible, h₂₃.wlen.trans h₁₂.wlen,
   h₂₃.fuel.trans h₁₂.fuel, h₂₃.dense_mode.trans h₁₂.dense_mode,
   h₂₃.watch_vec.trans h₁₂.watch_vec, h₂₃.watch_stk.trans h₁₂.watch_stk,
   h₂₃.arena_refs.trans h₁₂.arena_refs,
   fun idx hi => (h₂₃.arena_tail idx (h₁₂.arena_len ▸ hi)).trans (h₁₂.arena_tail idx hi)⟩

end DensePropFrame

/-- Project `OccCountOk` directly from `DenseHdrBounds`, `ArrLensOk`, and `WatchStackLayout`. -/
public theorem occCountOk_of_layout {h : FullHdr} {wvec wstk : List (BitVec 32)} {lit : BitVec 32}
    (hb : DenseHdrBounds h) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hws : wstk.length = h.wcap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk) :
    OccCountOk wvec wstk lit := by
  have hmx := hb.max_vars_lt
  have hwc := hb.wcap_lt
  unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le
  have hwl := hb.wlen_le
  have hbd := hlay.bounds lit.toNat hlit
  exact ⟨by omega, by omega, by omega, by omega⟩

public theorem xor1_lt_two_mul {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    have h1 : Nat.testBit 1 (1 + k) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl
    simp [h1]
  omega

/-- Project `Level0WitnessInv` from `CoreWitnessInv` when `h.cur_level = 0#64`. -/
public theorem CoreWitnessInv.toLevel0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) : Level0WitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  refine
    { cur_level_zero := hl0
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := fun l hl h1 => Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl h1)
      vals_level0_sound := fun l hl h1 =>
        hw.vals_level0_sound l hl h1 (Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl h1))
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 =>
        hw.vals_level0_rsn_none l hl h1 (Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl h1))
      srch_ok := hw.srch_ok }


/-- Lift `Level0WitnessInv` to `CoreWitnessInv` (no `frame_trail[0]` side condition: the
`CoreWitnessInv.frame_trail_{lt,mono}` fields are guarded at level `0`). -/
public theorem Level0WitnessInv.toCore0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hw.cur_level_zero]; rfl
  refine
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by omega
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := fun l hl h1 hpos => by
        have := hw.vals_lvl_zero l hl h1; omega
      vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1]; omega
      dec_earliest := fun _ j _ hj _ hpos => by
        have := hw.lvl_zero j hj; omega
      levels_inhabited := fun L h1 hle => by omega
      vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun L h1 hL => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      srch_ok := hw.srch_ok }

end LeanQbe.T.Examples.Kissat.Spec.Dense

namespace LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

@[arrset_simp] public theorem ptr_values (h : FullHdr) : ptr h .values = h.values := rfl
@[arrset_simp] public theorem ptr_lit_mark (h : FullHdr) : ptr h .lit_mark = h.lit_mark := rfl
@[arrset_simp] public theorem ptr_mark (h : FullHdr) : ptr h .mark = h.mark := rfl
@[arrset_simp] public theorem ptr_flags (h : FullHdr) : ptr h .flags = h.flags := rfl
@[arrset_simp] public theorem ptr_level (h : FullHdr) : ptr h .level = h.level := rfl
@[arrset_simp] public theorem ptr_reason (h : FullHdr) : ptr h .reason = h.reason := rfl
@[arrset_simp] public theorem ptr_trail (h : FullHdr) : ptr h .trail = h.trail := rfl
@[arrset_simp] public theorem ptr_trail_pos (h : FullHdr) : ptr h .trail_pos = h.trail_pos := rfl
@[arrset_simp] public theorem ptr_tmp_lits (h : FullHdr) : ptr h .tmp_lits = h.tmp_lits := rfl
@[arrset_simp] public theorem ptr_min_clr (h : FullHdr) : ptr h .min_clr = h.min_clr := rfl
@[arrset_simp] public theorem ptr_frame_trail (h : FullHdr) :
    ptr h .frame_trail = h.frame_trail := rfl
@[arrset_simp] public theorem ptr_frame_dec (h : FullHdr) : ptr h .frame_dec = h.frame_dec := rfl
@[arrset_simp] public theorem ptr_watch_vec (h : FullHdr) : ptr h .watch_vec = h.watch_vec := rfl
@[arrset_simp] public theorem ptr_repr (h : FullHdr) : ptr h .repr = h.repr := rfl
@[arrset_simp] public theorem ptr_min_stk (h : FullHdr) : ptr h .min_stk = h.min_stk := rfl
@[arrset_simp] public theorem ptr_arena (h : FullHdr) : ptr h .arena = h.arena := rfl
@[arrset_simp] public theorem ptr_watch_stk (h : FullHdr) : ptr h .watch_stk = h.watch_stk := rfl
@[arrset_simp] public theorem ptr_walk_vals (h : FullHdr) : ptr h .walk_vals = h.walk_vals := rfl
@[arrset_simp] public theorem ptr_phases (h : FullHdr) : ptr h .phases = h.phases := rfl
@[arrset_simp] public theorem ptr_phases_target (h : FullHdr) :
    ptr h .phases_target = h.phases_target := rfl
@[arrset_simp] public theorem ptr_phases_best (h : FullHdr) :
    ptr h .phases_best = h.phases_best := rfl
@[arrset_simp] public theorem ptr_walk_best (h : FullHdr) : ptr h .walk_best = h.walk_best := rfl
@[arrset_simp] public theorem ptr_heap (h : FullHdr) : ptr h .heap = h.heap := rfl
@[arrset_simp] public theorem ptr_pos (h : FullHdr) : ptr h .pos = h.pos := rfl
@[arrset_simp] public theorem ptr_shrink_stk (h : FullHdr) : ptr h .shrink_stk = h.shrink_stk := rfl
@[arrset_simp] public theorem ptr_q_prev (h : FullHdr) : ptr h .q_prev = h.q_prev := rfl
@[arrset_simp] public theorem ptr_q_next (h : FullHdr) : ptr h .q_next = h.q_next := rfl
@[arrset_simp] public theorem ptr_q_stamp (h : FullHdr) : ptr h .q_stamp = h.q_stamp := rfl
@[arrset_simp] public theorem ptr_wsort (h : FullHdr) : ptr h .wsort = h.wsort := rfl
@[arrset_simp] public theorem ptr_work_stk1 (h : FullHdr) : ptr h .work_stk1 = h.work_stk1 := rfl
@[arrset_simp] public theorem ptr_work_stk2 (h : FullHdr) : ptr h .work_stk2 = h.work_stk2 := rfl
@[arrset_simp] public theorem ptr_tarjan_mark (h : FullHdr) :
    ptr h .tarjan_mark = h.tarjan_mark := rfl
@[arrset_simp] public theorem ptr_tarjan_reach (h : FullHdr) :
    ptr h .tarjan_reach = h.tarjan_reach := rfl
@[arrset_simp] public theorem ptr_score (h : FullHdr) : ptr h .score = h.score := rfl
@[arrset_simp] public theorem ptr_sim_sig (h : FullHdr) : ptr h .sim_sig = h.sim_sig := rfl
@[arrset_simp] public theorem ptr_glue_used (h : FullHdr) : ptr h .glue_used = h.glue_used := rfl
@[arrset_simp] public theorem ptr_last_learned (h : FullHdr) :
    ptr h .last_learned = h.last_learned := rfl
@[arrset_simp] public theorem ptr_delayed (h : FullHdr) : ptr h .delayed = h.delayed := rfl
@[arrset_simp] public theorem ptr_red_refs (h : FullHdr) : ptr h .red_refs = h.red_refs := rfl
@[arrset_simp] public theorem ptr_extend_stk (h : FullHdr) : ptr h .extend_stk = h.extend_stk := rfl
@[arrset_simp] public theorem ptr_scratch_buf (h : FullHdr) :
    ptr h .scratch_buf = h.scratch_buf := rfl

@[arrset_simp] public theorem elemTy_values : elemTy .values = i8 := rfl
@[arrset_simp] public theorem elemTy_lit_mark : elemTy .lit_mark = i8 := rfl
@[arrset_simp] public theorem elemTy_mark : elemTy .mark = i8 := rfl
@[arrset_simp] public theorem elemTy_flags : elemTy .flags = i32 := rfl
@[arrset_simp] public theorem elemTy_level : elemTy .level = i32 := rfl
@[arrset_simp] public theorem elemTy_reason : elemTy .reason = i32 := rfl
@[arrset_simp] public theorem elemTy_trail : elemTy .trail = i32 := rfl
@[arrset_simp] public theorem elemTy_trail_pos : elemTy .trail_pos = i32 := rfl
@[arrset_simp] public theorem elemTy_tmp_lits : elemTy .tmp_lits = i32 := rfl
@[arrset_simp] public theorem elemTy_min_clr : elemTy .min_clr = i32 := rfl
@[arrset_simp] public theorem elemTy_frame_trail : elemTy .frame_trail = i32 := rfl
@[arrset_simp] public theorem elemTy_frame_dec : elemTy .frame_dec = i32 := rfl
@[arrset_simp] public theorem elemTy_watch_vec : elemTy .watch_vec = i32 := rfl
@[arrset_simp] public theorem elemTy_repr : elemTy .repr = i32 := rfl
@[arrset_simp] public theorem elemTy_min_stk : elemTy .min_stk = i32 := rfl
@[arrset_simp] public theorem elemTy_arena : elemTy .arena = i32 := rfl
@[arrset_simp] public theorem elemTy_watch_stk : elemTy .watch_stk = i32 := rfl
@[arrset_simp] public theorem elemTy_walk_vals : elemTy .walk_vals = i8 := rfl
@[arrset_simp] public theorem elemTy_phases : elemTy .phases = i8 := rfl
@[arrset_simp] public theorem elemTy_phases_target : elemTy .phases_target = i8 := rfl
@[arrset_simp] public theorem elemTy_phases_best : elemTy .phases_best = i8 := rfl
@[arrset_simp] public theorem elemTy_walk_best : elemTy .walk_best = i8 := rfl
@[arrset_simp] public theorem elemTy_heap : elemTy .heap = i32 := rfl
@[arrset_simp] public theorem elemTy_pos : elemTy .pos = i32 := rfl
@[arrset_simp] public theorem elemTy_shrink_stk : elemTy .shrink_stk = i32 := rfl
@[arrset_simp] public theorem elemTy_q_prev : elemTy .q_prev = i32 := rfl
@[arrset_simp] public theorem elemTy_q_next : elemTy .q_next = i32 := rfl
@[arrset_simp] public theorem elemTy_q_stamp : elemTy .q_stamp = i32 := rfl
@[arrset_simp] public theorem elemTy_wsort : elemTy .wsort = i32 := rfl
@[arrset_simp] public theorem elemTy_work_stk1 : elemTy .work_stk1 = i32 := rfl
@[arrset_simp] public theorem elemTy_work_stk2 : elemTy .work_stk2 = i32 := rfl
@[arrset_simp] public theorem elemTy_tarjan_mark : elemTy .tarjan_mark = i32 := rfl
@[arrset_simp] public theorem elemTy_tarjan_reach : elemTy .tarjan_reach = i32 := rfl
@[arrset_simp] public theorem elemTy_score : elemTy .score = i64 := rfl
@[arrset_simp] public theorem elemTy_sim_sig : elemTy .sim_sig = i64 := rfl
@[arrset_simp] public theorem elemTy_glue_used : elemTy .glue_used = i32 := rfl
@[arrset_simp] public theorem elemTy_last_learned : elemTy .last_learned = i32 := rfl
@[arrset_simp] public theorem elemTy_delayed : elemTy .delayed = i32 := rfl
@[arrset_simp] public theorem elemTy_red_refs : elemTy .red_refs = i32 := rfl
@[arrset_simp] public theorem elemTy_extend_stk : elemTy .extend_stk = i32 := rfl
@[arrset_simp] public theorem elemTy_scratch_buf : elemTy .scratch_buf = i32 := rfl

end LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag

namespace LeanQbe.T.Examples.Kissat.Spec.ArrVals

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

@[arrset_simp] public theorem get_values (vs : ArrVals) : vs.get .values = vs.values := rfl
@[arrset_simp] public theorem get_lit_mark (vs : ArrVals) : vs.get .lit_mark = vs.lit_mark := rfl
@[arrset_simp] public theorem get_mark (vs : ArrVals) : vs.get .mark = vs.mark := rfl
@[arrset_simp] public theorem get_flags (vs : ArrVals) : vs.get .flags = vs.flags := rfl
@[arrset_simp] public theorem get_level (vs : ArrVals) : vs.get .level = vs.level := rfl
@[arrset_simp] public theorem get_reason (vs : ArrVals) : vs.get .reason = vs.reason := rfl
@[arrset_simp] public theorem get_trail (vs : ArrVals) : vs.get .trail = vs.trail := rfl
@[arrset_simp] public theorem get_trail_pos (vs : ArrVals) : vs.get .trail_pos = vs.trail_pos := rfl
@[arrset_simp] public theorem get_tmp_lits (vs : ArrVals) : vs.get .tmp_lits = vs.tmp_lits := rfl
@[arrset_simp] public theorem get_min_clr (vs : ArrVals) : vs.get .min_clr = vs.min_clr := rfl
@[arrset_simp] public theorem get_frame_trail (vs : ArrVals) :
    vs.get .frame_trail = vs.frame_trail := rfl
@[arrset_simp] public theorem get_frame_dec (vs : ArrVals) : vs.get .frame_dec = vs.frame_dec := rfl
@[arrset_simp] public theorem get_watch_vec (vs : ArrVals) : vs.get .watch_vec = vs.watch_vec := rfl
@[arrset_simp] public theorem get_repr (vs : ArrVals) : vs.get .repr = vs.repr := rfl
@[arrset_simp] public theorem get_min_stk (vs : ArrVals) : vs.get .min_stk = vs.min_stk := rfl
@[arrset_simp] public theorem get_arena (vs : ArrVals) : vs.get .arena = vs.arena := rfl
@[arrset_simp] public theorem get_watch_stk (vs : ArrVals) : vs.get .watch_stk = vs.watch_stk := rfl
@[arrset_simp] public theorem get_walk_vals (vs : ArrVals) : vs.get .walk_vals = vs.walk_vals := rfl
@[arrset_simp] public theorem get_phases (vs : ArrVals) : vs.get .phases = vs.phases := rfl
@[arrset_simp] public theorem get_phases_target (vs : ArrVals) :
    vs.get .phases_target = vs.phases_target := rfl
@[arrset_simp] public theorem get_phases_best (vs : ArrVals) :
    vs.get .phases_best = vs.phases_best := rfl
@[arrset_simp] public theorem get_walk_best (vs : ArrVals) : vs.get .walk_best = vs.walk_best := rfl
@[arrset_simp] public theorem get_heap (vs : ArrVals) : vs.get .heap = vs.heap := rfl
@[arrset_simp] public theorem get_pos (vs : ArrVals) : vs.get .pos = vs.pos := rfl
@[arrset_simp] public theorem get_shrink_stk (vs : ArrVals) :
    vs.get .shrink_stk = vs.shrink_stk := rfl
@[arrset_simp] public theorem get_q_prev (vs : ArrVals) : vs.get .q_prev = vs.q_prev := rfl
@[arrset_simp] public theorem get_q_next (vs : ArrVals) : vs.get .q_next = vs.q_next := rfl
@[arrset_simp] public theorem get_q_stamp (vs : ArrVals) : vs.get .q_stamp = vs.q_stamp := rfl
@[arrset_simp] public theorem get_wsort (vs : ArrVals) : vs.get .wsort = vs.wsort := rfl
@[arrset_simp] public theorem get_work_stk1 (vs : ArrVals) : vs.get .work_stk1 = vs.work_stk1 := rfl
@[arrset_simp] public theorem get_work_stk2 (vs : ArrVals) : vs.get .work_stk2 = vs.work_stk2 := rfl
@[arrset_simp] public theorem get_tarjan_mark (vs : ArrVals) :
    vs.get .tarjan_mark = vs.tarjan_mark := rfl
@[arrset_simp] public theorem get_tarjan_reach (vs : ArrVals) :
    vs.get .tarjan_reach = vs.tarjan_reach := rfl
@[arrset_simp] public theorem get_score (vs : ArrVals) : vs.get .score = vs.score := rfl
@[arrset_simp] public theorem get_sim_sig (vs : ArrVals) : vs.get .sim_sig = vs.sim_sig := rfl
@[arrset_simp] public theorem get_glue_used (vs : ArrVals) : vs.get .glue_used = vs.glue_used := rfl
@[arrset_simp] public theorem get_last_learned (vs : ArrVals) :
    vs.get .last_learned = vs.last_learned := rfl
@[arrset_simp] public theorem get_delayed (vs : ArrVals) : vs.get .delayed = vs.delayed := rfl
@[arrset_simp] public theorem get_red_refs (vs : ArrVals) : vs.get .red_refs = vs.red_refs := rfl
@[arrset_simp] public theorem get_extend_stk (vs : ArrVals) :
    vs.get .extend_stk = vs.extend_stk := rfl
@[arrset_simp] public theorem get_scratch_buf (vs : ArrVals) :
    vs.get .scratch_buf = vs.scratch_buf := rfl

@[arrset_simp] public theorem set_values (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .values xs = { vs with values := xs } := rfl
@[arrset_simp] public theorem set_lit_mark (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .lit_mark xs = { vs with lit_mark := xs } := rfl
@[arrset_simp] public theorem set_mark (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .mark xs = { vs with mark := xs } := rfl
@[arrset_simp] public theorem set_flags (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .flags xs = { vs with flags := xs } := rfl
@[arrset_simp] public theorem set_level (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .level xs = { vs with level := xs } := rfl
@[arrset_simp] public theorem set_reason (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .reason xs = { vs with reason := xs } := rfl
@[arrset_simp] public theorem set_trail (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .trail xs = { vs with trail := xs } := rfl
@[arrset_simp] public theorem set_trail_pos (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .trail_pos xs = { vs with trail_pos := xs } := rfl
@[arrset_simp] public theorem set_tmp_lits (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .tmp_lits xs = { vs with tmp_lits := xs } := rfl
@[arrset_simp] public theorem set_min_clr (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .min_clr xs = { vs with min_clr := xs } := rfl
@[arrset_simp] public theorem set_frame_trail (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .frame_trail xs = { vs with frame_trail := xs } := rfl
@[arrset_simp] public theorem set_frame_dec (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .frame_dec xs = { vs with frame_dec := xs } := rfl
@[arrset_simp] public theorem set_watch_vec (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .watch_vec xs = { vs with watch_vec := xs } := rfl
@[arrset_simp] public theorem set_repr (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .repr xs = { vs with repr := xs } := rfl
@[arrset_simp] public theorem set_min_stk (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .min_stk xs = { vs with min_stk := xs } := rfl
@[arrset_simp] public theorem set_arena (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .arena xs = { vs with arena := xs } := rfl
@[arrset_simp] public theorem set_watch_stk (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .watch_stk xs = { vs with watch_stk := xs } := rfl
@[arrset_simp] public theorem set_walk_vals (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .walk_vals xs = { vs with walk_vals := xs } := rfl
@[arrset_simp] public theorem set_phases (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .phases xs = { vs with phases := xs } := rfl
@[arrset_simp] public theorem set_phases_target (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .phases_target xs = { vs with phases_target := xs } := rfl
@[arrset_simp] public theorem set_phases_best (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .phases_best xs = { vs with phases_best := xs } := rfl
@[arrset_simp] public theorem set_walk_best (vs : ArrVals) (xs : List (BitVec 8)) :
    vs.set .walk_best xs = { vs with walk_best := xs } := rfl
@[arrset_simp] public theorem set_heap (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .heap xs = { vs with heap := xs } := rfl
@[arrset_simp] public theorem set_pos (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .pos xs = { vs with pos := xs } := rfl
@[arrset_simp] public theorem set_shrink_stk (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .shrink_stk xs = { vs with shrink_stk := xs } := rfl
@[arrset_simp] public theorem set_q_prev (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .q_prev xs = { vs with q_prev := xs } := rfl
@[arrset_simp] public theorem set_q_next (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .q_next xs = { vs with q_next := xs } := rfl
@[arrset_simp] public theorem set_q_stamp (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .q_stamp xs = { vs with q_stamp := xs } := rfl
@[arrset_simp] public theorem set_wsort (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .wsort xs = { vs with wsort := xs } := rfl
@[arrset_simp] public theorem set_work_stk1 (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .work_stk1 xs = { vs with work_stk1 := xs } := rfl
@[arrset_simp] public theorem set_work_stk2 (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .work_stk2 xs = { vs with work_stk2 := xs } := rfl
@[arrset_simp] public theorem set_tarjan_mark (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .tarjan_mark xs = { vs with tarjan_mark := xs } := rfl
@[arrset_simp] public theorem set_tarjan_reach (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .tarjan_reach xs = { vs with tarjan_reach := xs } := rfl
@[arrset_simp] public theorem set_score (vs : ArrVals) (xs : List (BitVec 64)) :
    vs.set .score xs = { vs with score := xs } := rfl
@[arrset_simp] public theorem set_sim_sig (vs : ArrVals) (xs : List (BitVec 64)) :
    vs.set .sim_sig xs = { vs with sim_sig := xs } := rfl
@[arrset_simp] public theorem set_glue_used (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .glue_used xs = { vs with glue_used := xs } := rfl
@[arrset_simp] public theorem set_last_learned (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .last_learned xs = { vs with last_learned := xs } := rfl
@[arrset_simp] public theorem set_delayed (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .delayed xs = { vs with delayed := xs } := rfl
@[arrset_simp] public theorem set_red_refs (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .red_refs xs = { vs with red_refs := xs } := rfl
@[arrset_simp] public theorem set_extend_stk (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .extend_stk xs = { vs with extend_stk := xs } := rfl
@[arrset_simp] public theorem set_scratch_buf (vs : ArrVals) (xs : List (BitVec 32)) :
    vs.set .scratch_buf xs = { vs with scratch_buf := xs } := rfl

end LeanQbe.T.Examples.Kissat.Spec.ArrVals

namespace LeanQbe.T.Examples.Kissat.Spec

open LeanQbe.T

@[arrset_simp] public theorem arrAtom_values (h : FullHdr) (vs : ArrVals) :
    arrAtom h .values vs = array (t := i8) h.values vs.values := rfl
@[arrset_simp] public theorem arrAtom_lit_mark (h : FullHdr) (vs : ArrVals) :
    arrAtom h .lit_mark vs = array (t := i8) h.lit_mark vs.lit_mark := rfl
@[arrset_simp] public theorem arrAtom_mark (h : FullHdr) (vs : ArrVals) :
    arrAtom h .mark vs = array (t := i8) h.mark vs.mark := rfl
@[arrset_simp] public theorem arrAtom_flags (h : FullHdr) (vs : ArrVals) :
    arrAtom h .flags vs = array (t := i32) h.flags vs.flags := rfl
@[arrset_simp] public theorem arrAtom_level (h : FullHdr) (vs : ArrVals) :
    arrAtom h .level vs = array (t := i32) h.level vs.level := rfl
@[arrset_simp] public theorem arrAtom_reason (h : FullHdr) (vs : ArrVals) :
    arrAtom h .reason vs = array (t := i32) h.reason vs.reason := rfl
@[arrset_simp] public theorem arrAtom_trail (h : FullHdr) (vs : ArrVals) :
    arrAtom h .trail vs = array (t := i32) h.trail vs.trail := rfl
@[arrset_simp] public theorem arrAtom_trail_pos (h : FullHdr) (vs : ArrVals) :
    arrAtom h .trail_pos vs = array (t := i32) h.trail_pos vs.trail_pos := rfl
@[arrset_simp] public theorem arrAtom_tmp_lits (h : FullHdr) (vs : ArrVals) :
    arrAtom h .tmp_lits vs = array (t := i32) h.tmp_lits vs.tmp_lits := rfl
@[arrset_simp] public theorem arrAtom_min_clr (h : FullHdr) (vs : ArrVals) :
    arrAtom h .min_clr vs = array (t := i32) h.min_clr vs.min_clr := rfl
@[arrset_simp] public theorem arrAtom_frame_trail (h : FullHdr) (vs : ArrVals) :
    arrAtom h .frame_trail vs = array (t := i32) h.frame_trail vs.frame_trail := rfl
@[arrset_simp] public theorem arrAtom_frame_dec (h : FullHdr) (vs : ArrVals) :
    arrAtom h .frame_dec vs = array (t := i32) h.frame_dec vs.frame_dec := rfl
@[arrset_simp] public theorem arrAtom_watch_vec (h : FullHdr) (vs : ArrVals) :
    arrAtom h .watch_vec vs = array (t := i32) h.watch_vec vs.watch_vec := rfl
@[arrset_simp] public theorem arrAtom_repr (h : FullHdr) (vs : ArrVals) :
    arrAtom h .repr vs = array (t := i32) h.repr vs.repr := rfl
@[arrset_simp] public theorem arrAtom_min_stk (h : FullHdr) (vs : ArrVals) :
    arrAtom h .min_stk vs = array (t := i32) h.min_stk vs.min_stk := rfl
@[arrset_simp] public theorem arrAtom_arena (h : FullHdr) (vs : ArrVals) :
    arrAtom h .arena vs = array (t := i32) h.arena vs.arena := rfl
@[arrset_simp] public theorem arrAtom_watch_stk (h : FullHdr) (vs : ArrVals) :
    arrAtom h .watch_stk vs = array (t := i32) h.watch_stk vs.watch_stk := rfl
@[arrset_simp] public theorem arrAtom_walk_vals (h : FullHdr) (vs : ArrVals) :
    arrAtom h .walk_vals vs = array (t := i8) h.walk_vals vs.walk_vals := rfl
@[arrset_simp] public theorem arrAtom_phases (h : FullHdr) (vs : ArrVals) :
    arrAtom h .phases vs = array (t := i8) h.phases vs.phases := rfl
@[arrset_simp] public theorem arrAtom_phases_target (h : FullHdr) (vs : ArrVals) :
    arrAtom h .phases_target vs = array (t := i8) h.phases_target vs.phases_target := rfl
@[arrset_simp] public theorem arrAtom_phases_best (h : FullHdr) (vs : ArrVals) :
    arrAtom h .phases_best vs = array (t := i8) h.phases_best vs.phases_best := rfl
@[arrset_simp] public theorem arrAtom_walk_best (h : FullHdr) (vs : ArrVals) :
    arrAtom h .walk_best vs = array (t := i8) h.walk_best vs.walk_best := rfl
@[arrset_simp] public theorem arrAtom_heap (h : FullHdr) (vs : ArrVals) :
    arrAtom h .heap vs = array (t := i32) h.heap vs.heap := rfl
@[arrset_simp] public theorem arrAtom_pos (h : FullHdr) (vs : ArrVals) :
    arrAtom h .pos vs = array (t := i32) h.pos vs.pos := rfl
@[arrset_simp] public theorem arrAtom_shrink_stk (h : FullHdr) (vs : ArrVals) :
    arrAtom h .shrink_stk vs = array (t := i32) h.shrink_stk vs.shrink_stk := rfl
@[arrset_simp] public theorem arrAtom_q_prev (h : FullHdr) (vs : ArrVals) :
    arrAtom h .q_prev vs = array (t := i32) h.q_prev vs.q_prev := rfl
@[arrset_simp] public theorem arrAtom_q_next (h : FullHdr) (vs : ArrVals) :
    arrAtom h .q_next vs = array (t := i32) h.q_next vs.q_next := rfl
@[arrset_simp] public theorem arrAtom_q_stamp (h : FullHdr) (vs : ArrVals) :
    arrAtom h .q_stamp vs = array (t := i32) h.q_stamp vs.q_stamp := rfl
@[arrset_simp] public theorem arrAtom_wsort (h : FullHdr) (vs : ArrVals) :
    arrAtom h .wsort vs = array (t := i32) h.wsort vs.wsort := rfl
@[arrset_simp] public theorem arrAtom_work_stk1 (h : FullHdr) (vs : ArrVals) :
    arrAtom h .work_stk1 vs = array (t := i32) h.work_stk1 vs.work_stk1 := rfl
@[arrset_simp] public theorem arrAtom_work_stk2 (h : FullHdr) (vs : ArrVals) :
    arrAtom h .work_stk2 vs = array (t := i32) h.work_stk2 vs.work_stk2 := rfl
@[arrset_simp] public theorem arrAtom_tarjan_mark (h : FullHdr) (vs : ArrVals) :
    arrAtom h .tarjan_mark vs = array (t := i32) h.tarjan_mark vs.tarjan_mark := rfl
@[arrset_simp] public theorem arrAtom_tarjan_reach (h : FullHdr) (vs : ArrVals) :
    arrAtom h .tarjan_reach vs = array (t := i32) h.tarjan_reach vs.tarjan_reach := rfl
@[arrset_simp] public theorem arrAtom_score (h : FullHdr) (vs : ArrVals) :
    arrAtom h .score vs = array64 h.score vs.score := rfl
@[arrset_simp] public theorem arrAtom_sim_sig (h : FullHdr) (vs : ArrVals) :
    arrAtom h .sim_sig vs = array64 h.sim_sig vs.sim_sig := rfl
@[arrset_simp] public theorem arrAtom_glue_used (h : FullHdr) (vs : ArrVals) :
    arrAtom h .glue_used vs = array (t := i32) h.glue_used vs.glue_used := rfl
@[arrset_simp] public theorem arrAtom_last_learned (h : FullHdr) (vs : ArrVals) :
    arrAtom h .last_learned vs = array (t := i32) h.last_learned vs.last_learned := rfl
@[arrset_simp] public theorem arrAtom_delayed (h : FullHdr) (vs : ArrVals) :
    arrAtom h .delayed vs = array (t := i32) h.delayed vs.delayed := rfl
@[arrset_simp] public theorem arrAtom_red_refs (h : FullHdr) (vs : ArrVals) :
    arrAtom h .red_refs vs = array (t := i32) h.red_refs vs.red_refs := rfl
@[arrset_simp] public theorem arrAtom_extend_stk (h : FullHdr) (vs : ArrVals) :
    arrAtom h .extend_stk vs = array (t := i32) h.extend_stk vs.extend_stk := rfl
@[arrset_simp] public theorem arrAtom_scratch_buf (h : FullHdr) (vs : ArrVals) :
    arrAtom h .scratch_buf vs = array (t := i32) h.scratch_buf vs.scratch_buf := rfl

end LeanQbe.T.Examples.Kissat.Spec

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open LeanQbe.T.Examples.Kissat.Spec

@[arrset_simp] public theorem expectedArrLen_values (h : FullHdr) :
    expectedArrLen h .values = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_lit_mark (h : FullHdr) :
    expectedArrLen h .lit_mark = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_mark (h : FullHdr) :
    expectedArrLen h .mark = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_flags (h : FullHdr) :
    expectedArrLen h .flags = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_level (h : FullHdr) :
    expectedArrLen h .level = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_reason (h : FullHdr) :
    expectedArrLen h .reason = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_trail (h : FullHdr) :
    expectedArrLen h .trail = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_trail_pos (h : FullHdr) :
    expectedArrLen h .trail_pos = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_tmp_lits (h : FullHdr) :
    expectedArrLen h .tmp_lits = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_min_clr (h : FullHdr) :
    expectedArrLen h .min_clr = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_frame_trail (h : FullHdr) :
    expectedArrLen h .frame_trail = h.max_vars.toNat + 1 := rfl
@[arrset_simp] public theorem expectedArrLen_frame_dec (h : FullHdr) :
    expectedArrLen h .frame_dec = h.max_vars.toNat + 1 := rfl
@[arrset_simp] public theorem expectedArrLen_watch_vec (h : FullHdr) :
    expectedArrLen h .watch_vec = 4 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_repr (h : FullHdr) :
    expectedArrLen h .repr = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_min_stk (h : FullHdr) :
    expectedArrLen h .min_stk = 2 * h.min_depth.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_arena (h : FullHdr) :
    expectedArrLen h .arena = h.arena_cap.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_watch_stk (h : FullHdr) :
    expectedArrLen h .watch_stk = h.wcap.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_walk_vals (h : FullHdr) :
    expectedArrLen h .walk_vals = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_phases (h : FullHdr) :
    expectedArrLen h .phases = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_phases_target (h : FullHdr) :
    expectedArrLen h .phases_target = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_phases_best (h : FullHdr) :
    expectedArrLen h .phases_best = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_walk_best (h : FullHdr) :
    expectedArrLen h .walk_best = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_heap (h : FullHdr) :
    expectedArrLen h .heap = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_pos (h : FullHdr) :
    expectedArrLen h .pos = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_shrink_stk (h : FullHdr) :
    expectedArrLen h .shrink_stk = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_q_prev (h : FullHdr) :
    expectedArrLen h .q_prev = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_q_next (h : FullHdr) :
    expectedArrLen h .q_next = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_q_stamp (h : FullHdr) :
    expectedArrLen h .q_stamp = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_wsort (h : FullHdr) :
    expectedArrLen h .wsort = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_work_stk1 (h : FullHdr) :
    expectedArrLen h .work_stk1 = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_work_stk2 (h : FullHdr) :
    expectedArrLen h .work_stk2 = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_tarjan_mark (h : FullHdr) :
    expectedArrLen h .tarjan_mark = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_tarjan_reach (h : FullHdr) :
    expectedArrLen h .tarjan_reach = 2 * h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_score (h : FullHdr) :
    expectedArrLen h .score = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_sim_sig (h : FullHdr) :
    expectedArrLen h .sim_sig = h.max_vars.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_glue_used (h : FullHdr) :
    expectedArrLen h .glue_used = 64 := rfl
@[arrset_simp] public theorem expectedArrLen_last_learned (h : FullHdr) :
    expectedArrLen h .last_learned = 16 := rfl
@[arrset_simp] public theorem expectedArrLen_delayed (h : FullHdr) :
    expectedArrLen h .delayed = 3 * h.delayed_cap.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_red_refs (h : FullHdr) :
    expectedArrLen h .red_refs = h.red_cap.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_extend_stk (h : FullHdr) :
    expectedArrLen h .extend_stk = h.extend_cap.toNat := rfl
@[arrset_simp] public theorem expectedArrLen_scratch_buf (h : FullHdr) :
    expectedArrLen h .scratch_buf = h.scratch_cap.toNat := rfl

end LeanQbe.T.Examples.Kissat.Spec.Dense

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## Shared `ArrLensOk`, `mergeArrVals`, and `M6ExtW2aRel` Combinators -/

public theorem arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hl a ha).trans (expectedArrLen_congr_hdr hc a).symm

/-- Merge updated array contents on subset `sub` onto existing `ArrVals`. -/
@[expose] public def mergeArrVals (sub : List ArrayFieldTag) (vs' vs : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a

public theorem mergeArrVals_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) : mergeArrVals sub vs' vs a = vs' a := by
  unfold mergeArrVals; rw [ArrVals.get_ofFn]; simp [ha]

public theorem mergeArrVals_not_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) : mergeArrVals sub vs' vs a = vs a := by
  unfold mergeArrVals; rw [ArrVals.get_ofFn]; simp [ha]

public theorem mergeArrVals_eq_of_unowned {sub : List ArrayFieldTag} {vs vs' : ArrVals}
    (hun : ∀ a, a ∉ sub → vs' a = vs a) : mergeArrVals sub vs' vs = vs' := by
  apply ArrVals.ext; intro a
  by_cases ha : a ∈ sub
  · exact mergeArrVals_mem ha
  · exact (mergeArrVals_not_mem ha).trans (hun a ha).symm

public theorem arrLensOk_merge_sub_gen {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hl_sub : ArrLensOk h' sub vs') (hl_all : ArrLensOk h as vs) :
    ArrLensOk h' as (mergeArrVals sub vs' vs) := fun a ha => by
  by_cases hs : a ∈ sub
  · rw [mergeArrVals_mem hs]; exact hl_sub a hs
  · rw [mergeArrVals_not_mem hs, expectedArrLen_congr_hdr hc a]; exact hl_all a ha

public theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem m6ExtW2aRel_trans {e0 e1 e2 : List (BitVec 64)}
    (h01 : M6ExtW2aRel e0 e1) (h12 : M6ExtW2aRel e1 e2) : M6ExtW2aRel e0 e2 :=
  fun hi0 =>
    let ⟨hi1, hp01⟩ := h01 hi0
    let ⟨hi2, hp12⟩ := h12 hi1
    ⟨hi2, fun k h1 h8 => (hp12 k h1 h8).trans (hp01 k h1 h8)⟩

/-! ## `ArrLensOk`, `ArrSet`, `DenseHdrBounds` & `DenseM6CapBounds` Combinators -/

public theorem arrLensOk_subset {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hlen a (hsub ha)

public theorem arrLensOk_subset_congr_hdr {h h' : FullHdr} {as bs : List ArrayFieldTag}
    {vs : ArrVals} (hc : h.CfgEq h') (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) :
    ArrLensOk h' as vs :=
  fun a ha => (hlen a (hsub ha)).trans (expectedArrLen_congr_hdr hc a).symm

public theorem arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hlen : ArrLensOk h as vs) (t : ArrayFieldTag) (xs : List (Val t.elemTy))
    (hx : xs.length = expectedArrLen h t) : ArrLensOk h as (vs.set t xs) := by
  intro a ha
  by_cases hta : a = t
  · subst hta; simpa [ArrVals.get_set_self] using hx
  · rw [ArrVals.get_set_ne vs hta xs]; exact hlen a ha

public theorem arrLensOk_ofFn_merge {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h')
    (hlen_as : ArrLensOk h as vs) (hlen_sub : ArrLensOk h' sub vs') :
    ArrLensOk h' as (ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a) :=
  arrLensOk_merge_sub_gen hcfg hlen_sub hlen_as

public theorem arrSet_congr_hdr_vals {h h' : FullHdr} {as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h') (heq : ∀ a ∈ as, vs' a = vs a) :
    ArrSet h' as vs' = ArrSet h as vs := by
  rw [ArrSet.congr_hdr hc.symm, ArrSet.congr_vals heq]

public theorem arrVals_get_set_ne_of_not_mem {vs : ArrVals} {sub : List ArrayFieldTag}
    {a b : ArrayFieldTag} (ha : a ∉ sub) (hb : b ∈ sub) (xs : List (Val b.elemTy)) :
    (vs.set b xs) a = vs a :=
  ArrVals.get_set_ne vs (fun heq => ha (by subst heq; exact hb)) xs

public theorem arrVals_get_set_ne_of_not_mem_get {vs : ArrVals} {sub : List ArrayFieldTag}
    {a b : ArrayFieldTag} (ha : a ∉ sub) (hb : b ∈ sub) (xs : List (Val b.elemTy)) :
    (vs.set b xs).get a = vs.get a :=
  ArrVals.get_set_ne_get vs (fun heq => ha (by subst heq; exact hb)) xs

public theorem arrVals_forall_mem_eq_of_list {as bs : List ArrayFieldTag}
    {vs₁ vs₂ : ArrVals} (heq : as = bs) (h : ∀ a ∈ bs, vs₁ a = vs₂ a) :
    ∀ a ∈ as, vs₁ a = vs₂ a :=
  heq ▸ h

public theorem arrLensOk_eq_of_list {h : FullHdr} {as bs : List ArrayFieldTag}
    {vs : ArrVals} (heq : as = bs) (hl : ∀ a ∈ bs, (vs a).length = expectedArrLen h a) :
    ArrLensOk h as vs :=
  heq ▸ hl

public theorem denseHdrBounds_congr_hdr_eq {h h' : FullHdr} (hb : DenseHdrBounds h)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated) :
    DenseHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have harc : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  { max_vars_lt := hmax ▸ hb.max_vars_lt
    arena_cap_lt := harc ▸ hb.arena_cap_lt
    wcap_lt := hwc ▸ hb.wcap_lt
    cur_vars_le := by rw [hcv, hmax]; exact hb.cur_vars_le
    arena_len_le := by rw [hal, harc]; exact hb.arena_len_le
    wlen_le := by rw [hwl, hwc]; exact hb.wlen_le
    trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
    propagated_le := by rw [hpr, hte]; exact hb.propagated_le }

public theorem denseM6CapBounds_congr_hdr {h h' : FullHdr} (hb : DenseM6CapBounds h)
    (hcfg : h.CfgEq h') : DenseM6CapBounds h' :=
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  { delayed_cap_lt := hdc ▸ hb.delayed_cap_lt
    scratch_cap_lt := hsc ▸ hb.scratch_cap_lt }

public theorem denseHdrBounds_max_vars_lt_2p29 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.max_vars.toNat < 2 ^ 29 := by
  have := hb.max_vars_lt; unfold Ref.dimacsBound at this; omega

public theorem denseHdrBounds_two_max_vars_lt_2p30 {h : FullHdr} (hb : DenseHdrBounds h) :
    2 * h.max_vars.toNat < 2 ^ 30 := by
  have := denseHdrBounds_max_vars_lt_2p29 hb; omega

public theorem denseHdrBounds_four_max_vars_lt_2p31 {h : FullHdr} (hb : DenseHdrBounds h) :
    4 * h.max_vars.toNat < 2 ^ 31 := by
  have := denseHdrBounds_max_vars_lt_2p29 hb; omega

public theorem denseHdrBounds_arena_cap_lt_2p29 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.arena_cap.toNat < 2 ^ 29 := by
  have := hb.arena_cap_lt; unfold Ref.dimacsBound at this; omega

public theorem denseHdrBounds_wcap_lt_2p29 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.wcap.toNat < 2 ^ 29 := by
  have := hb.wcap_lt; unfold Ref.dimacsBound at this; omega

public theorem denseHdrBounds_cur_vars_lt_2p29 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.cur_vars.toNat < 2 ^ 29 :=
  Nat.lt_of_le_of_lt hb.cur_vars_le (denseHdrBounds_max_vars_lt_2p29 hb)

public theorem denseHdrBounds_arena_len_lt_2p29 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.arena_len.toNat < 2 ^ 29 :=
  Nat.lt_of_le_of_lt hb.arena_len_le (denseHdrBounds_arena_cap_lt_2p29 hb)

public theorem denseHdrBounds_wlen_lt_2p29 {h : FullHdr} (hb : DenseHdrBounds h) :
    h.wlen.toNat < 2 ^ 29 :=
  Nat.lt_of_le_of_lt hb.wlen_le (denseHdrBounds_wcap_lt_2p29 hb)

public theorem denseHdrBounds_trail_end_le_max {h : FullHdr} (hb : DenseHdrBounds h) :
    h.trail_end.toNat ≤ h.max_vars.toNat :=
  Nat.le_trans hb.trail_end_le hb.cur_vars_le

public theorem denseHdrBounds_propagated_le_max {h : FullHdr} (hb : DenseHdrBounds h) :
    h.propagated.toNat ≤ h.max_vars.toNat :=
  Nat.le_trans hb.propagated_le (denseHdrBounds_trail_end_le_max hb)

public theorem denseM6CapBounds_delayed_cap_lt_2p28 {h : FullHdr} (hb : DenseM6CapBounds h) :
    h.delayed_cap.toNat < 2 ^ 28 := by
  have := hb.delayed_cap_lt; unfold Ref.dimacsBound at this; omega

public theorem denseM6CapBounds_scratch_cap_lt_2p28 {h : FullHdr} (hb : DenseM6CapBounds h) :
    h.scratch_cap.toNat < 2 ^ 28 := by
  have := hb.scratch_cap_lt; unfold Ref.dimacsBound at this; omega

end LeanQbe.T.Examples.Kissat.Proofs.Lib
