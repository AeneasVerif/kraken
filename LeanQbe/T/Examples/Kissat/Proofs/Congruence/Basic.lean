/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Shared Helpers, `u32`/`u64` Work-Array Aliasing & Invariants (`Proofs.Congruence.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. `Nodup`, `length`, and subset lemmas for all `cong*Arrs` footprints.
2. Pure `reg_to_arr64_sep` / `arr64_to_u32_sep` (`array (t := i32)` ↔ `array64`) without `FullMem`.
3. `CongDenseCore`, `CongValsSound`, `CongLitMarksClear`, and `CongReprInv` / `congRoot` helpers.
4. Pure `BitVec`, literal parity, arena-clause, and watch-slice helpers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Array Footprint `Nodup`, `length`, and Subset Lemmas -/

public theorem congMergeArrs_nodup : congMergeArrs.Nodup := by decide
private theorem congMarkTrailArrs_nodup : congMarkTrailArrs.Nodup := by decide
public theorem congUnitFoldArrs_nodup : congUnitFoldArrs.Nodup := by decide
public theorem congEquivFoldArrs_nodup : congEquivFoldArrs.Nodup := by decide
public theorem congHasClauseKArrs_nodup : congHasClauseKArrs.Nodup := by decide
public theorem congExtractXorKArrs_nodup : congExtractXorKArrs.Nodup := by decide
public theorem congCountBinsArrs_nodup : congCountBinsArrs.Nodup := by decide
public theorem congExtractBinsArrs_nodup : congExtractBinsArrs.Nodup := by decide
public theorem congFindUnitsArrs_nodup : congFindUnitsArrs.Nodup := by decide
public theorem congExtractAndArrs_nodup : congExtractAndArrs.Nodup := by decide
public theorem congExtractGatesArrs_nodup : congExtractGatesArrs.Nodup := by decide
public theorem congMatchAndArrs_nodup : congMatchAndArrs.Nodup := by decide
public theorem congMatchXorArrs_nodup : congMatchXorArrs.Nodup := by decide
private theorem congEnqVarArrs_nodup : congEnqVarArrs.Nodup := by decide
public theorem congEvalEquivArrs_nodup : congEvalEquivArrs.Nodup := by decide
public theorem congHtRemoveArrs_nodup : congHtRemoveArrs.Nodup := by decide
private theorem congSaveClearBinsArrs_nodup : congSaveClearBinsArrs.Nodup := by decide
private theorem congRestoreBinsArrs_nodup : congRestoreBinsArrs.Nodup := by decide
public theorem congEvalGateArrs_nodup : congEvalGateArrs.Nodup := by decide
public theorem congFwdSubsumeArrs_nodup : congFwdSubsumeArrs.Nodup := by decide
private theorem congCopyCondbinArrs_nodup : congCopyCondbinArrs.Nodup := by decide
private theorem congExtractItesArrs_nodup : congExtractItesArrs.Nodup := by decide
public theorem congAllArrs_nodup : congAllArrs.Nodup := by decide

public theorem congMarkTrailArrs_sub_unitFold : congMarkTrailArrs ⊆ congUnitFoldArrs := by decide
public theorem assignUnitArrs_sub_unitFold : assignUnitArrs ⊆ congUnitFoldArrs := by decide
public theorem densePropArrs_sub_unitFold : densePropArrs ⊆ congUnitFoldArrs := by decide
public theorem addBinArrs_sub_merge : addBinArrs ⊆ congMergeArrs := by decide
public theorem congMergeArrs_sub_equivFold : congMergeArrs ⊆ congEquivFoldArrs := by decide
public theorem congUnitFoldArrs_sub_equivFold : congUnitFoldArrs ⊆ congEquivFoldArrs := by decide
public theorem assignUnitArrs_sub_equivFold : assignUnitArrs ⊆ congEquivFoldArrs := by decide
public theorem congHasClauseKArrs_sub_extractXorK :
    congHasClauseKArrs ⊆ congExtractXorKArrs := by decide
public theorem congCountBinsArrs_sub_extractBins :
    congCountBinsArrs ⊆ congExtractBinsArrs := by decide
public theorem addBinArrs_sub_extractBins : addBinArrs ⊆ congExtractBinsArrs := by decide
public theorem watchBaseArrs_sub_countBins : watchBaseArrs ⊆ congCountBinsArrs := by decide
public theorem assignUnitArrs_sub_findUnits : assignUnitArrs ⊆ congFindUnitsArrs := by decide
public theorem congUnitFoldArrs_sub_findUnits : congUnitFoldArrs ⊆ congFindUnitsArrs := by decide
public theorem congEvalEquivArrs_sub_findUnits : congEvalEquivArrs ⊆ congFindUnitsArrs := by decide
public theorem congEquivFoldArrs_sub_evalEquiv :
    congEquivFoldArrs ⊆ congEvalEquivArrs := by decide
public theorem congEnqVarArrs_sub_evalEquiv : congEnqVarArrs ⊆ congEvalEquivArrs := by decide
public theorem congEvalEquivArrs_sub_evalGate :
    congEvalEquivArrs ⊆ congEvalGateArrs := by decide
public theorem congHtRemoveArrs_sub_evalGate :
    congHtRemoveArrs ⊆ congEvalGateArrs := by decide
private theorem congSaveClearBinsArrs_sub_all :
    congSaveClearBinsArrs ⊆ congAllArrs := by decide
private theorem congRestoreBinsArrs_sub_all :
    congRestoreBinsArrs ⊆ congAllArrs := by decide
private theorem congEquivFoldArrs_sub_findUnits :
    congEquivFoldArrs ⊆ congFindUnitsArrs := by decide
public theorem congCountBinsArrs_sub_extractGates :
    congCountBinsArrs ⊆ congExtractGatesArrs := by decide
public theorem congExtractAndArrs_sub_extractGates :
    congExtractAndArrs ⊆ congExtractGatesArrs := by decide
public theorem congHasClauseKArrs_sub_extractGates :
    congHasClauseKArrs ⊆ congExtractGatesArrs := by decide
public theorem congExtractXorKArrs_sub_extractGates :
    congExtractXorKArrs ⊆ congExtractGatesArrs := by decide
public theorem congUnitFoldArrs_sub_evalGate : congUnitFoldArrs ⊆ congEvalGateArrs := by decide
private theorem congEquivFoldArrs_sub_evalGate : congEquivFoldArrs ⊆ congEvalGateArrs := by decide
public theorem congMatchAndArrs_sub_evalGate : congMatchAndArrs ⊆ congEvalGateArrs := by decide
public theorem congMatchXorArrs_sub_evalGate : congMatchXorArrs ⊆ congEvalGateArrs := by decide
private theorem congEnqVarArrs_sub_evalGate : congEnqVarArrs ⊆ congEvalGateArrs := by decide
public theorem addBinArrs_sub_evalGate : addBinArrs ⊆ congEvalGateArrs := by decide
public theorem densePropArrs_sub_evalGate : densePropArrs ⊆ congEvalGateArrs := by decide
public theorem assignUnitArrs_sub_fwdSubsume : assignUnitArrs ⊆ congFwdSubsumeArrs := by decide
public theorem watchPushArrs_sub_fwdSubsume : watchPushArrs ⊆ congFwdSubsumeArrs := by decide
public theorem densePropArrs_sub_fwdSubsume : densePropArrs ⊆ congFwdSubsumeArrs := by decide
private theorem watchPushArrs_sub_extractItes : watchPushArrs ⊆ congExtractItesArrs := by decide
public theorem congCopyCondbinArrs_sub_extractItes :
    congCopyCondbinArrs ⊆ congExtractItesArrs := by decide
public theorem congExtractBinsArrs_sub_all : congExtractBinsArrs ⊆ congAllArrs := by decide
public theorem congExtractGatesArrs_sub_all : congExtractGatesArrs ⊆ congAllArrs := by decide
public theorem congExtractItesArrs_sub_all : congExtractItesArrs ⊆ congAllArrs := by decide
public theorem watchPushArrs_sub_all : watchPushArrs ⊆ congAllArrs := by decide
public theorem densePropArrs_sub_all : densePropArrs ⊆ congAllArrs := by decide
public theorem congFindUnitsArrs_sub_all : congFindUnitsArrs ⊆ congAllArrs := by decide
public theorem congEvalGateArrs_sub_all : congEvalGateArrs ⊆ congAllArrs := by decide
public theorem congFwdSubsumeArrs_sub_all : congFwdSubsumeArrs ⊆ congAllArrs := by decide

/-! ## 2. Pure `u32` ↔ `u64` Work-Array Aliasing (`reg_to_arr64_sep`, `arr64_to_u32_sep`) -/

/-- Reinterpret a `2 * mv`-element `i32` array as an `mv`-element `array64` (`0` `FullMem`). -/
public theorem reg_to_arr64_sep {mv : Nat} {a : BitVec 64} {xs32 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hmv : mv < 2 * dimacsBound)
    (hlen : xs32.length = 2 * mv) (hm : (array (t := i32) a xs32 ⋆ R) m) :
    ∃ ys : List (BitVec 64), ys.length = mv ∧ (array64 a ys ⋆ R) m := by
  unfold dimacsBound at hmv
  have hlen_w : 4 * (2 * mv) = 8 * mv := by omega
  have hr : (region a (8 * mv) ⋆ R) m :=
    LeanQbe.T.sep_mono (fun _ h => by
      have hr0 := array_to_region (t := i32)
        (by simp [Ty.bytes, Ty.size, i32, hlen]; omega) h
      simpa [Ty.bytes, Ty.size, i32, hlen, hlen_w] using hr0) hm
  have ha : ((fun f => ∃ ys, ys.length = mv ∧ array64 a ys f) ⋆ R) m :=
    LeanQbe.T.sep_mono (fun _ hf => region_to_array64 mv (by omega) hf) hr
  obtain ⟨ys, hys⟩ := LeanQbe.T.sep_ex_l.mp ha
  exact ⟨ys, LeanQbe.T.sep_pure_l.mp hys⟩

/-- Reinterpret an `mv`-element `array64` back into a `2 * mv`-element `i32` array (`0` `FullMem`).
-/
public theorem arr64_to_u32_sep {mv : Nat} {a : BitVec 64} {ys : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hmv : mv < 2 * dimacsBound)
    (hlen : ys.length = mv) (hm : (array64 a ys ⋆ R) m) :
    ∃ xs32 : List (BitVec 32), xs32.length = 2 * mv ∧ (array (t := i32) a xs32 ⋆ R) m := by
  unfold dimacsBound at hmv
  have hlen_w : 4 * (2 * mv) = 8 * mv := by omega
  have hr : (region a (4 * (2 * mv)) ⋆ R) m :=
    LeanQbe.T.sep_mono (fun _ hf => by
      rw [array64_eq_array] at hf
      have hr0 := array_to_region (t := i64)
        (by simp [Ty.bytes, Ty.size, i64, hlen]; omega) hf
      simpa [Ty.bytes, Ty.size, i64, hlen, hlen_w] using hr0) hm
  have ha : ((fun f => ∃ xs32, xs32.length = 2 * mv ∧ array (t := i32) a xs32 f) ⋆ R) m :=
    LeanQbe.T.sep_mono (fun _ hf => by
      simpa only [show (8 * 4 : Nat) = 32 from rfl] using
        LeanQbe.T.region_to_array_bits (b := 4) a (2 * mv) (by omega) hf) hr
  obtain ⟨xs32, hxs⟩ := LeanQbe.T.sep_ex_l.mp ha
  exact ⟨xs32, LeanQbe.T.sep_pure_l.mp hxs⟩

/-! ## 3. `ArrLensOk`, `CongDenseCore`, `CongValsSound` & Header Helpers -/

public theorem cg_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hxs : xs.length = expectedArrLen h a) : ArrLensOk h as (vs.set a xs) :=
  wt_arrLensOk_set hl hxs

public theorem cg_arrLensOk_merge {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h') (hl : ArrLensOk h as vs) (hl' : ArrLensOk h' sub vs')
    (hun : ∀ a, a ∉ sub → vs' a = vs a) : ArrLensOk h' as vs' := by
  intro a ha
  by_cases hs : a ∈ sub
  · exact hl' a hs
  · rw [hun a hs, expectedArrLen_congr_hdr hc a]; exact hl a ha

public theorem cg_denseHdrBounds_of_same {h h' : FullHdr} (hb : DenseHdrBounds h)
    (hc : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) : DenseHdrBounds h' :=
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  { max_vars_lt := hmv ▸ hb.max_vars_lt
    arena_cap_lt := hac ▸ hb.arena_cap_lt
    wcap_lt := hwc ▸ hb.wcap_lt
    cur_vars_le := by rw [hcv, hmv]; exact hb.cur_vars_le
    arena_len_le := by rw [hal, hac]; exact hb.arena_len_le
    wlen_le := by rw [hwl, hwc]; exact hb.wlen_le
    trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
    propagated_le := by rw [hpr, hte]; exact hb.propagated_le }

public theorem cg_congCapBounds_of_cfgEq {h h' : FullHdr} (hb : CongCapBounds h)
    (hc : h.CfgEq h') : CongCapBounds h' :=
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  { scratch_cap_lt := hsc ▸ hb.scratch_cap_lt
    red_cap_lt := hrc ▸ hb.red_cap_lt }

public theorem cg_arenaOk_of_dense {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h)
    (har_len : vs.arena.length = h.arena_cap.toNat) :
    ArenaOk h vs.arena :=
  have hac : h.arena_cap.toNat < 2 ^ 62 := by
    have := hb.arena_cap_lt; unfold dimacsBound at this; omega
  { len_le := hb.arena_len_le
    cap := har_len
    cap_lt := hac }

public theorem cg_congValsSound_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) : CongValsSound F_cur h.cur_vars.toNat vs.values := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  refine ⟨hw.vals_domain, fun l hl hv => ?_, fun l hl hv => ?_⟩
  · exact hw.vals_level0_sound l hl hv (Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le l hl hv))
  · have h1 := (hw.vals_neg_iff l hl).mp hv
    have hlt : l ^^^ 1 < 2 * h.cur_vars.toNat := Spec.Dense.xor1_lt_two_mul hl
    have hs := hw.vals_level0_sound (l ^^^ 1) hlt h1
      (Nat.le_zero.mp (hcl0 ▸ hw.vals_lvl_le (l ^^^ 1) hlt h1))
    simpa [Nat.div_eq_of_lt] using hs

private theorem cg_congLitMarksClear_mono {mv : Nat} {lm : List (BitVec 8)}
    (h : CongLitMarksClear mv lm) : ∀ l < 2 * mv, lm[l]?.getD 0#8 = 0#8 := h

public theorem cg_congDenseCore_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hd : CongDenseCore F0 F_cur h vs)
    (hc : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hfr : h'.first_reducible = h.first_reducible)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl : h'.cur_level = 0#64) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    CongDenseCore F0 F_cur h' vs' :=
  { bounds := cg_denseHdrBounds_of_same hd.bounds hc hcv hal hwl hte hpr
    caps := cg_congCapBounds_of_cfgEq hd.caps hc
    witness := coreWitnessInv_congr hd.witness hcv hal hwl hdm (by rw [hcl, hd.cur_level_zero])
      hte hinc hva hlv hrs htr htp hft har hwv hws
    nodup := by rw [hal, har]; exact hd.nodup
    first_red_ok := by rw [hal, hfr, har]; exact hd.first_red_ok
    cur_level_zero := hcl
    dense_nonzero := hdm ▸ hd.dense_nonzero }

public theorem cg_unsat_of_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.ext_sound.2 (hw.inconsistent_sound hinc)

public theorem cg_watchBounds_of_dense {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h) (hw : CoreWitnessInv F0 F_cur h vs) :
    ∀ l < 2 * h.cur_vars.toNat,
      watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wcap.toNat := by
  intro l hl
  have hw_le := hb.wlen_le
  have hwt := hw.watches
  unfold ModeWatchesInv at hwt
  split at hwt
  · exact Nat.le_trans (hwt.layout.bounds l hl) hw_le
  · exact Nat.le_trans (hwt.layout.bounds l hl) hw_le

/-! ## 4. Pure `BitVec`, Literal Parity, Entailment & Arena Helpers -/

private theorem cg_bv8_sgt0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) : (0#8 : BitVec 8).slt v = true ↔ v = 1#8 := by
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem cg_bv8_slt0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) : v.slt 0#8 = true ↔ v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl <;> decide

private theorem cg_bv8_ne0_not_sgt0_eqff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) (hne0 : v ≠ 0#8)
    (hnsgt : ¬ (0#8 : BitVec 8).slt v = true) : v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd rfl hne0
  · exact absurd (by decide) hnsgt
  · rfl

public theorem cg_bv32_and_not1_toNat (x : BitVec 32) :
    (x &&& ~~~1#32).toNat = 2 * (x.toNat / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and]
  cases i with
  | zero => simp
  | succ k =>
    by_cases hk : k + 1 < 32
    · have hall : ∀ j < 32, 0 < j → (~~~1#32 : BitVec 32).toNat.testBit j = true := by decide
      rw [hall (k + 1) hk (by omega), Bool.and_true, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega
    · have hx : x.toNat < 2 ^ (k + 1) :=
        Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : 2 * (x.toNat / 2) < 2 ^ (k + 1) := by omega
      have htx : x.toNat.testBit (k + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl
      have ht2 : (2 * (x.toNat / 2)).testBit (k + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h2]; rfl
      rw [htx, ht2, Bool.false_and]

public theorem cg_bv32_even_or_bit_toNat (y b : BitVec 32) :
    ((y &&& ~~~1#32) ||| (b &&& 1#32)).toNat = 2 * (y.toNat / 2) + b.toNat % 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_or, Nat.testBit_or, cg_bv32_and_not1_toNat, BitVec.toNat_and, Nat.testBit_and]
  cases i with
  | zero =>
    have h1 : (1#32 : BitVec 32).toNat.testBit 0 = true := by decide
    rw [h1, Bool.and_true, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one b.toNat with hb | hb <;> simp [hb] <;> omega
  | succ k =>
    have h0 : (1#32 : BitVec 32).toNat.testBit (k + 1) = false := by
      rw [show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega)
          (by omega : 1 ≤ k + 1)))]
      rfl
    rw [h0, Bool.and_false, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

public theorem cg_bv32_xor1_eq_litNeg (x : BitVec 32) : (x ^^^ 1#32).toNat = litNeg x.toNat := by
  simp [litNeg, BitVec.toNat_xor]

private theorem cg_bv32_lt_and_ne_xor1_div_lt {ra rb : BitVec 32} (hlt : ra.toNat < rb.toNat)
    (hne : ra ≠ rb ^^^ 1#32) :
    ra.toNat / 2 < rb.toNat / 2 ∧ (ra ^^^ 1#32).toNat < (rb ^^^ 1#32).toNat := by
  have hdiv_ne : ra.toNat / 2 ≠ rb.toNat / 2 := by
    intro hd
    rcases (litVar_eq_iff ra.toNat rb.toNat).mp hd with h1 | h2
    · omega
    · apply hne; apply BitVec.eq_of_toNat_eq; simpa [litNeg, BitVec.toNat_xor] using h2
  refine ⟨by omega, ?_⟩
  rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg, litNeg_eq, litNeg_eq]
  split <;> split <;> omega

public theorem cg_entails_eval_true {f : CNF Nat} {l : Nat}
    (h : f.EntailsClause (cnfClause [l])) {α : Nat → Bool} (hα : f.Sat α) :
    evalLitVal α l = true := by
  have hs := CNF.entails_clause_def.mp h α hα
  rw [← clauseEvalVal_iff, clauseEvalVal] at hs
  simpa using hs

public theorem cg_entails_neg_eval_false {f : CNF Nat} {l : Nat}
    (h : f.EntailsClause (cnfClause [litNeg l])) {α : Nat → Bool} (hα : f.Sat α) :
    evalLitVal α l = false := by
  have ht := cg_entails_eval_true h hα
  rw [evalLitVal_litNeg] at ht
  cases hb : evalLitVal α l <;> simp [hb] at ht ⊢

public theorem cg_entails_of_eval_mem {f : CNF Nat} {xs : List Nat}
    (h : ∀ α : Nat → Bool, f.Sat α → ∃ l ∈ xs, evalLitVal α l = true) :
    f.EntailsClause (cnfClause xs) := by
  rw [CNF.entails_clause_def]; intro α hα
  rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true]; exact h α hα

public theorem cg_entails_perm_clause {f : CNF Nat} {xs ys : List Nat}
    (hsub : ∀ x ∈ xs, x ∈ ys) (h : f.EntailsClause (cnfClause xs)) :
    f.EntailsClause (cnfClause ys) :=
  CNF.entails_clause_def.mpr fun α hα =>
    sat_clause_of_subset hsub (CNF.entails_clause_def.mp h α hα)

public theorem cg_unsat_of_litEquiv_neg {f : CNF Nat} {a : Nat}
    (h : LitEquiv f a (litNeg a)) : f.Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hα
  have he := litEquiv_eval hα h; rw [evalLitVal_litNeg] at he
  cases hb : evalLitVal α a <;> simp [hb] at he

public theorem cg_unassigned_clause_entails {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar) (hvs : CongValsSound F_cur cv vals)
    {cr : Nat} (hcr : cr ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr = false)
    {unass : List Nat}
    (hcov : ∀ l ∈ arenaClauseLits ar cr, vals[l]?.getD 0#8 = 0xFF#8 ∨ l ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hsat := (clauseEvalVal_iff α _).mpr
    ((CNF.entails_clause_def.mp (har.entails cr hcr hng)) α hα)
  rw [clauseEvalVal, List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_t⟩ := hsat
  rcases hcov l hl_mem with hff | hin
  · exfalso
    have hf := cg_entails_neg_eval_false (hvs.false_sound l (har.lits_lt cr hcr hng l hl_mem) hff)
      hα
    rw [hl_t] at hf; cases hf
  · exact ⟨l, hin, hl_t⟩

public theorem cg_slice_pop_step {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {dm : BitVec 64} {a p rem : Nat}
    (hslice : if dm = 0#64 then WatchSliceOk F_cur cv alen ar wstk a p rem
      else DenseWatchSliceOk F_cur cv alen ar wstk a p rem) (hpos : 0 < rem) :
    ∃ w0 : BitVec 32, wstk[p]? = some w0 ∧
      ((w0 &&& 0x80000000#32) ≠ 0#32 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
        (if dm = 0#64 then WatchSliceOk F_cur cv alen ar wstk a (p + 1) (rem - 1)
         else DenseWatchSliceOk F_cur cv alen ar wstk a (p + 1) (rem - 1)) ∨
       (w0 &&& 0x80000000#32) = 0#32 ∧ 2 ≤ rem ∧
        ∃ cr : BitVec 32, wstk[p + 1]? = some cr ∧ cr.toNat ∈ arenaClauseRefs ar alen ∧
        (if dm = 0#64 then WatchSliceOk F_cur cv alen ar wstk a (p + 2) (rem - 2)
         else DenseWatchSliceOk F_cur cv alen ar wstk a (p + 2) (rem - 2))) := by
  by_cases hdm : dm = 0#64 <;> simp only [hdm, ↓reduceIte] at hslice ⊢
  · cases hslice with
    | empty => omega
    | bin hp hf _ _ hent hrest => exact ⟨_, hp, Or.inl ⟨hf, hent, hrest⟩⟩
    | large hp hp1 hf _ href hrest => exact ⟨_, hp, Or.inr ⟨hf, by omega, _, hp1, href, hrest⟩⟩
  · cases hslice with
    | empty => omega
    | bin hp hf _ _ hent hrest => exact ⟨_, hp, Or.inl ⟨hf, hent, hrest⟩⟩
    | occ hp hp1 hf _ _ href hrest => exact ⟨_, hp, Or.inr ⟨hf, by omega, _, hp1, href, hrest⟩⟩

private theorem cg_bin_subsumes_unass {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {a b : Nat} {unass : List Nat}
    (hb_lt : b < 2 * cv) (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b]))
    (ha_in : a ∈ unass) (hb_cov : vals[b]?.getD 0#8 = 0xFF#8 ∨ b ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hs := (clauseEvalVal_iff α _).mpr ((CNF.entails_clause_def.mp hent) α hα)
  rw [clauseEvalVal] at hs
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hs
  rcases hs with ha_t | hb_t
  · exact ⟨a, ha_in, ha_t⟩
  · rcases hb_cov with hff | hb_in
    · exfalso
      have hf := cg_entails_neg_eval_false (hvs.false_sound b hb_lt hff) hα
      rw [hb_t] at hf; cases hf
    · exact ⟨b, hb_in, hb_t⟩

private theorem cg_not_mem_erase_of_nodup {α : Type _} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {xs : List α}, xs.Nodup → a ∉ xs.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa; simpa using hnd.1
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, cg_not_mem_erase_of_nodup hnd.2⟩

private theorem cg_nodup_lt_length_le : ∀ {n : Nat} {xs : List Nat},
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  intro n; induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exfalso; have := hlt x List.mem_cons_self; omega
  | succ n ih =>
    intro xs hnd hlt
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ xs.erase n, x < n := fun x hx => by
        have hxm : x ∈ xs := List.mem_of_mem_erase hx
        have hne : x ≠ n := fun h => cg_not_mem_erase_of_nodup hnd (h ▸ hx)
        have := hlt x hxm; omega
      have hle := ih hnd' hlt'
      have hlen : (xs.erase n).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem; omega
    · have hlt' : ∀ x ∈ xs, x < n := fun x hx => by
        have hne : x ≠ n := fun h => hmem (h ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (ih hnd hlt') (Nat.le_succ n)

public theorem cg_arenaClauseSize_le_cur_vars {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} (har : ArenaClausesInv F_cur cv alen ar)
    (hal : alen ≤ ar.length) (hnodup : ArenaVarsNodup alen ar) {r : Nat}
    (hr : r ∈ arenaClauseRefs ar alen) (hg : arenaClauseGarb ar r = false) :
    arenaClauseSize ar r ≤ cv := by
  have hwf := har.refs_wf r hr
  have hlen_lits : (arenaClauseLits ar r).length = arenaClauseSize ar r := by
    unfold arenaClauseLits; simp only [List.length_map, List.length_take, List.length_drop]; omega
  have hnd := hnodup r hr hg
  have hle := cg_nodup_lt_length_le (n := cv) hnd fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hl_lt : l < 2 * cv := har.lits_lt r hr hg l hl; omega
  rw [List.length_map, hlen_lits] at hle; exact hle

public theorem cg_arenaClauseRefs_zero_mem {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} (har : ArenaClausesInv F_cur cv alen ar) (hpos : 0 < alen) :
    0 ∈ arenaClauseRefs ar alen := by
  have h3 : 3 ≤ alen := har.len_ok.elim (fun h => by omega) id
  unfold arenaClauseRefs
  cases alen with
  | zero => omega
  | succ f => unfold arenaScanRefs; simp [show 3 ≤ f + 1 by omega]

public theorem cg_arenaClauseRefs_next_or_end {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} (har : ArenaClausesInv F_cur cv alen ar) {r : Nat}
    (hr : r ∈ arenaClauseRefs ar alen) :
    arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r ∈ arenaClauseRefs ar alen :=
  arenaScanRefs_next_mem (by omega) hr fun q hq => (har.refs_wf q hq).2.2.2.2

/-! ## 5. Union-Find Root (`congRoot`) Lemmas -/

/-- Iterated union-find root following `repr[x]` up to `fuel` steps. -/
@[expose] public def congRoot (repr : List (BitVec 32)) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let p := (repr[x]?.getD 0#32).toNat
    if p = x then x else congRoot repr fuel p

public theorem congRoot_fuel_ge {repr : List (BitVec 32)} {nlits : Nat}
    (hwf : CongReprWf nlits repr) :
    ∀ {x f1 f2 : Nat}, x < nlits → x < f1 → x < f2 →
      congRoot repr f1 x = congRoot repr f2 x := by
  intro x; induction x using Nat.strongRecOn with
  | ind x ih =>
    intro f1 f2 hx hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [congRoot]; split
        · rfl
        · have hle := hwf.2 x hx; have hlt : (repr[x]?.getD 0#32).toNat < x := by omega
          exact ih _ hlt (by omega) (by omega) (by omega)

public theorem congRoot_le {repr : List (BitVec 32)} {nlits : Nat}
    (hwf : CongReprWf nlits repr) :
    ∀ {fuel x : Nat}, x < nlits → congRoot repr fuel x ≤ x := by
  intro fuel; induction fuel with
  | zero => intro x _; exact Nat.le_refl _
  | succ f ih =>
    intro x hx; simp only [congRoot]; split
    · exact Nat.le_refl _
    · have hle := hwf.2 x hx; exact Nat.le_trans (ih (by omega)) hle

public theorem congRoot_litEquiv {F_cur : List (List Nat)} {nlits : Nat}
    {repr : List (BitVec 32)} (hinv : CongReprInv F_cur nlits repr) :
    ∀ {fuel x : Nat}, x < nlits →
      LitEquiv (cnfOfClauses F_cur) x (congRoot repr fuel x) := by
  intro fuel; induction fuel with
  | zero => intro x _; exact LitEquiv.refl _ _
  | succ f ih =>
    intro x hx; simp only [congRoot]; split
    · exact LitEquiv.refl _ _
    · have hle := hinv.1.2 x hx; exact (hinv.2 x hx).trans (ih (by omega))

public theorem congRoot_eq_of_fixed {repr : List (BitVec 32)} {fuel x : Nat}
    (hfix : (repr[x]?.getD 0#32).toNat = x) : congRoot repr fuel x = x := by
  cases fuel with
  | zero => rfl
  | succ f => simp [congRoot, hfix]

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
