/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Shared Invariant & Callee Bridges for `kissat_eliminate_variables`
(`Proofs.Eliminate.ElimVarsHelpers`)

Zero `public section`, zero `Src.*` imports, zero `Proof.*` imports.
Provides `ElimVarsInv`, scalar/array update lemmas, separation-logic carving helpers,
bitvector/lexicographic arithmetic helpers, and one-shot `ArrSet` callee bridges for
`kissat_eliminate_variables_wp_framed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Subset Tags & Separation-Logic Reassociation Helpers -/

private def mergeArrVals (sub : List ArrayFieldTag) (vsNew vsOld : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vsNew a else vsOld a

private theorem mergeArrVals_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (h : a ∈ sub) : (mergeArrVals sub vsNew vsOld) a = vsNew a := by
  simp only [mergeArrVals, ArrVals.get_ofFn, h, ↓reduceIte]

private theorem mergeArrVals_not_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (h : a ∉ sub) : (mergeArrVals sub vsNew vsOld) a = vsOld a := by
  simp only [mergeArrVals, ArrVals.get_ofFn, h, ↓reduceIte]

public theorem elimVars_fwd_sub : forwardSubArrs ⊆ elimVarsArrs :=
  forwardSubArrs_subset_elimVarsArrs
public theorem elimVars_bve_flush_sub : bveFlushArrs ⊆ elimVarsArrs :=
  fun _ ha => elimVarArrs_subset_elimVarsArrs (bveFlushArrs_subset_elimVarArrs ha)
public theorem elimVars_var_sub : elimVarArrs ⊆ elimVarsArrs :=
  elimVarArrs_subset_elimVarsArrs
public theorem elimVars_flush_large_sub : watchPushArrs ⊆ elimVarsArrs := by decide
public theorem elimVars_flush_large_nodup : watchPushArrs.Nodup := by decide
public theorem elimVars_dense_collect_sub : collectDenseArrs ⊆ elimVarsArrs :=
  collectDenseArrs_subset_elimVarsArrs
public theorem elimVars_dense_collect_nodup : collectDenseArrs.Nodup := by decide

@[expose] public def elimPushArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]
@[expose] public def elimPopArrs : List ArrayFieldTag := [.work_stk1, .sim_sig]
@[expose] public def elimMclrArrs : List ArrayFieldTag := [.min_clr]
@[expose] public def elimWs1Arrs : List ArrayFieldTag := [.work_stk1]
@[expose] public def elimFlArrs : List ArrayFieldTag := [.flags]
@[expose] public def elimScrArrs : List ArrayFieldTag := [.scratch_buf]
@[expose] public def elimFlValArrs : List ArrayFieldTag := [.flags, .values]

public theorem elimPushArrs_sub : elimPushArrs ⊆ elimVarsArrs := by decide
public theorem elimPushArrs_nodup : elimPushArrs.Nodup := by decide
public theorem elimPopArrs_sub : elimPopArrs ⊆ elimVarsArrs := by decide
public theorem elimPopArrs_nodup : elimPopArrs.Nodup := by decide
public theorem elimMclrArrs_sub : elimMclrArrs ⊆ elimVarsArrs := by decide
public theorem elimMclrArrs_nodup : elimMclrArrs.Nodup := by decide
public theorem elimWs1Arrs_sub : elimWs1Arrs ⊆ elimVarsArrs := by decide
public theorem elimWs1Arrs_nodup : elimWs1Arrs.Nodup := by decide
public theorem elimFlArrs_sub : elimFlArrs ⊆ elimVarsArrs := by decide
public theorem elimFlArrs_nodup : elimFlArrs.Nodup := by decide
public theorem elimScrArrs_sub : elimScrArrs ⊆ elimVarsArrs := by decide
public theorem elimScrArrs_nodup : elimScrArrs.Nodup := by decide
public theorem elimFlValArrs_sub : elimFlValArrs ⊆ elimVarsArrs := by decide
public theorem elimFlValArrs_nodup : elimFlValArrs.Nodup := by decide

private theorem sep_carve_sub {H A1 A2 F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ (A1 ⋆ A2) ⋆ F ⋆ R) m ↔ (H ⋆ A1 ⋆ F ⋆ (A2 ⋆ R)) m := by
  have h : (H ⋆ (A1 ⋆ A2) ⋆ F ⋆ R) = (H ⋆ A1 ⋆ F ⋆ (A2 ⋆ R)) := by ac_rfl
  rw [h]

private theorem sep_carve1 {H A1 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ emp) ⋆ Rest) ⋆ F ⋆ R) m ↔ (H ⋆ (A1 ⋆ (Rest ⋆ (F ⋆ R)))) m := by
  simp only [sep_emp]
  have h : (H ⋆ (A1 ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ (A1 ⋆ (Rest ⋆ (F ⋆ R)))) := by ac_rfl
  rw [h]

private theorem sep_carve2 {H A1 A2 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ emp)) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ (A1 ⋆ (A2 ⋆ (Rest ⋆ (F ⋆ R))))) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ A2) ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ (A1 ⋆ (A2 ⋆ (Rest ⋆ (F ⋆ R))))) := by ac_rfl
  rw [h]

private theorem sep_carve3 {H A1 A2 A3 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ emp))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (Rest ⋆ (F ⋆ R)))))) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (Rest ⋆ (F ⋆ R)))))) := by ac_rfl
  rw [h]

private theorem sep_carve_pop {H A1 A2 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ emp)) ⋆ Rest) ⋆ F ⋆ R) m ↔ (H ⋆ A1 ⋆ A2 ⋆ (Rest ⋆ F ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ A2) ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ A1 ⋆ A2 ⋆ (Rest ⋆ F ⋆ R)) := by ac_rfl
  rw [h]

private theorem sep_carve_push {H A1 A2 A3 A4 A5 A6 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ emp)))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ (Rest ⋆ F ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ A6))))) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ (Rest ⋆ F ⋆ R)) := by ac_rfl
  rw [h]

private theorem sep_carve_nbrs {H A1 A2 A3 A4 A5 A6 A7 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ emp))))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (Rest ⋆ F ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ A7)))))) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ (Rest ⋆ F ⋆ R)) := by ac_rfl
  rw [h]

private theorem sep_lr4 {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ P3))) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3) m := by
  have h : (P0 ⋆ (P1 ⋆ (P2 ⋆ P3))) = (P0 ⋆ P1 ⋆ P2 ⋆ P3) := by ac_rfl
  rw [h]

private theorem arrSet_rest_congr {h : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (heq : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h (elimVarsArrs.filter (· ∉ sub)) vs' =
      ArrSet h (elimVarsArrs.filter (· ∉ sub)) vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact heq a ha.2

/-! ## 2. Arithmetic & BitVector Helpers -/

public theorem elimVars_bv_inc {x : BitVec 64} {n : Nat}
    (hx : x.toNat < n) (hn : n < 2 ^ 63) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem elimVars_bv_dec {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat]

public theorem elimVars_u32_lt {v : BitVec 32} {cv : Nat}
    (h : (BitVec.zeroExtend 64 v).toNat < cv) : v.toNat < cv := by
  simpa only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64))] using h

public theorem elimVars_lex_dec {f1 f2 h1 h2 cv : Nat}
    (hf : f2 + 1 ≤ f1) (hh2 : h2 ≤ cv) :
    f2 * (cv + 1) + h2 < f1 * (cv + 1) + h1 := by
  have hle := Nat.mul_le_mul_right (cv + 1) hf
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

public theorem elimVars_bv8_eq_zero_of_sext32 {x : BitVec 8}
    (h : BitVec.signExtend 32 x = 0#32) : x = 0#8 := by
  revert x h; decide

public theorem elimVars_bveHeapIdx_cases {h : FullHdr} {hidx : BitVec 32}
    (heq : hidx.toNat = bveHeapIdx h) :
    (hidx.toNat = 4133 ∧ 16384 ≤ h.scratch_cap.toNat) ∨
    (hidx.toNat = 1059 ∧ h.scratch_cap.toNat < 16384) := by
  rw [heq]; unfold bveHeapIdx
  by_cases h16 : 16384 ≤ h.scratch_cap.toNat
  · left; simp [h16]
  · right; simp [h16]; omega

/-! ## 3. Bundled `ElimVarsInv` State & Transition Helpers -/

public structure ElimVarsInv (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  frame : ElimVarFrame h0 h
  bounds : DenseHdrBounds h
  cap : ElimVarsCapBounds h
  lens : ArrLensOk h elimVarsArrs vs
  wit : CoreWitnessInv F0 F_cur h vs
  lm : LitMarksClear h.max_vars.toNat vs.lit_mark
  tmk : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  ll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  dense : h.dense_mode ≠ 0#64
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  mem : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs ⋆ F hp h ⋆ R) m

public theorem elimVars_unsat_of_inc {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  coreWitnessInv_inconsistent_unsat hs.wit hinc

public theorem elimVars_finish {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.tmk hs.nodup hs.ll hr huns
    hs.gu23 hs.mem

public theorem elimVars_carve_mclr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.min_clr vs.min_clr ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimMclrArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimMclrArrs elimMclrArrs_sub
    elimVarsArrs_nodup elimMclrArrs_nodup] at hm
  exact sep_carve1.mp hm

public theorem elimVars_carve_ws1 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimWs1Arrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimWs1Arrs elimWs1Arrs_sub
    elimVarsArrs_nodup elimWs1Arrs_nodup] at hm
  exact sep_carve1.mp hm

public theorem elimVars_carve_fl {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimFlArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimFlArrs elimFlArrs_sub
    elimVarsArrs_nodup elimFlArrs_nodup] at hm
  exact sep_carve1.mp hm

public theorem elimVars_carve_fv {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
      (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarsArrs.filter (· ∉ elimFlValArrs)) vs ⋆ (F hp h ⋆ R))))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimFlValArrs elimFlValArrs_sub
    elimVarsArrs_nodup elimFlValArrs_nodup] at hm
  exact sep_carve2.mp hm

public theorem elimVars_carve_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimScrArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimScrArrs elimScrArrs_sub
    elimVarsArrs_nodup elimScrArrs_nodup] at hm
  exact sep_carve1.mp hm

/-- Generic non-structural scalar header field update on `ElimVarsInv`. -/
public theorem elimVars_set_scalar {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent) (hfu : h'.fuel.toNat ≤ h.fuel.toNat)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hdel : h'.delayed_len = h.delayed_len)
    (hel : h'.extend_len = h.extend_len) (htl : h'.tmp_len = h.tmp_len)
    (hdc : h'.d.cur = h.d.cur) (hdv : h'.d.val = h.d.val)
    (hm' : (Eq (h'.At hp) ⋆ (ArrSet h elimVarsArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs m' := by
  have hm_l := sep_lr4.mp hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hcfg, hcv.trans hs.frame.cur_vars, hmcl.trans hs.frame.min_clr_len,
     hdel.trans hs.frame.delayed_len, hdc.trans hs.frame.d_cur, hdv.trans hs.frame.d_val,
     by rw [hel, hec]; exact hs.frame.extend_len_le,
     by rw [htl, hmv]; exact hs.frame.tmp_len_le,
     Nat.le_trans hfu hs.frame.fuel_le, hdm.trans hs.frame.dense_mode,
     hcl.trans hs.frame.cur_level_zero⟩
  have hb' : DenseHdrBounds h' :=
    ⟨by rw [hmv]; exact hs.bounds.max_vars_lt, by rw [hac]; exact hs.bounds.arena_cap_lt,
     by rw [hwc]; exact hs.bounds.wcap_lt, by rw [hcv, hmv]; exact hs.bounds.cur_vars_le,
     by rw [hal, hac]; exact hs.bounds.arena_len_le, by rw [hwl, hwc]; exact hs.bounds.wlen_le,
     by rw [hte, hcv]; exact hs.bounds.trail_end_le,
     by rw [hpr, hte]; exact hs.bounds.propagated_le⟩
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      by rw [hel, hec]; exact hs.cap.elim.extend_len_le,
      by rw [htl, hmv]; exact hs.cap.elim.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩
  have hl' : ArrLensOk h' elimVarsArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hcfg]; exact hs.lens a ha
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    coreWitnessInv_congr hs.wit hcv hal hwl hdm hcl hte
      (by rw [hinc]; exact hs.wit.inconsistent_sound) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg]; exact hm_l
  exact ⟨hfr', hb', hcap', hl', hw', by rw [hmv]; exact hs.lm, by rw [hcv]; exact hs.tmk,
    by rw [hal]; exact hs.nodup, by rw [hal]; exact hs.ll,
    by rw [hdm]; exact hs.dense, hs.gu23, hmem'⟩

public theorem elimVars_update_mclr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {mc' : List (BitVec 32)} (hlen : mc'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.min_clr mc' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimMclrArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with min_clr := mc' } m' := by
  let vs' : ArrVals := { vs with min_clr := mc' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimMclrArrs elimMclrArrs_sub
      elimVarsArrs_nodup elimMclrArrs_nodup,
      arrSet_rest_congr (sub := elimMclrArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll,
    hs.dense, hs.gu23, hmem'⟩

public theorem elimVars_update_ws1 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {ws1' : List (BitVec 32)} (hlen : ws1'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.work_stk1 ws1' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimWs1Arrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with work_stk1 := ws1' } m' := by
  let vs' : ArrVals := { vs with work_stk1 := ws1' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimWs1Arrs elimWs1Arrs_sub
      elimVarsArrs_nodup elimWs1Arrs_nodup,
      arrSet_rest_congr (sub := elimWs1Arrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll,
    hs.dense, hs.gu23, hmem'⟩

public theorem elimVars_update_flags {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hlen : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimFlArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' := by
  let vs' : ArrVals := { vs with flags := fl' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimFlArrs elimFlArrs_sub
      elimVarsArrs_nodup elimFlArrs_nodup,
      arrSet_rest_congr (sub := elimFlArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll,
    hs.dense, hs.gu23, hmem'⟩

public theorem elimVars_update_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hlen : scr'.length = h.scratch_cap.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimScrArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' := by
  let vs' : ArrVals := { vs with scratch_buf := scr' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimScrArrs elimScrArrs_sub
      elimVarsArrs_nodup elimScrArrs_nodup,
      arrSet_rest_congr (sub := elimScrArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll,
    hs.dense, hs.gu23, hmem'⟩

public theorem elimVars_update_flags_fuel {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hlen : fl'.length = h.max_vars.toNat)
    {fu' : BitVec 64} (hfu : fu'.toNat ≤ h.fuel.toNat)
    (hm' : (Eq ((h.set_fuel fu').At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarsArrs.filter (· ∉ elimFlValArrs)) vs ⋆ (F hp h ⋆ R))))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R (h.set_fuel fu') { vs with flags := fl' } m' := by
  let h' := h.set_fuel fu'
  let vs' : ArrVals := { vs with flags := fl' }
  have hcfg : h.CfgEq h' := rfl
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨hs.cap.elim.scratch_cap_lt, hs.cap.elim.extend_cap_lt,
      hs.cap.elim.extend_len_le, hs.cap.elim.tmp_len_le⟩, hs.cap.red_cap_lt⟩
  have hl' : ArrLensOk h' elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     Nat.le_trans hfu hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg,
      ArrSet.carve (h := h) (vs := vs') elimFlValArrs elimFlValArrs_sub
        elimVarsArrs_nodup elimFlValArrs_nodup,
      arrSet_rest_congr (sub := elimFlValArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve2.mpr hm'
  exact ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll, hs.dense,
    hs.gu23, hmem'⟩

/-! ## 4. Callee Transition Bridges on `ElimVarsInv` -/

public theorem elimVars_call_fwd {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp res_lim : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (fs : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (fs = 20#64 → F0.Unsat) → wp Γ Q X (k (fs, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_forward_subsume_during_elimination"
      (Arg.var hp, Arg.var res_lim, ()) k) m := by
  refine wp_call_of_spec _ _ (hFwd (hp, res_lim, ()) m _ _ ?_)
  dsimp only [forwardSubsumeDuringEliminationSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) forwardSubArrs elimVars_fwd_sub
    elimVarsArrs_nodup forwardSubArrs_nodup] at hm_c
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ forwardSubArrs)) vs ⋆ R,
    hs.bounds, ⟨hs.cap.red_cap_lt, hs.cap.elim.scratch_cap_lt⟩,
    fun a ha => hs.lens a (elimVars_fwd_sub ha), hs.wit, hs.lm,
    hs.nodup, hs.frame.cur_level_zero, hs.dense, sep_carve_sub.mp hm_c,
    fun fs h' vs' m' hfr' hb' hl' hw' hlm' hnd' hmono _ huns hgu23' hm' => ?_⟩
  let vsU := mergeArrVals forwardSubArrs vs' vs
  have hlU : ArrLensOk h' elimVarsArrs vsU := fun a ha => by
    by_cases hm : a ∈ forwardSubArrs
    · simp only [vsU, mergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, mergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.hdr.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) forwardSubArrs elimVars_fwd_sub
      elimVarsArrs_nodup forwardSubArrs_nodup]
    have h1 : ArrSet h' forwardSubArrs vsU = ArrSet h' forwardSubArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarsArrs.filter (· ∉ forwardSubArrs)) vsU =
        ArrSet h (elimVarsArrs.filter (· ∉ forwardSubArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.hdr.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_carve_sub.mpr hm'
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
    rw [this]; exact hlm'
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      mergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.hdr.cur_vars]; exact hs.tmk
  have hndU : ArenaVarsNodup h'.arena_len.toNat vsU.arena := by
    have : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
    rw [this]; exact hnd'
  have hllU : LastLearnedWf h'.arena_len.toNat vsU.arena vsU.last_learned := by
    have harU : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
    have hll_eq : vsU.last_learned = vs.last_learned :=
      mergeArrVals_not_mem (a := .last_learned) (by decide)
    rw [hll_eq]
    exact lastLearnedWf_mono hs.ll (fun cr hcr => by rw [harU, hmono]; exact hcr)
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide))
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.hdr.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.hdr.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfr'.hdr.cfg
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      by rw [hfr'.hdr.extend_len, hec]; exact hs.cap.elim.extend_len_le,
      by rw [hfr'.hdr.tmp_len, hmv]; exact hs.cap.elim.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩
  have hefr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hfr'.hdr.cfg, hfr'.hdr.cur_vars.trans hs.frame.cur_vars,
     hfr'.hdr.min_clr_len.trans hs.frame.min_clr_len,
     hfr'.hdr.delayed_len.trans hs.frame.delayed_len,
     hfr'.hdr.d_cur.trans hs.frame.d_cur, hfr'.hdr.d_val.trans hs.frame.d_val,
     hcap'.elim.extend_len_le, hcap'.elim.tmp_len_le,
     by rw [hfr'.fuel]; exact hs.frame.fuel_le,
     hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level_zero⟩
  have hguU : vsU.glue_used[23]? = vs0.glue_used[23]? := by
    have h1 : vsU.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
    rw [h1, hgu23']; exact hs.gu23
  exact hK fs h' vsU m'
    ⟨hefr', hb', hcap', hlU, hwU, hlmU, htmkU, hndU, hllU,
     by rw [hfr'.dense_mode]; exact hs.dense, hguU, hmemU⟩ huns

public theorem elimVars_call_flush_connected {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {has_heap : Bool}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hFl : Γ.Has "kissat_bve_flush_units_while_connected"
      (bveFlushUnitsWhileConnectedSpecWith F))
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhi : has_heap = true → 2048 ≤ h.scratch_cap.toNat →
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (has_heap = true → 2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (ok = false → F0.Unsat) → h'.fuel = h.fuel → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, .bool]) "kissat_bve_flush_units_while_connected"
      (Arg.var hp, Arg.imm has_heap, ()) k) m := by
  refine wp_call_of_spec _ _ (hFl (hp, has_heap, ()) m _ _ ?_)
  dsimp only [bveFlushUnitsWhileConnectedSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) bveFlushArrs elimVars_bve_flush_sub
    elimVarsArrs_nodup bveFlushArrs_nodup] at hm_c
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ bveFlushArrs)) vs ⋆ R,
    hs.bounds, hs.cap.elim.scratch_cap_lt, fun a ha => hs.lens a (elimVars_bve_flush_sub ha),
    hs.wit, hs.nodup, hs.frame.cur_level_zero, hs.dense, hhi, sep_carve_sub.mp hm_c,
    fun ok h' vs' m' hfr' hb' hl' hw' hnd' hrefs' hft' _ hhi_post huns hm' => ?_⟩
  let vsU := mergeArrVals bveFlushArrs vs' vs
  have hlU : ArrLensOk h' elimVarsArrs vsU := fun a ha => by
    by_cases hm : a ∈ bveFlushArrs
    · simp only [vsU, mergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, mergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) bveFlushArrs elimVars_bve_flush_sub
      elimVarsArrs_nodup bveFlushArrs_nodup]
    have h1 : ArrSet h' bveFlushArrs vsU = ArrSet h' bveFlushArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarsArrs.filter (· ∉ bveFlushArrs)) vsU =
        ArrSet h (elimVarsArrs.filter (· ∉ bveFlushArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_carve_sub.mpr hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfr'.cfg
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this, hmv]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      mergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.cur_vars]; exact hs.tmk
  have harU : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hndU : ArenaVarsNodup h'.arena_len.toNat vsU.arena := by
    rw [harU]; exact hnd'
  have hllU : LastLearnedWf h'.arena_len.toNat vsU.arena vsU.last_learned := by
    have hll_eq : vsU.last_learned = vs.last_learned :=
      mergeArrVals_not_mem (a := .last_learned) (by decide)
    rw [hll_eq]
    exact lastLearnedWf_mono hs.ll (fun cr hcr => by rw [harU, hrefs']; exact hcr)
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      ((mergeArrVals_not_mem (a := .frame_trail) (by decide)).trans hft'.symm)
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide))
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      by rw [hfr'.extend_len, hec]; exact hs.cap.elim.extend_len_le,
      by rw [hfr'.tmp_len, hmv]; exact hs.cap.elim.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩
  have hefr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hfr'.cfg, hfr'.cur_vars.trans hs.frame.cur_vars,
     hfr'.min_clr_len.trans hs.frame.min_clr_len,
     hfr'.delayed_len.trans hs.frame.delayed_len,
     hfr'.d_cur.trans hs.frame.d_cur, hfr'.d_val.trans hs.frame.d_val,
     hcap'.elim.extend_len_le, hcap'.elim.tmp_len_le,
     by rw [hfr'.fuel]; exact hs.frame.fuel_le,
     hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level_zero⟩
  have hhiU : has_heap = true → 2048 ≤ h'.scratch_cap.toNat →
      (vsU.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat := by
    intro hht h2048
    have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
      mergeArrVals_mem (a := .scratch_buf) (by decide)
    rw [hscrU]
    exact (hhi_post hht (by rw [← hsc]; exact h2048)).2
  have hguU : vsU.glue_used = vs.glue_used := mergeArrVals_not_mem (a := .glue_used) (by decide)
  exact hK ok h' vsU m'
    ⟨hefr', hb', hcap', hlU, hwU, hlmU, htmkU, hndU, hllU,
     by rw [hfr'.dense_mode]; exact hs.dense, by rw [hguU]; exact hs.gu23,
       hmemU⟩ hhiU huns hfr'.fuel

public theorem elimVars_call_push {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp hlen : BitVec 64} {v : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhlen : hlen.toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (hlen' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      hlen'.toNat ≤ h.cur_vars.toNat →
      ElimVarsInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.work_stk2 = vs.work_stk2 → wp Γ Q X (k (hlen', ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "kissat_elim_heap_push"
      (Arg.var hp, Arg.var hlen, Arg.var v, ()) k) m := by
  refine wp_call_of_spec _ _ (hPush (hp, hlen, v, ()) m _ _ ?_)
  dsimp only [elimHeapPushSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimPushArrs elimPushArrs_sub
    elimVarsArrs_nodup elimPushArrs_nodup] at hm_c
  have hok : ElimHeapPushOk h vs.watch_vec vs.watch_stk vs.q_stamp vs.work_stk1 vs.score
      vs.sim_sig :=
    ⟨⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
      hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide),
      hs.lens .q_stamp (by decide), hs.lens .score (by decide)⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.cur_vars_le,
      hs.lens .work_stk1 (by decide), hs.lens .sim_sig (by decide)⟩⟩
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hmw := hs.wit.watches
    unfold ModeWatchesInv at hmw
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hmw
    exact hmw.1
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.q_stamp, vs.work_stk1, vs.score, vs.sim_sig,
    ArrSet h (elimVarsArrs.filter (· ∉ elimPushArrs)) vs ⋆ F hp h ⋆ R,
    hok, hlay, sep_carve_push.mp hm_c,
    fun hlen' ws1' ss' m' hws1 hss hle hm' => ?_⟩
  let vs' : ArrVals := { vs with work_stk1 := ws1', sim_sig := ss' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hws1 | exact hss
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimPushArrs elimPushArrs_sub
      elimVarsArrs_nodup elimPushArrs_nodup,
      arrSet_rest_congr (sub := elimPushArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve_push.mpr hm'
  exact hK hlen' vs' m' (hle hhlen)
    ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll,
     hs.dense, hs.gu23, hmem'⟩ rfl

public theorem elimVars_call_pop {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp hlen : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (v : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h vs' m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_elim_heap_pop"
      (Arg.var hp, Arg.var hlen, ()) k) m := by
  refine wp_call_of_spec _ _ (hPop (hp, hlen, ()) m _ _ ?_)
  dsimp only [elimHeapPopSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimPopArrs elimPopArrs_sub
    elimVarsArrs_nodup elimPopArrs_nodup] at hm_c
  refine ⟨h, vs.work_stk1, vs.sim_sig,
    ArrSet h (elimVarsArrs.filter (· ∉ elimPopArrs)) vs ⋆ F hp h ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.cur_vars_le,
     hs.lens .work_stk1 (by decide), hs.lens .sim_sig (by decide)⟩,
    sep_carve_pop.mp hm_c, fun v ws1' m' hws1 hm' => ?_⟩
  let vs' : ArrVals := { vs with work_stk1 := ws1' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hws1
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimPopArrs elimPopArrs_sub
      elimVarsArrs_nodup elimPopArrs_nodup,
      arrSet_rest_congr (sub := elimPopArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve_pop.mpr hm'
  exact hK v vs' m'
    ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.ll,
     hs.dense, hs.gu23, hmem'⟩

public theorem elimVars_call_elimVar {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F))
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hv : v.toNat < h.cur_vars.toNat)
    (hval0 : vs.values[2 * v.toNat]?.getD 0#8 = 0#8)
    (hhi : 2048 ≤ h.scratch_cap.toNat →
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (st : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (st = 20#64 → F0.Unsat) → h'.fuel.toNat ≤ h.fuel.toNat → wp Γ Q X (k (st, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "kissat_eliminate_variable"
      (Arg.var hp, Arg.var v, ()) k) m := by
  refine wp_call_of_spec _ _ (hVar (hp, v, ()) m _ _ ?_)
  dsimp only [eliminateVariableSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimVarArrs elimVars_var_sub
    elimVarsArrs_nodup elimVarArrs_nodup] at hm_c
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ elimVarArrs)) vs ⋆ R,
    hs.bounds, hs.cap.elim, fun a ha => hs.lens a (elimVars_var_sub ha), hs.wit, hs.lm, hs.tmk,
    hs.nodup, hs.frame.cur_level_zero, hs.dense, hv, hval0, hhi, sep_carve_sub.mp hm_c,
    fun st h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hhi' hmono _ huns hgu23' hm' => ?_⟩
  let vsU := mergeArrVals elimVarArrs vs' vs
  have hlU : ArrLensOk h' elimVarsArrs vsU := fun a ha => by
    by_cases hm : a ∈ elimVarArrs
    · simp only [vsU, mergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, mergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) elimVarArrs elimVars_var_sub
      elimVarsArrs_nodup elimVarArrs_nodup]
    have h1 : ArrSet h' elimVarArrs vsU = ArrSet h' elimVarArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarsArrs.filter (· ∉ elimVarArrs)) vsU =
        ArrSet h (elimVarsArrs.filter (· ∉ elimVarArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_carve_sub.mpr hm'
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
    rw [this]; exact hlm'
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs'.tarjan_mark :=
      mergeArrVals_mem (a := .tarjan_mark) (by decide)
    rw [this]; exact htmk'
  have hndU : ArenaVarsNodup h'.arena_len.toNat vsU.arena := by
    have : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
    rw [this]; exact hnd'
  have hllU : LastLearnedWf h'.arena_len.toNat vsU.arena vsU.last_learned := by
    have harU : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
    have hll_eq : vsU.last_learned = vs.last_learned :=
      mergeArrVals_not_mem (a := .last_learned) (by decide)
    rw [hll_eq]
    exact lastLearnedWf_mono hs.ll (fun cr hcr => by rw [harU]; exact hmono cr hcr)
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide))
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfr'.cfg
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      hfr'.extend_len_le, hfr'.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩
  have hhiU : 2048 ≤ h'.scratch_cap.toNat →
      (vsU.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat := by
    intro h2048
    have : vsU.scratch_buf = vs'.scratch_buf :=
      mergeArrVals_mem (a := .scratch_buf) (by decide)
    rw [this]; exact hhi' h2048
  have hguU : vsU.glue_used[23]? = vs0.glue_used[23]? := by
    have : vsU.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
    rw [this, hgu23']; exact hs.gu23
  exact hK st h' vsU m'
    ⟨hs.frame.trans hfr', hb', hcap', hlU, hwU, hlmU, htmkU, hndU, hllU,
     by rw [hfr'.dense_mode]; exact hs.dense, hguU, hmemU⟩ hhiU huns hfr'.fuel_le

private theorem denseWatchSliceOk_of_binOnly {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    DenseWatchSliceOk F_cur cv alen ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hw hhi hne hot hent _ ih => exact .bin hw hhi hne hot hent ih

public theorem elimVars_call_flush_and_collect {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hFlL : Γ.Has "kissat_flush_large_connected" (flushLargeConnectedSpecWith F))
    (hCol : Γ.Has "kissat_dense_collect" (denseCollectSpecWith F))
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs' m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := []) "kissat_flush_large_connected" (Arg.var hp, ()) fun _ =>
       Expr.call (as := [i64]) (bs := []) "kissat_dense_collect" (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hFlL (hp, ()) m _ _ ?_)
  dsimp only [flushLargeConnectedSpecWith, vals, Arg.val]
  have hm_c1 := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) watchPushArrs elimVars_flush_large_sub
    elimVarsArrs_nodup elimVars_flush_large_nodup] at hm_c1
  refine ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    ArrSet h (elimVarsArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le⟩,
    fun a ha => hs.lens a (elimVars_flush_large_sub ha), hs.wit.watches, sep_carve_sub.mp hm_c1,
    fun wvec1 wstk1 wsort1 wlen1 wu1 m1 hwb1 hl1 hbw1 hm1 => ?_⟩
  let h1 := (h.set_wlen wlen1).set_wusable wu1
  let vs1_sub := ((vs.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
  let vs1 := mergeArrVals watchPushArrs vs1_sub vs
  have hcfg1 : h.CfgEq h1 := rfl
  have hl1_all : ArrLensOk h1 elimVarsArrs vs1 := fun a ha => by
    by_cases hm : a ∈ watchPushArrs
    · simp only [vs1, mergeArrVals_mem hm]; exact hl1 a hm
    · simp only [vs1, mergeArrVals_not_mem hm, expectedArrLen_congr_hdr hcfg1]
      exact hs.lens a ha
  have hmem1 : (Eq (h1.At hp) ⋆ ArrSet h1 elimVarsArrs vs1 ⋆ F hp h1 ⋆ R) m1 := by
    rw [ArrSet.carve (h := h1) (vs := vs1) watchPushArrs elimVars_flush_large_sub
      elimVarsArrs_nodup elimVars_flush_large_nodup]
    have h1a : ArrSet h1 watchPushArrs vs1 = ArrSet h1 watchPushArrs vs1_sub :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2a : ArrSet h1 (elimVarsArrs.filter (· ∉ watchPushArrs)) vs1 =
        ArrSet h (elimVarsArrs.filter (· ∉ watchPushArrs)) vs := by
      rw [ArrSet.congr_hdr hcfg1.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1a, h2a]
    exact sep_carve_sub.mpr hm1
  have har1 : vs1.arena = vs.arena := mergeArrVals_not_mem (a := .arena) (by decide)
  refine wp_call_of_spec _ _ (hCol (hp, ()) m1 _ _ ?_)
  dsimp only [denseCollectSpecWith, vals, Arg.val]
  have hm_c2 := hmem1
  rw [ArrSet.carve (h := h1) (vs := vs1) collectDenseArrs elimVars_dense_collect_sub
    elimVarsArrs_nodup elimVars_dense_collect_nodup] at hm_c2
  refine ⟨h1, F_cur, vs1, ArrSet h1 (elimVarsArrs.filter (· ∉ collectDenseArrs)) vs1 ⋆ R,
    hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.cur_vars_le, hs.bounds.arena_len_le,
    fun a ha => hl1_all a (elimVars_dense_collect_sub ha),
    by rw [har1]; exact hs.wit.arena, by rw [har1]; exact hs.nodup, sep_carve_sub.mp hm_c2,
    fun alen2 fred2 ni2 nr2 ar2 ll2 m2 hal2 hl2 ha2 hnd2 hll2 hsrch2 _ hm2 => ?_⟩
  let h2 := ((((h1.set_arena_len alen2).set_arena_garbage 0#64).set_first_reducible
    fred2).set_num_irred ni2).set_num_redundant nr2
  let vs2_sub := (vs1.set .arena ar2).set .last_learned ll2
  let vs2 := mergeArrVals collectDenseArrs vs2_sub vs1
  have hcfg2 : h1.CfgEq h2 := rfl
  have hl2_all : ArrLensOk h2 elimVarsArrs vs2 := fun a ha => by
    by_cases hm : a ∈ collectDenseArrs
    · simp only [vs2, mergeArrVals_mem hm]; exact hl2 a hm
    · simp only [vs2, mergeArrVals_not_mem hm, expectedArrLen_congr_hdr hcfg2]
      exact hl1_all a ha
  have hmem2 : (Eq (h2.At hp) ⋆ ArrSet h2 elimVarsArrs vs2 ⋆ F hp h2 ⋆ R) m2 := by
    rw [ArrSet.carve (h := h2) (vs := vs2) collectDenseArrs elimVars_dense_collect_sub
      elimVarsArrs_nodup elimVars_dense_collect_nodup]
    have h1b : ArrSet h2 collectDenseArrs vs2 = ArrSet h2 collectDenseArrs vs2_sub :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2b : ArrSet h2 (elimVarsArrs.filter (· ∉ collectDenseArrs)) vs2 =
        ArrSet h1 (elimVarsArrs.filter (· ∉ collectDenseArrs)) vs1 := by
      rw [ArrSet.congr_hdr hcfg2.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1b, h2b]
    exact sep_carve_sub.mpr hm2
  have har2 : vs2.arena = ar2 := by
    have : vs2.arena = vs2_sub.arena := mergeArrVals_mem (a := .arena) (by decide)
    simpa only [vs2_sub, ArrVals.set] using this
  have hll2_eq : vs2.last_learned = ll2 := by
    have : vs2.last_learned = vs2_sub.last_learned :=
      mergeArrVals_mem (a := .last_learned) (by decide)
    simpa only [vs2_sub, ArrVals.set] using this
  have hwv2 : vs2.watch_vec = wvec1 := by
    have h1w : vs2.watch_vec = vs1.watch_vec :=
      mergeArrVals_not_mem (a := .watch_vec) (by decide)
    have h2w : vs1.watch_vec = vs1_sub.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
    rw [h1w, h2w]; simp only [vs1_sub, ArrVals.set]
  have hws2 : vs2.watch_stk = wstk1 := by
    have h1w : vs2.watch_stk = vs1.watch_stk :=
      mergeArrVals_not_mem (a := .watch_stk) (by decide)
    have h2w : vs1.watch_stk = vs1_sub.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
    rw [h1w, h2w]; simp only [vs1_sub, ArrVals.set]
  have hval2 : vs2.values = vs.values :=
    (mergeArrVals_not_mem (a := .values) (by decide)).trans
      (mergeArrVals_not_mem (a := .values) (by decide))
  have hlev2 : vs2.level = vs.level :=
    (mergeArrVals_not_mem (a := .level) (by decide)).trans
      (mergeArrVals_not_mem (a := .level) (by decide))
  have hrsn2 : vs2.reason = vs.reason :=
    (mergeArrVals_not_mem (a := .reason) (by decide)).trans
      (mergeArrVals_not_mem (a := .reason) (by decide))
  have htr2 : vs2.trail = vs.trail :=
    (mergeArrVals_not_mem (a := .trail) (by decide)).trans
      (mergeArrVals_not_mem (a := .trail) (by decide))
  have htp2 : vs2.trail_pos = vs.trail_pos :=
    (mergeArrVals_not_mem (a := .trail_pos) (by decide)).trans
      (mergeArrVals_not_mem (a := .trail_pos) (by decide))
  have hft2 : vs2.frame_trail = vs.frame_trail :=
    (mergeArrVals_not_mem (a := .frame_trail) (by decide)).trans
      (mergeArrVals_not_mem (a := .frame_trail) (by decide))
  have hlm2 : vs2.lit_mark = vs.lit_mark :=
    (mergeArrVals_not_mem (a := .lit_mark) (by decide)).trans
      (mergeArrVals_not_mem (a := .lit_mark) (by decide))
  have htmk2 : vs2.tarjan_mark = vs.tarjan_mark :=
    (mergeArrVals_not_mem (a := .tarjan_mark) (by decide)).trans
      (mergeArrVals_not_mem (a := .tarjan_mark) (by decide))
  have hwat2 : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      h2.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk := by
    unfold ModeWatchesInv
    rw [ite_eq_right (fun hd => absurd hd (show h2.dense_mode ≠ 0#64 from hs.dense)), hwv2, hws2]
    exact ⟨hbw1.layout, fun l hl => denseWatchSliceOk_of_binOnly (hbw1.slices l hl)⟩
  have hrsn_none : ∀ idx < h.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro idx hidx
    have hlv := hs.wit.lvl_le idx hidx
    rw [hs.frame.cur_level_zero] at hlv
    exact hs.wit.level0_rsn_none idx hidx (by change _ ≤ 0 at hlv; omega)
  have hw2 : CoreWitnessInv F0 F_cur h2 vs2 :=
    { ext_sound := hs.wit.ext_sound
      inconsistent_sound := hs.wit.inconsistent_sound
      arena := by rw [har2]; exact ha2
      watches := hwat2
      cur_level_le := hs.wit.cur_level_le
      trail_lits_lt := by rw [htr2]; exact hs.wit.trail_lits_lt
      trail_vars_nodup := by rw [htr2]; exact hs.wit.trail_vars_nodup
      vals_domain := by rw [hval2]; exact hs.wit.vals_domain
      vals_neg_iff := by rw [hval2]; exact hs.wit.vals_neg_iff
      trail_vals_true := by rw [htr2, hval2]; exact hs.wit.trail_vals_true
      vals_pos_on_trail := by rw [hval2, hlev2, htr2]; exact hs.wit.vals_pos_on_trail
      vals_lvl_le := by rw [hval2, hlev2]; exact hs.wit.vals_lvl_le
      dec_earliest := by rw [hlev2, htr2, hrsn2]; exact hs.wit.dec_earliest
      levels_inhabited := by rw [hlev2, htr2]; exact hs.wit.levels_inhabited
      vals_level0_sound := by rw [hval2, hlev2]; exact hs.wit.vals_level0_sound
      trail_pos_inv := by rw [htp2, htr2]; exact hs.wit.trail_pos_inv
      vals_level0_rsn_none := by rw [hval2, hlev2, hrsn2]; exact hs.wit.vals_level0_rsn_none
      frame_trail_lt := by rw [hft2]; exact hs.wit.frame_trail_lt
      frame_trail_mono := by rw [hft2]; exact hs.wit.frame_trail_mono
      frame_trail_before_lt := by rw [hlev2, htr2, hft2]; exact hs.wit.frame_trail_before_lt
      reason_inv := fun idx hidx hrsn => by
        rw [htr2, hrsn2] at hrsn
        exact absurd (hrsn_none idx hidx) hrsn
      reason_lit_mem := fun idx hidx hrsn => by
        rw [htr2, hrsn2] at hrsn
        exact absurd (hrsn_none idx hidx) hrsn
      srch_ok := by
        rw [har2]; exact hsrch2 (by rw [har1]; exact hs.wit.srch_ok) }
  have hfr2 : ElimVarFrame h0 h2 :=
    ⟨hs.frame.cfg.trans (hcfg1.trans hcfg2), hs.frame.cur_vars, hs.frame.min_clr_len,
     hs.frame.delayed_len, hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le,
     hs.frame.tmp_len_le, hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hb2 : DenseHdrBounds h2 :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hal2, hwb1.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap2 : ElimVarsCapBounds h2 :=
    ⟨⟨hs.cap.elim.scratch_cap_lt, hs.cap.elim.extend_cap_lt,
      hs.cap.elim.extend_len_le, hs.cap.elim.tmp_len_le⟩, hs.cap.red_cap_lt⟩
  have hgu2 : vs2.glue_used = vs.glue_used :=
    (mergeArrVals_not_mem (a := .glue_used) (by decide)).trans
      (mergeArrVals_not_mem (a := .glue_used) (by decide))
  exact hK h2 vs2 m2
    ⟨hfr2, hb2, hcap2, hl2_all, hw2, by rw [hlm2]; exact hs.lm, by rw [htmk2]; exact hs.tmk,
     by rw [har2]; exact hnd2, by rw [har2, hll2_eq]; exact hll2, hs.dense,
     by rw [hgu2]; exact hs.gu23, hmem2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
