/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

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
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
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
public theorem elimVars_unit_sub : denseUnitArrs ⊆ elimVarsArrs :=
  fun _ ha => elimVarArrs_subset_elimVarsArrs (denseUnitArrs_subset_elimVarArrs ha)
public theorem elimVars_var_sub : elimVarArrs ⊆ elimVarsArrs :=
  elimVarArrs_subset_elimVarsArrs

@[expose] public def elimPushArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]
@[expose] public def elimPopArrs : List ArrayFieldTag := [.work_stk1, .sim_sig]
@[expose] public def elimNbrsArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk, .min_clr, .work_stk2]
@[expose] public def elimMclrArrs : List ArrayFieldTag := [.min_clr]
@[expose] public def elimWs1Arrs : List ArrayFieldTag := [.work_stk1]
@[expose] public def elimFlArrs : List ArrayFieldTag := [.flags]
@[expose] public def elimFlValArrs : List ArrayFieldTag := [.flags, .values]
@[expose] public def elimNbrPushArrs : List ArrayFieldTag := [.work_stk2, .flags, .values]

public theorem elimPushArrs_sub : elimPushArrs ⊆ elimVarsArrs := by decide
public theorem elimPushArrs_nodup : elimPushArrs.Nodup := by decide
public theorem elimPopArrs_sub : elimPopArrs ⊆ elimVarsArrs := by decide
public theorem elimPopArrs_nodup : elimPopArrs.Nodup := by decide
public theorem elimNbrsArrs_sub : elimNbrsArrs ⊆ elimVarsArrs := by decide
public theorem elimNbrsArrs_nodup : elimNbrsArrs.Nodup := by decide
public theorem elimMclrArrs_sub : elimMclrArrs ⊆ elimVarsArrs := by decide
public theorem elimMclrArrs_nodup : elimMclrArrs.Nodup := by decide
public theorem elimWs1Arrs_sub : elimWs1Arrs ⊆ elimVarsArrs := by decide
public theorem elimWs1Arrs_nodup : elimWs1Arrs.Nodup := by decide
public theorem elimFlArrs_sub : elimFlArrs ⊆ elimVarsArrs := by decide
public theorem elimFlArrs_nodup : elimFlArrs.Nodup := by decide
public theorem elimFlValArrs_sub : elimFlValArrs ⊆ elimVarsArrs := by decide
public theorem elimFlValArrs_nodup : elimFlValArrs.Nodup := by decide
public theorem elimNbrPushArrs_sub : elimNbrPushArrs ⊆ elimVarsArrs := by decide
public theorem elimNbrPushArrs_nodup : elimNbrPushArrs.Nodup := by decide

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
  refs_mono : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
    cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  dense : h.dense_mode ≠ 0#64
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
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.tmk hs.nodup hs.refs_mono hr huns hs.mem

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

public theorem elimVars_carve_nbr3 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (array (t := i32) h.flags vs.flags ⋆ (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarsArrs.filter (· ∉ elimNbrPushArrs)) vs ⋆ (F hp h ⋆ R)))))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimNbrPushArrs elimNbrPushArrs_sub
    elimVarsArrs_nodup elimNbrPushArrs_nodup] at hm
  exact sep_carve3.mp hm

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
    by rw [hal]; exact hs.nodup, by rw [hal]; exact hs.refs_mono,
    by rw [hdm]; exact hs.dense, hmem'⟩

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
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hmem'⟩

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
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hmem'⟩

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
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hmem'⟩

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
  exact ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hmem'⟩

public theorem elimVars_update_nbr_flags {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hlen : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (array (t := i32) h.flags fl' ⋆ (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarsArrs.filter (· ∉ elimNbrPushArrs)) vs ⋆ (F hp h ⋆ R)))))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' := by
  let vs' : ArrVals := { vs with flags := fl' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimNbrPushArrs elimNbrPushArrs_sub
      elimVarsArrs_nodup elimNbrPushArrs_nodup,
      arrSet_rest_congr (sub := elimNbrPushArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve3.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hmem'⟩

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
    fun fs h' vs' m' hfr' hb' hl' hw' hlm' hnd' hmono _ huns hm' => ?_⟩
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
  have hrefsU : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vsU.arena h'.arena_len.toNat := by
    have : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
    rw [this, hmono]; exact hs.refs_mono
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
  exact hK fs h' vsU m'
    ⟨hefr', hb', hcap', hlU, hwU, hlmU, htmkU, hndU, hrefsU,
     by rw [hfr'.dense_mode]; exact hs.dense, hmemU⟩ huns

public theorem elimVars_call_flush {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hFl : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWith F))
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (ok = false → F0.Unsat) → h'.fuel = h.fuel → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_dense_flush_units" (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hFl (hp, ()) m _ _ ?_)
  dsimp only [denseFlushUnitsSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) denseUnitArrs elimVars_unit_sub
    elimVarsArrs_nodup denseUnitArrs_nodup] at hm_c
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ denseUnitArrs)) vs ⋆ R,
    hs.bounds, fun a ha => hs.lens a (elimVars_unit_sub ha), hs.wit, hs.nodup,
    hs.frame.cur_level_zero, hs.dense, sep_carve_sub.mp hm_c,
    fun ok h' vs' m' hfr' hb' hl' hw' hnd' hl0' huns hm' => ?_⟩
  let vsU := mergeArrVals denseUnitArrs vs' vs
  have hlU : ArrLensOk h' elimVarsArrs vsU := fun a ha => by
    by_cases hm : a ∈ denseUnitArrs
    · simp only [vsU, mergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, mergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.hdr.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) denseUnitArrs elimVars_unit_sub
      elimVarsArrs_nodup denseUnitArrs_nodup]
    have h1 : ArrSet h' denseUnitArrs vsU = ArrSet h' denseUnitArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarsArrs.filter (· ∉ denseUnitArrs)) vsU =
        ArrSet h (elimVarsArrs.filter (· ∉ denseUnitArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.hdr.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_carve_sub.mpr hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.hdr.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.hdr.cfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfr'.hdr.cfg
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this, hmv]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      mergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.hdr.cur_vars]; exact hs.tmk
  have harU : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hndU : ArenaVarsNodup h'.arena_len.toNat vsU.arena := by
    rw [harU]; exact hnd'
  have hrefsU : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vsU.arena h'.arena_len.toNat := by
    rw [harU, hfr'.arena_refs]; exact hs.refs_mono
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
     hfr'.dense_mode.trans hs.frame.dense_mode, hl0'⟩
  exact hK ok h' vsU m'
    ⟨hefr', hb', hcap', hlU, hwU, hlmU, htmkU, hndU, hrefsU,
     by rw [hfr'.dense_mode]; exact hs.dense, hmemU⟩ huns hfr'.fuel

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
    ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
     hs.dense, hmem'⟩ rfl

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
    ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
     hs.dense, hmem'⟩

public theorem elimVars_call_nbrs {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hNbrs : Γ.Has "kissat_elim_collect_neighbors" elimCollectNeighborsSpec)
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (nn : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      nn.toNat ≤ h.cur_vars.toNat →
      ElimVarsInv F F0 F_cur hp h0 vs0 R h vs' m' → wp Γ Q X (k (nn, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "kissat_elim_collect_neighbors"
      (Arg.var hp, Arg.var v, ()) k) m := by
  refine wp_call_of_spec _ _ (hNbrs (hp, v, ()) m _ _ ?_)
  dsimp only [elimCollectNeighborsSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimNbrsArrs elimNbrsArrs_sub
    elimVarsArrs_nodup elimNbrsArrs_nodup] at hm_c
  have hok : ElimCollectNbrsOk h vs.values vs.flags vs.arena vs.watch_vec vs.watch_stk
      vs.min_clr vs.work_stk2 :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le,
     hs.lens .values (by decide), hs.lens .flags (by decide), hs.lens .arena (by decide),
     hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide),
     hs.lens .min_clr (by decide), hs.lens .work_stk2 (by decide)⟩
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hs.wit.watches
    unfold ModeWatchesInv at hmw
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hmw
    exact hmw
  refine ⟨h, F_cur, vs.values, vs.flags, vs.arena, vs.watch_vec, vs.watch_stk, vs.min_clr,
    vs.work_stk2, ArrSet h (elimVarsArrs.filter (· ∉ elimNbrsArrs)) vs ⋆ F hp h ⋆ R,
    hok, hs.wit.arena, hdw, sep_carve_nbrs.mp hm_c,
    fun nn mclr' ws2' m' hmc hws2 hnn _ hm' => ?_⟩
  let vs' : ArrVals := { vs with min_clr := mclr', work_stk2 := ws2' }
  have hl' : ArrLensOk h elimVarsArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hmc | exact hws2
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimNbrsArrs elimNbrsArrs_sub
      elimVarsArrs_nodup elimNbrsArrs_nodup,
      arrSet_rest_congr (sub := elimNbrsArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact sep_carve_nbrs.mpr hm'
  exact hK nn vs' m' hnn
    ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
     hs.dense, hmem'⟩

public theorem elimVars_call_elimVar {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F))
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (hv : v.toNat < h.cur_vars.toNat)
    (hK : ∀ (st : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs' m' →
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
    hs.nodup, hs.frame.cur_level_zero, hs.dense, hv, sep_carve_sub.mp hm_c,
    fun st h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hmono _ huns hm' => ?_⟩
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
  have hrefsU : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vsU.arena h'.arena_len.toNat := by
    have : vsU.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
    rw [this]; exact fun cr hcr => hmono cr (hs.refs_mono cr hcr)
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
  exact hK st h' vsU m'
    ⟨hs.frame.trans hfr', hb', hcap', hlU, hwU, hlmU, htmkU, hndU, hrefsU,
     by rw [hfr'.dense_mode]; exact hs.dense, hmemU⟩ huns hfr'.fuel_le

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
