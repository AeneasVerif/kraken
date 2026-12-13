/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Shared Invariant & Callee Bridges for `kissat_eliminate_variables`
(`Proofs.Eliminate.ElimVarsHelpers`)

Zero `public section`, zero `Src.*` imports, zero `Proof.*` imports.
Provides `ElimVarsInv`, scalar/array update lemmas, separation-logic carving helpers,
bitvector/lexicographic arithmetic helpers, and one-shot `ArrSet` callee bridges for
`kissat_eliminate_variables_wp_framed`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib

c0_arr_set_lens!

/-! ## 1. Subset Tags -/

@[expose] public def elimMclrArrs : List ArrayFieldTag := [.min_clr]
@[expose] public def elimWs1Arrs : List ArrayFieldTag := [.work_stk1]
@[expose] public def elimFlArrs : List ArrayFieldTag := [.flags]
@[expose] public def elimOccArrs : List ArrayFieldTag := [.watch_vec, .watch_stk, .work_stk2]

/-! ## 2. Arithmetic & BitVector Helpers -/

public theorem elimVars_bv_inc {x : BitVec 64} {n : Nat}
    (hx : x.toNat < n) (hn : n < 2 ^ 63) : (x + 1#64).toNat = x.toNat + 1 := by
  wnf_omega

public theorem elimVars_bv_dec {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  wnf_omega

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
  frame : ElimVarsFrame h0 h
  bounds : DenseHdrBounds h
  cap : ElimVarsCapBounds h
  lens : ArrLensOk h elimVarsArrs vs
  wit : CoreWitnessInv F0 F_cur h vs
  lm : LitMarksClear h.max_vars.toNat vs.lit_mark
  tmk : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  ll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  frok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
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
      ElimVarsFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.tmk hs.nodup hs.ll hs.frok hr huns
    hs.gu23 hs.mem

public theorem elimVars_carve_mclr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.min_clr vs.min_clr ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimMclrArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have _ := hs.mem; framecalc

public theorem elimVars_carve_ws1 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimWs1Arrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have _ := hs.mem; framecalc

public theorem elimVars_carve_fl {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimFlArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have _ := hs.mem; framecalc

public theorem elimVars_carve_fv {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
      (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarsArrs.filter (· ∉ ([.flags, .values] : List ArrayFieldTag))) vs ⋆
          (F hp h ⋆ R))))) m := by
  have _ := hs.mem; framecalc

public theorem elimVars_carve_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ ([.scratch_buf] : List ArrayFieldTag))) vs ⋆
        (F hp h ⋆ R)))) m := by
  have _ := hs.mem; framecalc

public theorem elimVars_carve_occ {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
      (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
          (ArrSet h (elimVarsArrs.filter (· ∉ elimOccArrs)) vs ⋆ (F hp h ⋆ R)))))) m := by
  have _ := hs.mem; framecalc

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
    (hfr : h'.first_reducible = h.first_reducible)
    (hm' : (Eq (h'.At hp) ⋆ (ArrSet h elimVarsArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h' vs m' := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have _ := hs.lens
  exact ⟨⟨hs.frame.cfg.trans hcfg, hcv.trans hs.frame.cur_vars, hmcl.trans hs.frame.min_clr_len,
     hdel.trans hs.frame.delayed_len, hdc.trans hs.frame.d_cur, hdv.trans hs.frame.d_val,
     by rw [hel, hec]; exact hs.frame.extend_len_le,
     by rw [htl, hmv]; exact hs.frame.tmp_len_le,
     Nat.le_trans hfu hs.frame.fuel_le, hdm.trans hs.frame.dense_mode,
     hcl.trans hs.frame.cur_level_zero⟩,
    ⟨by rw [hmv]; exact hs.bounds.max_vars_lt, by rw [hac]; exact hs.bounds.arena_cap_lt,
     by rw [hwc]; exact hs.bounds.wcap_lt, by rw [hcv, hmv]; exact hs.bounds.cur_vars_le,
     by rw [hal, hac]; exact hs.bounds.arena_len_le, by rw [hwl, hwc]; exact hs.bounds.wlen_le,
     by rw [hte, hcv]; exact hs.bounds.trail_end_le,
     by rw [hpr, hte]; exact hs.bounds.propagated_le⟩,
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      by rw [hel, hec]; exact hs.cap.elim.extend_len_le,
      by rw [htl, hmv]; exact hs.cap.elim.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩,
    by arr_lens_sub,
    coreWitnessInv_congr hs.wit hcv hal hwl hdm hcl hte
      (by rw [hinc]; exact hs.wit.inconsistent_sound) rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    by rw [hmv]; exact hs.lm, by rw [hcv]; exact hs.tmk,
    by rw [hal]; exact hs.nodup, by rw [hal]; exact hs.ll,
    by rw [hal, hfr]; exact hs.frok,
    by rw [hdm]; exact hs.dense, hs.gu23,
    by rw [← hF hp h h' hcfg]; framecalc⟩

public theorem elimVars_update_mclr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {mc' : List (BitVec 32)} (hlen : mc'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.min_clr mc' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimMclrArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with min_clr := mc' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .min_clr mc' hlen,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
   by fcarve [.min_clr]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

public theorem elimVars_update_ws1 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {ws1' : List (BitVec 32)} (hlen : ws1'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.work_stk1 ws1' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimWs1Arrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with work_stk1 := ws1' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .work_stk1 ws1' hlen,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
   by fcarve [.work_stk1]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

public theorem elimVars_update_ws2 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {ws2' : List (BitVec 32)} (hlen : ws2'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
      (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (array (t := i32) h.work_stk2 ws2' ⋆
          (ArrSet h (elimVarsArrs.filter (· ∉ elimOccArrs)) vs ⋆ (F hp h ⋆ R)))))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with work_stk2 := ws2' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .work_stk2 ws2' hlen,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
   by fcarve [.watch_vec, .watch_stk, .work_stk2]
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

public theorem elimVars_update_flags {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hlen : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ elimFlArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .flags fl' hlen,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
   by fcarve [.flags]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

public theorem elimVars_update_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hlen : scr'.length = h.scratch_cap.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (elimVarsArrs.filter (· ∉ ([.scratch_buf] : List ArrayFieldTag))) vs ⋆
        (F hp h ⋆ R)))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .scratch_buf scr' hlen,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
   by fcarve [.scratch_buf]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

public theorem elimVars_update_flags_fuel {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarsInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hlen : fl'.length = h.max_vars.toNat)
    {fu' : BitVec 64} (hfu : fu'.toNat ≤ h.fuel.toNat)
    (hm' : (Eq ((h.set_fuel fu').At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarsArrs.filter (· ∉ ([.flags, .values] : List ArrayFieldTag))) vs ⋆
          (F hp h ⋆ R))))) m') :
    ElimVarsInv F F0 F_cur hp h0 vs0 R (h.set_fuel fu') { vs with flags := fl' } m' := by
  let h' := h.set_fuel fu'
  have hcfg : h.CfgEq h' := rfl
  have _ := hs.lens
  exact ⟨⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     Nat.le_trans hfu hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩,
    ⟨⟨hs.cap.elim.scratch_cap_lt, hs.cap.elim.extend_cap_lt,
      hs.cap.elim.extend_len_le, hs.cap.elim.tmp_len_le⟩, hs.cap.red_cap_lt⟩,
    arrLensOk_subset_congr_hdr hcfg (fun _ x => x) (arrLensOk_set hs.lens .flags fl' hlen),
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
    by rw [← hF hp h h' hcfg]; fcarve [.flags, .values]
       simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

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
  have _ := hs.lens; have _ := hs.mem
  refine wp_call_of_spec _ _ (hFwd (hp, res_lim, ()) m _ _ ?_)
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ forwardSubArrs)) vs ⋆ R,
    hs.bounds, ⟨hs.cap.red_cap_lt, hs.cap.elim.scratch_cap_lt⟩, by arr_lens_sub, hs.wit, hs.lm,
    hs.nodup, hs.frame.cur_level_zero, hs.dense, by framecalc,
    fun fs h' vs' m' hfr' hb' hl' hw' hlm' hnd' hmono _ huns hgu23' hm' => ?_⟩
  let vsU := ArrVals.ofFn fun a => if a ∈ forwardSubArrs then vs' a else vs a
  have hcfg := hfr'.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      by rw [hfr'.hdr.extend_len, hec]; exact hs.cap.elim.extend_len_le,
      by rw [hfr'.hdr.tmp_len, hmv]; exact hs.cap.elim.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩
  exact hK fs h' vsU m'
    ⟨⟨hs.frame.cfg.trans hcfg, hfr'.hdr.cur_vars.trans hs.frame.cur_vars,
      hfr'.hdr.min_clr_len.trans hs.frame.min_clr_len,
      hfr'.hdr.delayed_len.trans hs.frame.delayed_len,
      hfr'.hdr.d_cur.trans hs.frame.d_cur, hfr'.hdr.d_val.trans hs.frame.d_val,
      hcap'.elim.extend_len_le, hcap'.elim.tmp_len_le,
      by rw [hfr'.fuel]; exact hs.frame.fuel_le,
      hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level_zero⟩,
     hb', hcap', arrLensOk_ofFn_merge hcfg hs.lens hl',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hlm', by rw [hfr'.hdr.cur_vars]; exact hs.tmk, hnd',
     lastLearnedWf_mono hs.ll
       (fun cr hcr => by change cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat; rwa [hmono]),
     by change FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
        rw [hfr'.first_reducible]
        exact firstReducibleOk_mono hs.frok fun cr hcr => by rwa [hmono],
     by rw [hfr'.dense_mode]; exact hs.dense, hgu23'.trans hs.gu23,
     by rw [← ArrSetAuto.arrSet_merge_ofFn hcfg (by decide) (by decide) (by decide)]; framecalc⟩
    huns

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
  have _ := hs.lens; have _ := hs.mem
  refine wp_call_of_spec _ _ (hFl (hp, has_heap, ()) m _ _ ?_)
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ bveFlushArrs)) vs ⋆ R,
    hs.bounds, hs.cap.elim.scratch_cap_lt, by arr_lens_sub,
    hs.wit, hs.nodup, hs.frame.cur_level_zero, hs.dense, hhi, by framecalc,
    fun ok h' vs' m' hfr' hb' hl' hw' hnd' hrefs' hft' _ hhi_post huns hm' => ?_⟩
  let vsU := ArrVals.ofFn fun a => if a ∈ bveFlushArrs then vs' a else vs a
  have hcfg := hfr'.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hcap' : ElimVarsCapBounds h' :=
    ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
      by rw [hec]; exact hs.cap.elim.extend_cap_lt,
      by rw [hfr'.extend_len, hec]; exact hs.cap.elim.extend_len_le,
      by rw [hfr'.tmp_len, hmv]; exact hs.cap.elim.tmp_len_le⟩,
     by rw [hrc]; exact hs.cap.red_cap_lt⟩
  exact hK ok h' vsU m'
    ⟨⟨hs.frame.cfg.trans hcfg, hfr'.cur_vars.trans hs.frame.cur_vars,
      hfr'.min_clr_len.trans hs.frame.min_clr_len,
      hfr'.delayed_len.trans hs.frame.delayed_len,
      hfr'.d_cur.trans hs.frame.d_cur, hfr'.d_val.trans hs.frame.d_val,
      hcap'.elim.extend_len_le, hcap'.elim.tmp_len_le,
      by rw [hfr'.fuel]; exact hs.frame.fuel_le,
      hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level_zero⟩,
     hb', hcap', arrLensOk_ofFn_merge hcfg hs.lens hl',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl hft'.symm rfl rfl rfl,
     by change LitMarksClear _ vs.lit_mark; rw [hmv]; exact hs.lm,
     by change TmkZeroArr vs.tarjan_mark _; rw [hfr'.cur_vars]; exact hs.tmk, hnd',
     lastLearnedWf_mono hs.ll
       (fun cr hcr => by change cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat; rwa [hrefs']),
     by change FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
        rw [hfr'.first_reducible]
        exact firstReducibleOk_mono hs.frok fun cr hcr => by rwa [hrefs'],
     by rw [hfr'.dense_mode]; exact hs.dense, hs.gu23,
     by rw [← ArrSetAuto.arrSet_merge_ofFn hcfg (by decide) (by decide) (by decide)]; framecalc⟩
    (fun hht h2048 => (hhi_post hht (by rw [← hsc]; exact h2048)).2) huns hfr'.fuel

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
  have _ := hs.mem
  refine wp_call_of_spec _ _ (hPush (hp, hlen, v, ()) m _ _ ?_)
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hmw := hs.wit.watches; unfold ModeWatchesInv at hmw
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hmw; exact hmw.1
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.q_stamp, vs.work_stk1, vs.score, vs.sim_sig,
    some vs.work_stk2,
    ArrSet h (elimVarsArrs.filter (· ∉
      ([.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig] :
        List ArrayFieldTag))) vs ⋆ F hp h ⋆ R,
    ⟨⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
      hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide),
      hs.lens .q_stamp (by decide), hs.lens .score (by decide)⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.cur_vars_le,
      hs.lens .work_stk1 (by decide), hs.lens .sim_sig (by decide)⟩⟩,
    hs.lens .work_stk2 (by decide), hlay, by dsimp only [bveOccFrame]; framecalc,
    fun hlen' ws1' ss' m' hws1 hss hle hm' => ?_⟩
  let vs' := (vs.set .work_stk1 ws1').set .sim_sig ss'
  exact hK hlen' vs' m' (hle hhlen)
    ⟨hs.frame, hs.bounds, hs.cap,
     arrLensOk_set (arrLensOk_set hs.lens .work_stk1 ws1' hws1) .sim_sig ss' hss,
     coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
     by dsimp only [bveOccFrame] at hm'
        fcarve [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig]
        simp only [vs', arrset_simp, ArrSet.cons, ArrSet.nil]; framecalc⟩ rfl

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
  have _ := hs.mem
  refine wp_call_of_spec _ _ (hPop (hp, hlen, ()) m _ _ ?_)
  refine ⟨h, vs.work_stk1, vs.sim_sig,
    ArrSet h (elimVarsArrs.filter (· ∉ ([.work_stk1, .sim_sig] : List ArrayFieldTag))) vs ⋆
      F hp h ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.cur_vars_le,
     hs.lens .work_stk1 (by decide), hs.lens .sim_sig (by decide)⟩,
    by framecalc, fun v ws1' m' hws1 hm' => ?_⟩
  exact hK v (vs.set .work_stk1 ws1') m'
    ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .work_stk1 ws1' hws1,
     coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hs.lm, hs.tmk, hs.nodup, hs.ll, hs.frok, hs.dense, hs.gu23,
     by fcarve [.work_stk1, .sim_sig]
        simp only [arrset_simp, ArrSet.cons, ArrSet.nil]; framecalc⟩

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
  have _ := hs.lens; have _ := hs.mem
  refine wp_call_of_spec _ _ (hVar (hp, v, ()) m _ _ ?_)
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarsArrs.filter (· ∉ elimVarArrs)) vs ⋆ R,
    hs.bounds, hs.cap.elim, by arr_lens_sub, hs.wit, hs.lm, hs.tmk,
    hs.nodup, hs.frame.cur_level_zero, hs.dense, hv, hval0, hhi, by framecalc,
    fun st h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hhi' hmono _ huns hgu23' hm' => ?_⟩
  let vsU := ArrVals.ofFn fun a => if a ∈ elimVarArrs then vs' a else vs a
  have hcfg := hfr'.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  exact hK st h' vsU m'
    ⟨hs.frame.trans hfr'.toVarsFrame, hb',
     ⟨⟨by rw [hsc]; exact hs.cap.elim.scratch_cap_lt,
       by rw [hec]; exact hs.cap.elim.extend_cap_lt,
       hfr'.extend_len_le, hfr'.tmp_len_le⟩,
      by rw [hrc]; exact hs.cap.red_cap_lt⟩,
     arrLensOk_ofFn_merge hcfg hs.lens hl',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hlm', htmk', hnd', lastLearnedWf_mono hs.ll hmono,
     by change FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
        rw [hfr'.first_reducible]; exact firstReducibleOk_mono hs.frok hmono,
     by rw [hfr'.dense_mode]; exact hs.dense, hgu23'.trans hs.gu23,
     by rw [← ArrSetAuto.arrSet_merge_ofFn hcfg (by decide) (by decide) (by decide)]; framecalc⟩
    hhi' huns hfr'.fuel_le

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
  have _ := hs.lens; have _ := hs.mem
  refine wp_call_of_spec _ _ (hFlL (hp, ()) m _ _ ?_)
  refine ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    ArrSet h (elimVarsArrs.filter (· ∉ watchPushArrs)) vs ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le⟩,
    by arr_lens_sub, hs.wit.watches, by framecalc,
    fun wvec1 wstk1 wsort1 wlen1 wu1 m1 hwb1 hl1 hbw1 hm1 => ?_⟩
  let h1 := (h.set_wlen wlen1).set_wusable wu1
  let vs1 : ArrVals := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
  have hcfg1 : h.CfgEq h1 := rfl
  have hl1_all : ArrLensOk h1 elimVarsArrs vs1 :=
    arrLensOk_subset_congr_hdr hcfg1 (fun _ x => x)
      (arrLensOk_set (arrLensOk_set
        (arrLensOk_set hs.lens .watch_vec wvec1 (hl1 .watch_vec (by decide)))
        .watch_stk wstk1 (hl1 .watch_stk (by decide)))
        .wsort wsort1 (hl1 .wsort (by decide)))
  have hrem1 : ArrSet h1 (elimVarsArrs.filter (· ∉ watchPushArrs)) vs1 =
      ArrSet h (elimVarsArrs.filter (· ∉ watchPushArrs)) vs :=
    arrSet_congr_hdr_vals hcfg1 (by arr_congr)
  have hsub1 : ArrSet h1 watchPushArrs vs1 = ArrSet h1 watchPushArrs
      (((vs.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1) := rfl
  have hmem1 : (Eq (h1.At hp) ⋆ ArrSet h1 elimVarsArrs vs1 ⋆ F hp h1 ⋆ R) m1 := by
    rw [ArrSet.carve watchPushArrs (by decide) (by decide) (by decide), hrem1, hsub1]; framecalc
  refine wp_call_of_spec _ _ (hCol (hp, ()) m1 _ _ ?_)
  refine ⟨h1, F_cur, vs1, ArrSet h1 (elimVarsArrs.filter (· ∉ collectDenseArrs)) vs1 ⋆ R,
    hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.cur_vars_le, hs.bounds.arena_len_le,
    arrLensOk_subset collectDenseArrs_subset_elimVarsArrs hl1_all,
    hs.wit.arena, hs.nodup, by framecalc,
    fun alen2 fred2 ni2 nr2 ar2 ll2 m2 hal2 hl2 ha2 hnd2 hll2 hfrok2 hsrch2 _ hm2 => ?_⟩
  let h2 := ((((h1.set_arena_len alen2).set_arena_garbage 0#64).set_first_reducible
    fred2).set_num_irred ni2).set_num_redundant nr2
  let vs2 : ArrVals :=
    { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1,
              arena := ar2, last_learned := ll2 }
  have hcfg2 : h1.CfgEq h2 := rfl
  have hl2_all : ArrLensOk h2 elimVarsArrs vs2 :=
    arrLensOk_subset_congr_hdr hcfg2 (fun _ x => x)
      (arrLensOk_set (arrLensOk_set hl1_all .arena ar2 (hl2 .arena (by decide)))
        .last_learned ll2 (hl2 .last_learned (by decide)))
  have hrem2 : ArrSet h2 (elimVarsArrs.filter (· ∉ collectDenseArrs)) vs2 =
      ArrSet h1 (elimVarsArrs.filter (· ∉ collectDenseArrs)) vs1 :=
    arrSet_congr_hdr_vals hcfg2 (by arr_congr)
  have hsub2 : ArrSet h2 collectDenseArrs vs2 =
      ArrSet h2 collectDenseArrs ((vs1.set .arena ar2).set .last_learned ll2) := rfl
  have hwat2 : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      h2.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk := by
    simp only [ModeWatchesInv, show h2.dense_mode ≠ 0#64 from hs.dense, ↓reduceIte]
    exact ⟨hbw1.layout, fun l hl => denseWatchSliceOk_of_binOnly (hbw1.slices l hl)⟩
  exact hK h2 vs2 m2
    ⟨⟨hs.frame.cfg.trans (hcfg1.trans hcfg2), hs.frame.cur_vars, hs.frame.min_clr_len,
      hs.frame.delayed_len, hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le,
      hs.frame.tmp_len_le, hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
      hal2, hwb1.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩,
     ⟨⟨hs.cap.elim.scratch_cap_lt, hs.cap.elim.extend_cap_lt,
       hs.cap.elim.extend_len_le, hs.cap.elim.tmp_len_le⟩, hs.cap.red_cap_lt⟩,
     hl2_all,
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl
       ha2 hwat2 (hsrch2 hs.wit.srch_ok),
     hs.lm, hs.tmk, hnd2, hll2, hfrok2, hs.dense, hs.gu23,
     by rw [ArrSet.carve collectDenseArrs (by decide) (by decide) (by decide), hrem2, hsub2]
        framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
