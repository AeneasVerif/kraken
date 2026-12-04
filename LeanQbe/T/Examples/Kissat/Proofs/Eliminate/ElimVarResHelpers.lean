/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Second-Half Callee Bridges & Resolvent Helpers for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarResHelpers`)

Zero `public section`, zero `Src.*` imports, zero `Proof.*` imports.
Provides `ElimVarInv` bridges for `find_gates`, `find_gates_fallback`,
`generate_resolvent_pair`, `assign_at_level`, `defrag_vectors`, `bve_commit_resolvents`,
`dense_flush_units`, plus `ResBufOk` write / unit-unsat helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Additional Carve Tags & Separation-Logic Reassociation Helpers -/

@[expose] public def evScrArrs : List ArrayFieldTag := [.scratch_buf]
@[expose] public def evValArrs : List ArrayFieldTag := [.values]
@[expose] public def evTmpValArrs : List ArrayFieldTag := [.tmp_lits, .values]
@[expose] public def evResWrArrs : List ArrayFieldTag := [.scratch_buf, .tmp_lits, .watch_vec]
@[expose] public def evPairArrs : List ArrayFieldTag := [.values, .lit_mark, .tmp_lits, .arena]
@[expose] public def evAssignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]
@[expose] public def evDefragArrs : List ArrayFieldTag := [.watch_vec, .watch_stk, .wsort]

public theorem evScrArrs_sub : evScrArrs ⊆ elimVarArrs := by decide
public theorem evScrArrs_nodup : evScrArrs.Nodup := by decide
public theorem evValArrs_sub : evValArrs ⊆ elimVarArrs := by decide
public theorem evValArrs_nodup : evValArrs.Nodup := by decide
public theorem evTmpValArrs_sub : evTmpValArrs ⊆ elimVarArrs := by decide
public theorem evTmpValArrs_nodup : evTmpValArrs.Nodup := by decide
public theorem evResWrArrs_sub : evResWrArrs ⊆ elimVarArrs := by decide
public theorem evResWrArrs_nodup : evResWrArrs.Nodup := by decide
public theorem evPairArrs_sub : evPairArrs ⊆ elimVarArrs := by decide
public theorem evPairArrs_nodup : evPairArrs.Nodup := by decide
public theorem evAssignArrs_sub : evAssignArrs ⊆ elimVarArrs := by decide
public theorem evAssignArrs_nodup : evAssignArrs.Nodup := by decide
public theorem evDefragArrs_sub : evDefragArrs ⊆ elimVarArrs := by decide
public theorem evDefragArrs_nodup : evDefragArrs.Nodup := by decide

private theorem ev_sep_carve2_r {H A1 A2 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ emp)) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ (A1 ⋆ (A2 ⋆ (Rest ⋆ (F ⋆ R))))) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ A2) ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ (A1 ⋆ (A2 ⋆ (Rest ⋆ (F ⋆ R))))) := by ac_rfl
  rw [h]

private theorem ev_sep_carve3_f {H A1 A2 A3 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ emp))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  rw [h]

private theorem ev_sep_carve4_spec {H A1 A2 A3 A4 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ emp)))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ (Rest ⋆ F ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ A4))) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ (Rest ⋆ F ⋆ R)) := by ac_rfl
  rw [h]

private theorem ev_sep_carve7_assign {H A1 A2 A3 A4 A5 A6 A7 Rest F R : Mem 64 → Prop}
    {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ emp))))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ A7)))))) ⋆ Rest) ⋆ F ⋆ R) =
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  rw [h]

/-! ## 2. Scratch / Value Carving & Unsat Helpers -/

public theorem elimVar_carve_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evScrArrs evScrArrs_sub
    elimVarArrs_nodup evScrArrs_nodup] at hm
  exact ev_sep_carve1.mp hm

public theorem elimVar_carve_val {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evValArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evValArrs evValArrs_sub
    elimVarArrs_nodup evValArrs_nodup] at hm
  exact ev_sep_carve1.mp hm

public theorem elimVar_carve_tmp_val {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evTmpValArrs)) vs ⋆ (F hp h ⋆ R))))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evTmpValArrs evTmpValArrs_sub
    elimVarArrs_nodup evTmpValArrs_nodup] at hm
  exact ev_sep_carve2_r.mp hm

public theorem elimVar_carve_res_wr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evResWrArrs)) vs ⋆ (F hp h ⋆ R)))))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evResWrArrs evResWrArrs_sub
    elimVarArrs_nodup evResWrArrs_nodup] at hm
  exact ev_sep_carve3.mp hm

public theorem elimVar_update_scr_res {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hlen : scr'.length = h.scratch_cap.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evResWrArrs)) vs ⋆ (F hp h ⋆ R)))))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' := by
  let vs' : ArrVals := { vs with scratch_buf := scr' }
  have hl' : ArrLensOk h elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') evResWrArrs evResWrArrs_sub
      elimVarArrs_nodup evResWrArrs_nodup,
      ev_rest_congr (sub := evResWrArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve3.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hmem'⟩

public theorem elimVar_unsat_of_empty_clause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [])) :
    (cnfOfClauses F_cur).Unsat ∧ F0.Unsat := by
  have hu : (cnfOfClauses F_cur).Unsat := unsat_of_entails_nil hent
  exact ⟨hu, hw.ext_sound.2 hu⟩

public theorem elimVar_unsat_of_false_unit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) {ul : Nat} (hul : ul < 2 * h.cur_vars.toNat)
    (hfalse : vs.values[ul]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ul])) :
    (cnfOfClauses F_cur).Unsat ∧ F0.Unsat := by
  have hu : (cnfOfClauses F_cur).Unsat :=
    dense_unsat_of_lit_neg hent (dense_vals_false_entails (hw.toLevel0 hl0) hul hfalse)
  exact ⟨hu, hw.ext_sound.2 hu⟩

/-! ## 3. Gate-Finding Callee Bridges (`find_gates`, `find_gates_fallback`) -/

private theorem defUnitExt_ft_wlen {F_cur : List (List Nat)} {h h' : FullHdr} {vs vs' : ArrVals}
    (hext : DefUnitExt F_cur true (h, vs) (h', vs')) :
    vs'.frame_trail = vs.frame_trail ∧ h'.wlen = h.wlen := by
  generalize hp1 : (h, vs) = s1 at hext
  generalize hp2 : (h', vs') = s2 at hext
  induction hext generalizing h' vs' with
  | refl => rw [← hp1] at hp2; cases hp2; exact ⟨rfl, rfl⟩
  | tail _ hstep ih =>
    cases hp2
    rename_i sm _
    rcases sm with ⟨hm, vsm⟩
    obtain ⟨hft, hwl⟩ := ih rfl
    cases hstep <;> exact ⟨hft, hwl⟩

private theorem elimVar_def_post_inv {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hext : DefUnitExt F_cur true (h, vs) (h', vs'))
    (htmk' : TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' defGatesArrs vs' ⋆ F hp h' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ defGatesArrs)) vs ⋆ R)) m') :
    let vsU := evMergeArrVals defGatesArrs vs' vs
    ElimVarInv F F0 F_cur hp h0 vs0 R h' vsU m' ∧
      vsU.arena = vs.arena ∧ h'.arena_len = h.arena_len ∧
      h'.cur_vars = h.cur_vars ∧ h'.scratch_cap = h.scratch_cap ∧
      vsU.scratch_buf = vs'.scratch_buf := by
  dsimp only
  obtain ⟨hfr', hb', hl', hw', hlm', hnd', har', hal'⟩ :=
    defUnitExt_preserves_elimVar hs.bounds hs.cap hs.lens hs.wit hs.lm hs.nodup
      hs.frame.cur_level_zero hext
  let vsU := evMergeArrVals defGatesArrs vs' vs
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ defGatesArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a ha
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) defGatesArrs ev_def_sub
      elimVarArrs_nodup (by decide)]
    have h1 : ArrSet h' defGatesArrs vsU = ArrSet h' defGatesArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ defGatesArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ defGatesArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]; exact ev_sep_carve_sub.mpr hm'
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have hcap' : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     hfr'.extend_len_le, hfr'.tmp_len_le⟩
  have harU : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs'.lit_mark := evMergeArrVals_mem (a := .lit_mark) (by decide)
    rw [this]; exact hlm'
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs'.tarjan_mark := evMergeArrVals_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.cur_vars]; exact htmk'
  obtain ⟨hft_eq, hwl_eq⟩ := defUnitExt_ft_wlen hext
  have hftU : vsU.frame_trail = vs'.frame_trail := by
    have : vsU.frame_trail = vs.frame_trail :=
      evMergeArrVals_not_mem (sub := defGatesArrs) (a := .frame_trail) (by decide)
    rw [this, hft_eq]
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_update_arena_watches_lvl0 hw' hfr'.cur_level_zero rfl hfr'.cur_level_zero rfl
      hw'.inconsistent_sound
      (evMergeArrVals_mem (a := .values) (by decide))
      (evMergeArrVals_mem (a := .level) (by decide))
      (evMergeArrVals_mem (a := .reason) (by decide))
      (evMergeArrVals_mem (a := .trail) (by decide))
      (evMergeArrVals_mem (a := .trail_pos) (by decide))
      hftU
      (harU ▸ hw'.arena)
      (by
        have hwvU : vsU.watch_vec = vs.watch_vec :=
          evMergeArrVals_not_mem (sub := defGatesArrs) (a := .watch_vec) (by decide)
        have hwsU : vsU.watch_stk = vs.watch_stk :=
          evMergeArrVals_not_mem (sub := defGatesArrs) (a := .watch_stk) (by decide)
        rw [harU, har', hal', hwvU, hwsU, hfr'.cur_vars, hfr'.dense_mode, hwl_eq]
        exact hs.wit.watches)
      (by rw [harU]; exact hw'.srch_ok)
  refine ⟨⟨hs.frame.trans hfr', hb', hcap', hlU, hwU, hlmU, htmkU, harU ▸ hnd',
    by rw [harU, har', hal']; exact hs.refs_mono,
    by rw [hfr'.dense_mode]; exact hs.dense, hmemU⟩,
    harU.trans har', hal', hfr'.cur_vars, hsc, hscrU⟩

public theorem elimVar_call_find_gates {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hFG : Γ.Has "kissat_find_gates" (findGatesSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcap : m8MinCap ≤ h.scratch_cap.toNat)
    (hv : v.toNat < h.cur_vars.toNat) (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hpos : ∀ i < np.toNat,
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat)
        (vs.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat + 1)
        (vs.scratch_buf[m8NegOff + j]?.getD 0#32))
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.arena = vs.arena → h'.arena_len = h.arena_len →
      h'.cur_vars = h.cur_vars → h'.scratch_cap = h.scratch_cap →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_find_gates"
      (Arg.var hp, Arg.var v, Arg.var np, Arg.var nn, ()) k) m := by
  refine wp_call_of_spec _ _ (hFG (hp, v, np, nn, ()) m _ _ ?_)
  dsimp only [findGatesSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) defGatesArrs ev_def_sub elimVarArrs_nodup (by decide)]
    at hm_c
  have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
    have : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
    rw [this]; exact hs.bounds.arena_len_le
  have hlm_clr : LitMarkClear vs.lit_mark := fun l hl => by
    have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hs.lens .lit_mark (by decide)
    exact hs.lm l (by omega)
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ defGatesArrs)) vs ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.cap.scratch_cap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.trail_end_le, hs.frame.cur_level_zero, hs.dense⟩,
    defArrLensOk_of_arrLensOk (fun _ ha => ha) (fun a ha => hs.lens a (ev_def_sub ha)),
    defValsOk_of_coreWitness hs.wit hs.frame.cur_level_zero, hlm_clr, hs.tmk, hcap, hv, hnp, hnn,
    fun i hi => defEntryOk_of_bveEntryOk hal_le hs.wit.arena (hpos i hi),
    fun j hj => defEntryOk_of_bveEntryOk hal_le hs.wit.arena (hneg j hj),
    ev_sep_carve_sub.mp hm_c, fun h' vs' m' hext htmk' hp' hn' hm' => ?_⟩
  obtain ⟨hsU, harU, halU, hcvU, hscU, hscrU⟩ := elimVar_def_post_inv hs hext htmk' hm'
  exact hK h' _ m' hsU harU halU hcvU hscU
    (fun i hi => by rw [hscrU]; exact hp' i hi)
    (fun j hj => by rw [hscrU]; exact hn' j hj)

public theorem elimVar_call_find_gates_fallback {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hFGF : Γ.Has "kissat_find_gates_fallback" (findGatesFallbackSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcap : m7MinCap ≤ h.scratch_cap.toNat)
    (hv : v.toNat < h.cur_vars.toNat) (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hpos : ∀ i < np.toNat,
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat)
        (vs.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat + 1)
        (vs.scratch_buf[m7NegOff + j]?.getD 0#32))
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.arena = vs.arena → h'.arena_len = h.arena_len →
      h'.cur_vars = h.cur_vars → h'.scratch_cap = h.scratch_cap →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs.scratch_buf[m7NegOff + j]?) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_find_gates_fallback"
      (Arg.var hp, Arg.var v, Arg.var np, Arg.var nn, ()) k) m := by
  refine wp_call_of_spec _ _ (hFGF (hp, v, np, nn, ()) m _ _ ?_)
  dsimp only [findGatesFallbackSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) defGatesArrs ev_def_sub elimVarArrs_nodup (by decide)]
    at hm_c
  have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
    have : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
    rw [this]; exact hs.bounds.arena_len_le
  have hlm_clr : LitMarkClear vs.lit_mark := fun l hl => by
    have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hs.lens .lit_mark (by decide)
    exact hs.lm l (by omega)
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ defGatesArrs)) vs ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.cap.scratch_cap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.trail_end_le, hs.frame.cur_level_zero, hs.dense⟩,
    defArrLensOk_of_arrLensOk (fun _ ha => ha) (fun a ha => hs.lens a (ev_def_sub ha)),
    defValsOk_of_coreWitness hs.wit hs.frame.cur_level_zero, hlm_clr, hs.tmk, hcap, hv, hnp, hnn,
    fun i hi => defEntryOk_of_bveEntryOk hal_le hs.wit.arena (hpos i hi),
    fun j hj => defEntryOk_of_bveEntryOk hal_le hs.wit.arena (hneg j hj),
    ev_sep_carve_sub.mp hm_c, fun h' vs' m' hext htmk' hp' hn' hm' => ?_⟩
  obtain ⟨hsU, harU, halU, hcvU, hscU, hscrU⟩ := elimVar_def_post_inv hs hext htmk' hm'
  exact hK h' _ m' hsU harU halU hcvU hscU
    (fun i hi => by rw [hscrU]; exact hp' i hi)
    (fun j hj => by rw [hscrU]; exact hn' j hj)

/-! ## 4. Resolution, Unit Assignment, Defrag, Commit & Flush Bridges -/

public theorem elimVar_call_gen_pair {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pc nc : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair" generateResolventPairSpec)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hv : v.toNat < h.cur_vars.toNat)
    (hpc : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat) pc)
    (hnc : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat + 1) nc)
    (hK : ∀ (ok : Bool) (tl' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      tl'.toNat ≤ h.cur_vars.toNat →
      ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_tmp_len tl') vs' m' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      (ok = true →
        (∀ k < tl'.toNat, (vs'.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        ((vs'.tmp_lits.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs'.tmp_lits.take tl'.toNat).map BitVec.toNat))) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_generate_resolvent_pair"
      (Arg.var hp, Arg.var v, Arg.var pc, Arg.var nc, ()) k) m := by
  refine wp_call_of_spec _ _ (hGP (hp, v, pc, nc, ()) m _ _ ?_)
  dsimp only [generateResolventPairSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evPairArrs evPairArrs_sub
    elimVarArrs_nodup evPairArrs_nodup] at hm_c
  have hl0w := hs.wit.toLevel0 hs.frame.cur_level_zero
  have hvs : Level0ValsSound F_cur h.cur_vars.toNat vs.values :=
    level0ValsSound_of_level0 hl0w
  have hok : BveResolvePairOk h vs.values vs.lit_mark vs.tmp_lits vs.arena :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.cur_vars_le, hs.bounds.arena_len_le,
     hs.lens .values (by decide), hs.lens .lit_mark (by decide),
     hs.lens .tmp_lits (by decide), hs.lens .arena (by decide)⟩
  refine ⟨h, F_cur, vs.values, vs.lit_mark, vs.tmp_lits, vs.arena,
    ArrSet h (elimVarArrs.filter (· ∉ evPairArrs)) vs ⋆ F hp h ⋆ R,
    hok, hs.wit.arena, hvs, hs.lm, hv, hpc, hnc, ev_sep_carve4_spec.mp hm_c,
    fun ok tl' lm' tmp' m' htl_le hlml hlm_clr htmpl hok_post hm' => ?_⟩
  let h' := h.set_tmp_len tl'
  let vs' : ArrVals := { vs with lit_mark := lm', tmp_lits := tmp' }
  have hcfg : h.CfgEq h' := rfl
  have hcv := hs.bounds.cur_vars_le
  have htl_mv : tl'.toNat ≤ h'.max_vars.toNat := by
    change tl'.toNat ≤ h.max_vars.toNat; omega
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlml | exact htmpl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, htl_mv, hs.frame.fuel_le,
     hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, htl_mv⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg,
      ArrSet.carve (h := h) (vs := vs') evPairArrs evPairArrs_sub
        elimVarArrs_nodup evPairArrs_nodup,
      ev_rest_congr (sub := evPairArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve4_spec.mpr hm'
  exact hK ok tl' vs' m' htl_le
    ⟨hfr', hb', hcap', hl', hw', hlm_clr, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hmem'⟩
    rfl rfl hok_post

public theorem elimVar_call_assign_l0 {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {ul : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hul : ul.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[ul.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ul.toNat]))
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_assign_at_level"
      (Arg.var hp, Arg.var ul, Arg.imm 0xFFFFFFFF#32, Arg.imm 0#32, ()) k) m := by
  refine wp_call_of_spec _ _ (hAsn (hp, ul, 0xFFFFFFFF#32, 0#32, ()) m _ _ ?_)
  dsimp only [assignAtLevelSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evAssignArrs evAssignArrs_sub
    elimVarArrs_nodup evAssignArrs_nodup] at hm_c
  have hmv := hs.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hs.bounds.cur_vars_le
  have hl_val : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
  have hl_ph : vs.phases.length = h.max_vars.toNat := hs.lens .phases (by decide)
  have hl_fl : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hl_lvl : vs.level.length = h.max_vars.toNat := hs.lens .level (by decide)
  have hl_rsn : vs.reason.length = h.max_vars.toNat := hs.lens .reason (by decide)
  have hl_trl : vs.trail.length = h.max_vars.toNat := hs.lens .trail (by decide)
  have hl_tpos : vs.trail_pos.length = h.max_vars.toNat := hs.lens .trail_pos (by decide)
  have hok : AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos :=
    ⟨hcv, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
    ArrSet h (elimVarArrs.filter (· ∉ evAssignArrs)) vs ⋆ R, hok,
    ev_sep_carve7_assign.mp hm_c, ?_⟩
  have hl0w := hs.wit.toLevel0 hs.frame.cur_level_zero
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned hl0w hul hun
  have hcond : ¬ (h.cur_vars.toNat ≤ ul.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[ul.toNat]?.getD 0#8 ≠ 0#8) := by
    rintro (h1 | h2 | h3)
    · omega
    · omega
    · exact h3 hun
  split
  · exact absurd ‹_› hcond
  intro m' hm'
  unfold assignPostMem assignHdrSet at hm'
  simp only [↓reduceIte] at hm'
  let unass' :=
    if (vs.flags[ul.toNat / 2]?.getD 0#32 &&& 1#32) ≠ 0#32 ∧ 0 < h.unassigned.toNat then
      h.unassigned - 1#64
    else h.unassigned
  let h' := ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
    (h.unflushed + 1#64)
  let vals' := (vs.values.set ul.toNat 1#8).set (ul.toNat ^^^ 1) 0xFF#8
  let ph' :=
    if h.probing = 0#64 then
      vs.phases.set (ul.toNat / 2) (if (ul &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
    else vs.phases
  let fl' := vs.flags.set (ul.toNat / 2) (vs.flags[ul.toNat / 2]?.getD 0#32 &&& ~~~1#32)
  let lvl' := vs.level.set (ul.toNat / 2) 0#32
  let rsns' := vs.reason.set (ul.toNat / 2) 0xFFFFFFFF#32
  let tpos' := vs.trail_pos.set (ul.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
  let trl' := vs.trail.set h.trail_end.toNat ul
  let vs' : ArrVals :=
    { vs with values := vals', phases := ph', flags := fl', level := lvl',
              reason := rsns', trail := trl', trail_pos := tpos' }
  have hdp : ArrLensOk h densePropArrs vs := fun a ha => hs.lens a (by
    have : densePropArrs ⊆ elimVarArrs := by decide
    exact this ha)
  have hph_len : ph'.length = h.max_vars.toNat := by
    dsimp only [ph']; split <;> first | (rw [List.length_set]; exact hl_ph) | exact hl_ph
  have hfl_len : fl'.length = h.max_vars.toNat := by rw [List.length_set]; exact hl_fl
  have hl0' := level0WitnessInv_assignLvl0 hs.bounds hdp hl0w hul hun hent hfl_len hph_len
    unass' (h.unflushed + 1#64)
  have hte_inc : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hft0 : (vs.frame_trail[0]?.getD 0#32).toNat ≤ (h.trail_end + 1#64).toNat := by
    have h0 := hs.wit.frame_trail_lt 0 (Nat.zero_le _); omega
  have hw' : CoreWitnessInv F0 F_cur h' vs' := hl0'.2.2.toCore hft0
  have hcfg : h.CfgEq h' := rfl
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    by_cases hmem : a ∈ densePropArrs
    · exact hl0'.2.1 a hmem
    · have h0 := hs.lens a ha
      cases a <;> first | exact h0 | exact absurd (by decide) hmem
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg,
      ArrSet.carve (h := h) (vs := vs') evAssignArrs evAssignArrs_sub
        elimVarArrs_nodup evAssignArrs_nodup,
      ev_rest_congr (sub := evAssignArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve7_assign.mpr (by rw [sep_assoc]; exact hm')
  exact hK h' vs' m'
    ⟨hfr', hl0'.1, hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hmem'⟩
    rfl rfl rfl rfl rfl

public theorem elimVar_call_defrag {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_defrag_vectors" (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hDef (hp, ()) m _ _ ?_)
  dsimp only [defragVectorsSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evDefragArrs evDefragArrs_sub
    elimVarArrs_nodup evDefragArrs_nodup] at hm_c
  have hdw := elimVar_dense_watches hs
  have hok : FlushLargeOk h vs.watch_vec vs.watch_stk vs.wsort :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
     hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide), hs.lens .wsort (by decide)⟩
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (elimVarArrs.filter (· ∉ evDefragArrs)) vs ⋆ R,
    hok, hdw.layout, ev_sep_carve3_f.mp hm_c,
    fun wlen' wvec' wstk' wsort' m' hok' hlay' _ hpres hm' => ?_⟩
  let h' := (h.set_wlen wlen').set_wusable 0#64
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : h.CfgEq h' := rfl
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      h.dense_mode vs.arena wvec' wstk' :=
    modeWatchesInv_of_defrag hs.wit.watches hlay' hpres
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first
      | exact hs.lens _ ha
      | exact hok'.wvec_len
      | exact hok'.wstk_len
      | exact hok'.wsort_len
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl
      hs.wit.arena hmw' hs.wit.srch_ok
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hok'.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg,
      ArrSet.carve (h := h) (vs := vs') evDefragArrs evDefragArrs_sub
        elimVarArrs_nodup evDefragArrs_nodup,
      ev_rest_congr (sub := evDefragArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve3_f.mpr hm'
  exact hK h' vs' m'
    ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hmem'⟩
    rfl rfl rfl rfl rfl

public theorem elimVar_call_commit {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp r_off r_end : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hlo : r_off.toNat ≤ r_end.toNat) (hhi : r_end.toNat ≤ h.scratch_cap.toNat)
    (hres : ResBufOk F_cur h.cur_vars.toNat vs.scratch_buf r_end.toNat r_off.toNat)
    (hK : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_bve_commit_resolvents"
      (Arg.var hp, Arg.var r_off, Arg.var r_end, ()) k) m := by
  refine wp_call_of_spec _ _ (hCom (hp, r_off, r_end, ()) m _ _ ?_)
  dsimp only [bveCommitResolventsSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) bveCommitArrs ev_commit_sub
    elimVarArrs_nodup bveCommitArrs_nodup] at hm_c
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ bveCommitArrs)) vs ⋆ R,
    hs.bounds, hs.cap.scratch_cap_lt, fun a ha => hs.lens a (ev_commit_sub ha), hs.wit, hs.nodup,
    hs.frame.cur_level_zero, hs.dense, hlo, hhi, hres, ev_sep_carve_sub.mp hm_c,
    fun r h' vs' m' hfr' hb' hl' hw' hnd' hmono hrdom huns hm' => ?_⟩
  let vsU := evMergeArrVals bveCommitArrs vs' vs
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ bveCommitArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.hdr.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) bveCommitArrs ev_commit_sub
      elimVarArrs_nodup bveCommitArrs_nodup]
    have h1 : ArrSet h' bveCommitArrs vsU = ArrSet h' bveCommitArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ bveCommitArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ bveCommitArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.hdr.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]; exact ev_sep_carve_sub.mpr hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.hdr.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.hdr.cfg
  have harU : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := evMergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this, hmv]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      evMergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.hdr.cur_vars]; exact hs.tmk
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (evMergeArrVals_mem (a := .values) (by decide))
      (evMergeArrVals_mem (a := .level) (by decide))
      (evMergeArrVals_mem (a := .reason) (by decide))
      (evMergeArrVals_mem (a := .trail) (by decide))
      (evMergeArrVals_mem (a := .trail_pos) (by decide))
      (evMergeArrVals_mem (a := .frame_trail) (by decide))
      harU
      (evMergeArrVals_mem (a := .watch_vec) (by decide))
      (evMergeArrVals_mem (a := .watch_stk) (by decide))
  have hcap' : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     by rw [hfr'.hdr.extend_len, hec]; exact hs.cap.extend_len_le,
     by rw [hfr'.hdr.tmp_len, hmv]; exact hs.cap.tmp_len_le⟩
  have hfrU : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hfr'.hdr.cfg, hfr'.hdr.cur_vars.trans hs.frame.cur_vars,
     hfr'.hdr.min_clr_len.trans hs.frame.min_clr_len,
     hfr'.hdr.delayed_len.trans hs.frame.delayed_len,
     hfr'.hdr.d_cur.trans hs.frame.d_cur, hfr'.hdr.d_val.trans hs.frame.d_val,
     hcap'.extend_len_le, hcap'.tmp_len_le, by rw [hfr'.fuel]; exact hs.frame.fuel_le,
     hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level_zero⟩
  exact hK r h' vsU m'
    ⟨hfrU, hb', hcap', hlU, hwU, hlmU, htmkU, harU ▸ hnd',
     fun cr hcr => harU ▸ hmono cr (hs.refs_mono cr hcr),
     by rw [hfr'.dense_mode]; exact hs.dense, hmemU⟩ hrdom huns

public theorem elimVar_call_flush {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hFl : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (ok = false → F0.Unsat) → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_dense_flush_units" (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hFl (hp, ()) m _ _ ?_)
  dsimp only [denseFlushUnitsSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) denseUnitArrs ev_unit_sub
    elimVarArrs_nodup denseUnitArrs_nodup] at hm_c
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ denseUnitArrs)) vs ⋆ R,
    hs.bounds, fun a ha => hs.lens a (ev_unit_sub ha), hs.wit, hs.nodup,
    hs.frame.cur_level_zero, hs.dense, ev_sep_carve_sub.mp hm_c,
    fun ok h' vs' m' hfr' hb' hl' hw' hnd' hl0' huns hm' => ?_⟩
  let vsU := evMergeArrVals denseUnitArrs vs' vs
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ denseUnitArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.hdr.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) denseUnitArrs ev_unit_sub
      elimVarArrs_nodup denseUnitArrs_nodup]
    have h1 : ArrSet h' denseUnitArrs vsU = ArrSet h' denseUnitArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ denseUnitArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ denseUnitArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.hdr.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]; exact ev_sep_carve_sub.mpr hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.hdr.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.hdr.cfg
  have harU : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := evMergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this, hmv]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      evMergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.hdr.cur_vars]; exact hs.tmk
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (evMergeArrVals_mem (a := .values) (by decide))
      (evMergeArrVals_mem (a := .level) (by decide))
      (evMergeArrVals_mem (a := .reason) (by decide))
      (evMergeArrVals_mem (a := .trail) (by decide))
      (evMergeArrVals_mem (a := .trail_pos) (by decide))
      (evMergeArrVals_mem (a := .frame_trail) (by decide))
      harU
      (evMergeArrVals_mem (a := .watch_vec) (by decide))
      (evMergeArrVals_mem (a := .watch_stk) (by decide))
  have hcap' : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     by rw [hfr'.hdr.extend_len, hec]; exact hs.cap.extend_len_le,
     by rw [hfr'.hdr.tmp_len, hmv]; exact hs.cap.tmp_len_le⟩
  have hfrU : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hfr'.hdr.cfg, hfr'.hdr.cur_vars.trans hs.frame.cur_vars,
     hfr'.hdr.min_clr_len.trans hs.frame.min_clr_len,
     hfr'.hdr.delayed_len.trans hs.frame.delayed_len,
     hfr'.hdr.d_cur.trans hs.frame.d_cur, hfr'.hdr.d_val.trans hs.frame.d_val,
     hcap'.extend_len_le, hcap'.tmp_len_le, by rw [hfr'.fuel]; exact hs.frame.fuel_le,
     hfr'.dense_mode.trans hs.frame.dense_mode, hl0'⟩
  exact hK ok h' vsU m'
    ⟨hfrU, hb', hcap', hlU, hwU, hlmU, htmkU, harU ▸ hnd',
     by rw [harU, hfr'.arena_refs]; exact hs.refs_mono,
     by rw [hfr'.dense_mode]; exact hs.dense, hmemU⟩ huns

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
