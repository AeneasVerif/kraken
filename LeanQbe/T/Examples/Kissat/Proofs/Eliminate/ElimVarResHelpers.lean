/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Additional Carve Tags & Separation-Logic Reassociation Helpers -/

@[expose] public def evScrArrs : List ArrayFieldTag := [.scratch_buf]
@[expose] public def evValArrs : List ArrayFieldTag := [.values]
@[expose] public def evTmpValArrs : List ArrayFieldTag := [.tmp_lits, .values]
@[expose] public def evResWrArrs : List ArrayFieldTag := [.scratch_buf, .tmp_lits, .watch_vec]
@[expose] public def evPairArrs : List ArrayFieldTag := [.values, .lit_mark, .tmp_lits, .arena]
@[expose] public def evAssignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]
@[expose] public def evAssignDeactArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]
@[expose] public def evDefragArrs : List ArrayFieldTag := [.watch_vec, .watch_stk, .wsort]
@[expose] public def evPushArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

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
public theorem evAssignDeactArrs_sub : evAssignDeactArrs ⊆ elimVarArrs := by decide
public theorem evAssignDeactArrs_nodup : evAssignDeactArrs.Nodup := by decide
public theorem evDefragArrs_sub : evDefragArrs ⊆ elimVarArrs := by decide
public theorem evDefragArrs_nodup : evDefragArrs.Nodup := by decide
public theorem evDefM8Arrs_sub : defGatesM8Arrs ⊆ elimVarArrs := by decide
public theorem evDefM8Arrs_nodup : defGatesM8Arrs.Nodup := by decide
public theorem evResolvePairArrs_sub : bveResolvePairArrs ⊆ elimVarArrs := by decide
public theorem evResolvePairArrs_nodup : bveResolvePairArrs.Nodup := by decide
public theorem evPushArrs_sub : evPushArrs ⊆ elimVarArrs := by decide
public theorem evPushArrs_nodup : evPushArrs.Nodup := by decide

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

private theorem ev_sep_carve6_f {H A1 A2 A3 A4 A5 A6 Rest F R : Mem 64 → Prop}
    {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ emp)))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ A6))))) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  rw [h]

private theorem ev_sep_carve7_assign {H A1 A2 A3 A4 A5 A6 A7 Rest F R : Mem 64 → Prop}
    {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ emp))))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ A7)))))) ⋆ Rest) ⋆ F ⋆ R) =
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  rw [h]

private theorem ev_sep_carve13_assign_in
    {H A1 A2 A3 A4 A5 A6 A7 B1 B2 B3 B4 B5 B6 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (B1 ⋆ (B2 ⋆ (B3 ⋆
      (B4 ⋆ (B5 ⋆ (B6 ⋆ emp))))))))))))) ⋆ Rest) ⋆ F ⋆ R) m →
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆
        (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6) ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (B1 ⋆ (B2 ⋆ (B3 ⋆
      (B4 ⋆ (B5 ⋆ B6)))))))))))) ⋆ Rest) ⋆ F ⋆ R) =
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆
        (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6) ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  intro hm; rwa [← h]

private theorem ev_sep_carve13_assign_out
    {H A1 A2 A3 A4 A5 A6 A7 B1 B2 B3 B4 B5 B6 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆
      (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6) ⋆ F ⋆ (Rest ⋆ R)) m →
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (B1 ⋆ (B2 ⋆ (B3 ⋆
      (B4 ⋆ (B5 ⋆ (B6 ⋆ emp))))))))))))) ⋆ Rest) ⋆ F ⋆ R) m := by
  simp only [sep_emp]
  have h : ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) ⋆
      (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6) ⋆ F ⋆ (Rest ⋆ R)) =
      (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (B1 ⋆ (B2 ⋆ (B3 ⋆
        (B4 ⋆ (B5 ⋆ B6)))))))))))) ⋆ Rest) ⋆ F ⋆ R) := by ac_rfl
  intro hm; rwa [← h]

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
    hs.dense, hs.gu23, hmem'⟩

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
  obtain ⟨hfr', hb', hl', hw', hlm', hnd', har', hal', hgu23'⟩ :=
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
  have hguU23 : vsU.glue_used[23]? = vs0.glue_used[23]? := by
    have h1 : vsU.glue_used = vs'.glue_used := evMergeArrVals_mem (a := .glue_used) (by decide)
    rw [h1, hgu23']; exact hs.gu23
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
    by rw [hfr'.dense_mode]; exact hs.dense, hguU23, hmemU⟩,
    harU.trans har', hal', hfr'.cur_vars, hsc, hscrU⟩

@[expose] public def BveResItemOk (F_cur : List (List Nat)) (cur_vars alen : Nat)
    (ar : List (BitVec 32)) (lit : Nat) (w : BitVec 32) : Prop :=
  if (w &&& 0x80000000#32) ≠ 0#32 then
    (w &&& 0x7FFFFFFF#32).toNat < 2 * cur_vars ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w &&& 0x7FFFFFFF#32).toNat])
  else
    w.toNat ∈ arenaClauseRefs ar alen

public theorem bveResItemOk_of_entry {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveEntryOk F_cur cv al ar lit w) : BveResItemOk F_cur cv al ar lit w := by
  unfold BveEntryOk at h; unfold BveResItemOk
  split at h <;> simp_all

public theorem bveResItemOk_congr_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (hrefs : arenaClauseRefs ar' al' = arenaClauseRefs ar al)
    (h : BveResItemOk F_cur cv al ar lit w) : BveResItemOk F_cur cv al' ar' lit w := by
  unfold BveResItemOk at h ⊢
  split at h <;> simp_all

public theorem bveWeakItemOk_of_resItem {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveResItemOk F_cur cv al ar lit w) : BveWeakItemOk cv al ar w := by
  unfold BveResItemOk at h; unfold BveWeakItemOk
  split at h <;> simp_all

public theorem bveEntryOk_of_resItem_nonGarb {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveResItemOk F_cur cv al ar lit w)
    (hng : (w &&& 0x80000000#32) = 0#32 → arenaClauseGarb ar w.toNat = false) :
    BveEntryOk F_cur cv al ar lit w := by
  unfold BveResItemOk at h; unfold BveEntryOk
  by_cases hb : (w &&& 0x80000000#32) = 0#32
  · simp only [hb, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
    exact ⟨h, hng hb⟩
  · simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢
    exact h

public theorem gateClausesMarkedGarb_preserves_arena {F_cur : List (List Nat)}
    {cv al : Nat} {P : Nat → Prop} {ar ar' : List (BitVec 32)}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hgarb : GateClausesMarkedGarb P ar ar')
    (hP_ref : ∀ i, P i → i ∈ arenaClauseRefs ar al) :
    arenaClauseRefs ar' al = arenaClauseRefs ar al ∧
    ArenaClausesInv F_cur cv al ar' ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧
    (ArenaVarsNodup al ar → ArenaVarsNodup al ar') ∧
    ∀ wvec wstk wlen, DenseWatchesInv F_cur cv al wlen ar wvec wstk →
      DenseWatchesInv F_cur cv al wlen ar' wvec wstk := by
  have har_len : ar'.length = ar.length := hgarb.1
  have hmid : ∀ r ∈ arenaClauseRefs ar al, ∀ j,
      r < j → j < arenaNextOff ar al r → ar'[j]? = ar[j]? := by
    intro r hr j hj1 hj2
    have hnxt_le := (ha.refs_wf r hr).2.2.2.1
    rcases hgarb.2 j (by omega) with heq | ⟨hPj, _⟩
    · exact heq
    · exfalso
      have hjr := hP_ref j hPj
      have hne : j ≠ r := by omega
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · have hle := arenaScanRefs_disjoint hr hjr hgt
        omega
  have hhbits : ∀ r ∈ arenaClauseRefs ar al,
      (ar'[r]?.getD 0#32 &&& 0x00800000#32) = (ar[r]?.getD 0#32 &&& 0x00800000#32) := by
    intro r hr
    have hr_lt : r < ar.length := by have := (ha.refs_wf r hr).1; omega
    rcases hgarb.2 r hr_lt with heq | ⟨_, heq⟩
    · rw [heq]
    · rw [heq, Option.getD_some]; exact (bv32_or_garb_bits (ar[r]?.getD 0#32)).2.2
  have hnxt : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    have h1 : ¬ (r + 3 > al) := by omega
    have h2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > al) := by
      unfold arenaClauseSize at hwf; omega
    have h2eq : ar'[r + 2]? = ar[r + 2]? := hmid r hr (r + 2) (by omega) (by omega)
    unfold arenaNextOff
    simp only [h1, ↓reduceIte, h2eq, h2, hhbits r hr]
    split
    · rename_i hshrk
      refine arenaSkipShrk_congr fun i hi1 hi2 => hmid r hr i (by omega) ?_
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2, hshrk, ne_eq, not_false_eq_true]; exact hi2
    · rfl
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al := arenaClauseRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs ar al, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    unfold arenaClauseSize
    rw [hmid r hr (r + 2) (by omega) (by omega)]
  have hng_inv : ∀ r ∈ arenaClauseRefs ar al, arenaClauseGarb ar' r = false →
      ar'[r]? = ar[r]? ∧ arenaClauseGarb ar r = false ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr hng
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    have hr_lt : r < ar.length := by omega
    have hr_eq : ar'[r]? = ar[r]? := by
      rcases hgarb.2 r hr_lt with heq | ⟨_, heq⟩
      · exact heq
      · exfalso
        have hb1 := (bv32_or_garb_bits (ar[r]?.getD 0#32)).1
        have hne : ((ar[r]?.getD 0#32 ||| 0x00080000#32) &&& 0x00080000#32 != 0#32) = true :=
          bne_iff_ne.mpr hb1
        unfold arenaClauseGarb arenaHdr at hng
        rw [heq, Option.getD_some, hne] at hng; cases hng
    have hng0 : arenaClauseGarb ar r = false := by
      unfold arenaClauseGarb arenaHdr at hng ⊢; rwa [hr_eq] at hng
    have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by
      have := hwf.2.2.1; omega
    have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq r hr, har_len]; exact hbd1
    refine ⟨hr_eq, hng0, arenaClauseLits_eq_of_hold hbd1 hbd2 (hsz_eq r hr) fun j hj => ?_⟩
    exact hmid r hr (r + 3 + j) (by omega) (by have := hwf.2.2.1; omega)
  have ha' : ArenaClausesInv F_cur cv al ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
      rw [hnxt r hr, hsz_eq r hr]; exact hwf
    · intro r hr hsh; rw [hrefs] at hr
      have hwf := ha.refs_wf r hr
      have hnxt_le := hwf.2.2.2.1
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢
        simpa [hhbits r hr] using hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      have hget_r : ar[r]? = some (arenaHdr ar r) := by
        unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      obtain ⟨t0, ht0_lo, ht0_lt, ht0_nxt, ht0_sent⟩ := arenaNextOff_hits_sentinel hwf.1
        (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      refine ⟨t0, by rw [hsz_eq r hr]; exact ht0_lo, by omega, ?_⟩
      rw [hmid r hr t0 (by have := hwf.2.1; omega) (by omega)]; exact ht0_sent
    · intro r hr hng l hl; rw [hrefs] at hr
      obtain ⟨_, hng0, hlits⟩ := hng_inv r hr hng
      rw [hlits] at hl; exact ha.lits_lt r hr hng0 l hl
    · intro r hr hng; rw [hrefs] at hr
      obtain ⟨_, hng0, hlits⟩ := hng_inv r hr hng
      rw [hlits]; exact ha.entails r hr hng0
  have hsrch' : Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' := by
    intro r hr hng
    rw [hrefs] at hr
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    have hr_lt : r < ar.length := by omega
    have hr_eq : ar'[r]? = ar[r]? := by
      rcases hgarb.2 r hr_lt with heq | ⟨_, heq⟩
      · exact heq
      · exfalso
        have hb1 := (bv32_or_garb_bits (ar[r]?.getD 0#32)).1
        have hne : ((ar[r]?.getD 0#32 ||| 0x00080000#32) &&& 0x00080000#32 != 0#32) = true :=
          bne_iff_ne.mpr hb1
        rw [heq, Option.getD_some, hne] at hng; cases hng
    rw [hmid r hr (r + 1) (by omega) (by omega), hmid r hr (r + 2) (by omega) (by omega)]
    exact hsrch r hr (by rwa [hr_eq] at hng)
  refine ⟨hrefs, ha', hsrch', fun hnd r hr hng => ?_, fun wvec wstk wlen hdw => ?_⟩
  · rw [hrefs] at hr
    obtain ⟨_, hng0, hlits⟩ := hng_inv r hr hng
    rw [hlits]; exact hnd r hr hng0
  · refine ⟨hdw.layout, fun l hl => ?_⟩
    have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
      rw [CNF.entails_def]; exact fun _ hc => hc
    exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun r hr => by rw [hrefs]; exact hr)
      (fun _ _ => rfl) (hdw.slices l hl)

private theorem elimVar_def_m8_pure_inv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {np nn : BitVec 32}
    (hb : DenseHdrBounds h) (hcap : ElimCapBounds h)
    (hlens : ArrLensOk h elimVarArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hl0 : h.cur_level = 0#64) (hdm : h.dense_mode ≠ 0#64)
    (hscr0 : ∀ cr, ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat cr →
      cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hext : DefGatesM8Ext F_cur np.toNat nn.toNat vs.scratch_buf (h, vs) (h', vs')) :
    let vsU := evMergeArrVals defGatesM8Arrs vs' vs
    ElimVarFrame h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' elimVarArrs vsU ∧
    CoreWitnessInv F0 F_cur h' vsU ∧ LitMarksClear h'.max_vars.toNat vsU.lit_mark ∧
    ArenaVarsNodup h'.arena_len.toNat vsU.arena ∧
    arenaClauseRefs vsU.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
    h'.arena_len = h.arena_len ∧ h'.cur_vars = h.cur_vars ∧
    h'.scratch_cap = h.scratch_cap ∧ vsU.glue_used[23]? = vs.glue_used[23]? := by
  generalize hp1 : (h, vs) = st1 at hext
  generalize hp2 : (h', vs') = st2 at hext
  induction hext generalizing h' vs' with
  | refl =>
    rw [← hp1] at hp2; cases hp2
    let vsU := evMergeArrVals defGatesM8Arrs vs vs
    have hU : ∀ a, vsU a = vs a := fun a => by
      by_cases hm : a ∈ defGatesM8Arrs
      · exact evMergeArrVals_mem hm
      · exact evMergeArrVals_not_mem hm
    have hwU : CoreWitnessInv F0 F_cur h vsU :=
      coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
        (hU .values) (hU .level) (hU .reason) (hU .trail) (hU .trail_pos)
        (hU .frame_trail) (hU .arena) (hU .watch_vec) (hU .watch_stk)
    have hU_lm : vsU.lit_mark = vs.lit_mark := hU .lit_mark
    have hU_ar : vsU.arena = vs.arena := hU .arena
    have hU_gu : vsU.glue_used = vs.glue_used := hU .glue_used
    exact ⟨ElimVarFrame.refl hcap.extend_len_le hcap.tmp_len_le hl0, hb,
      fun a ha => by rw [hU a]; exact hlens a ha, hwU,
      by rw [hU_lm]; exact hlm, by rw [hU_ar]; exact hnd,
      by rw [hU_ar], rfl, rfl, rfl, congrArg (·[23]?) hU_gu⟩
  | tail _ hstep ih =>
    cases hp2
    rename_i stMid _
    rcases stMid with ⟨hm, vsm⟩
    let vsmU := evMergeArrVals defGatesM8Arrs vsm vs
    obtain ⟨hfr1, hb1, hlens1, hw1, hlm1, hnd1, hrefs1, hal1, hcv1, hsc1, hgu1⟩ := ih rfl
    have hcap1 : ElimCapBounds hm :=
      { scratch_cap_lt := by
          have hsc : hm.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.cfg
          rw [hsc]; exact hcap.scratch_cap_lt
        extend_cap_lt := by
          have hec : hm.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr1.cfg
          rw [hec]; exact hcap.extend_cap_lt
        extend_len_le := hfr1.extend_len_le
        tmp_len_le := hfr1.tmp_len_le }
    cases hstep with
    | unit hustep =>
      cases hustep with
      | @assignL0 _ _ lit fl' qp' qn' qs' hp' ps' sc' ph'
          unass' unfl' qsi' qss' qf' ql' hl' hlit hun hent hfl hqp hqn hqs hhp hps hsc hph =>
        let h2 :=
          (((((((hm.set_trail_end (hm.trail_end + 1#64)).set_unassigned unass').set_unflushed
            unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
            ql').set_heap_len hl'
        let vsU := evMergeArrVals defGatesM8Arrs
          { vsm with
            values := (vsm.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := fl', level := vsm.level.set (lit.toNat / 2) 0#32
            reason := vsm.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
            trail := vsm.trail.set hm.trail_end.toNat lit
            trail_pos := vsm.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 hm.trail_end.toNat)
            phases := ph'
            q_prev := qp', q_next := qn', q_stamp := qs', heap := hp', pos := ps', score := sc' } vs
        have hdp : ArrLensOk hm densePropArrs vsmU := fun a ha => hlens1 a (by
          have : densePropArrs ⊆ elimVarArrs := by decide
          exact this ha)
        have hvU_eq : vsmU.values = vsm.values :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .values) (by decide)
        have hunU : vsmU.values[lit.toNat]?.getD 0#8 = 0#8 := by
          rw [hvU_eq]; exact hun
        have hl0w := hw1.toLevel0 hfr1.cur_level_zero
        have hl0' := level0WitnessInv_assignLvl0 hb1 hdp hl0w hlit hunU hent hfl hph
          unass' unfl'
        have hte_lt : hm.trail_end.toNat < hm.cur_vars.toNat :=
          level0WitnessInv_trail_end_lt_of_unassigned hl0w hlit hunU
        have hmv := hb1.max_vars_lt; unfold dimacsBound at hmv
        have hcv := hb1.cur_vars_le
        have hte_inc : (hm.trail_end + 1#64).toNat = hm.trail_end.toNat + 1 := by
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        have hw_dp := hl0'.2.2.toCore0
        have hvalU : vsU.values = (vsmU.values.set lit.toNat 1#8).set
            (lit.toNat ^^^ 1) 0xFF#8 := by
          have h1 : vsU.values = (vsm.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .values) (by decide)
          rw [h1, hvU_eq]
        have hphU : vsU.phases = ph' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .phases) (by decide)
        have hflU : vsU.flags = fl' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .flags) (by decide)
        have hlvlU : vsU.level = vsmU.level.set (lit.toNat / 2) 0#32 := by
          have h1 : vsU.level = vsm.level.set (lit.toNat / 2) 0#32 :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .level) (by decide)
          have h2eq : vsmU.level = vsm.level :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .level) (by decide)
          rw [h1, h2eq]
        have hrsnU : vsU.reason = vsmU.reason.set (lit.toNat / 2) 0xFFFFFFFF#32 := by
          have h1 : vsU.reason = vsm.reason.set (lit.toNat / 2) 0xFFFFFFFF#32 :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .reason) (by decide)
          have h2eq : vsmU.reason = vsm.reason :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .reason) (by decide)
          rw [h1, h2eq]
        have htrlU : vsU.trail = vsmU.trail.set hm.trail_end.toNat lit := by
          have h1 : vsU.trail = vsm.trail.set hm.trail_end.toNat lit :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail) (by decide)
          have h2eq : vsmU.trail = vsm.trail :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail) (by decide)
          rw [h1, h2eq]
        have htposU : vsU.trail_pos =
            vsmU.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 hm.trail_end.toNat) := by
          have h1 : vsU.trail_pos =
              vsm.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 hm.trail_end.toNat) :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail_pos) (by decide)
          have h2eq : vsmU.trail_pos = vsm.trail_pos :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail_pos) (by decide)
          rw [h1, h2eq]
        have hftrlU : vsU.frame_trail = vsmU.frame_trail := by
          have h1 : vsU.frame_trail = vs.frame_trail :=
            evMergeArrVals_not_mem (sub := defGatesM8Arrs) (a := .frame_trail) (by decide)
          have h2eq : vsmU.frame_trail = vs.frame_trail :=
            evMergeArrVals_not_mem (sub := defGatesM8Arrs) (a := .frame_trail) (by decide)
          rw [h1, h2eq]
        have harU : vsU.arena = vsmU.arena := by
          have h1 : vsU.arena = vsm.arena :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .arena) (by decide)
          have h2eq : vsmU.arena = vsm.arena :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .arena) (by decide)
          rw [h1, h2eq]
        have hwvU : vsU.watch_vec = vsmU.watch_vec := by
          have h1 : vsU.watch_vec = vsm.watch_vec :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_vec) (by decide)
          have h2eq : vsmU.watch_vec = vsm.watch_vec :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_vec) (by decide)
          rw [h1, h2eq]
        have hwsU : vsU.watch_stk = vsmU.watch_stk := by
          have h1 : vsU.watch_stk = vsm.watch_stk :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_stk) (by decide)
          have h2eq : vsmU.watch_stk = vsm.watch_stk :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_stk) (by decide)
          rw [h1, h2eq]
        have hqpU : vsU.q_prev = qp' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .q_prev) (by decide)
        have hqnU : vsU.q_next = qn' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .q_next) (by decide)
        have hqsU : vsU.q_stamp = qs' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .q_stamp) (by decide)
        have hhpU : vsU.heap = hp' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .heap) (by decide)
        have hpsU : vsU.pos = ps' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .pos) (by decide)
        have hscU : vsU.score = sc' :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .score) (by decide)
        have hw2 : CoreWitnessInv F0 F_cur h2 vsU :=
          coreWitnessInv_congr hw_dp rfl rfl rfl rfl rfl rfl hw_dp.inconsistent_sound
            hvalU hlvlU hrsnU htrlU htposU hftrlU harU hwvU hwsU
        have hcfg2 : hm.CfgEq h2 := rfl
        have hb2 : DenseHdrBounds h2 :=
          ⟨hl0'.1.max_vars_lt, hl0'.1.arena_cap_lt, hl0'.1.wcap_lt, hl0'.1.cur_vars_le,
           hl0'.1.arena_len_le, hl0'.1.wlen_le, hl0'.1.trail_end_le, hl0'.1.propagated_le⟩
        have hlens2 : ArrLensOk h2 elimVarArrs vsU := fun a ha => by
          rw [expectedArrLen_congr_hdr (h := hm) (h' := h2) hcfg2]
          by_cases hmem : a ∈ densePropArrs
          · have h0 := hl0'.2.1 a hmem
            cases a <;> simp only [ArrVals.get, expectedArrLen] at h0 ⊢ <;>
              first | exact h0 | exact absurd hmem (by decide) |
                (rw [hvalU]; exact h0) | (rw [hphU]; exact h0) | (rw [hflU]; exact h0) |
                (rw [hlvlU]; exact h0) | (rw [hrsnU]; exact h0) | (rw [htrlU]; exact h0) |
                (rw [htposU]; exact h0) | (rw [harU]; exact h0) | (rw [hwvU]; exact h0) |
                (rw [hwsU]; exact h0) | (rw [hqpU]; exact hqp) | (rw [hqnU]; exact hqn) |
                (rw [hqsU]; exact hqs) | (rw [hhpU]; exact hhp) | (rw [hpsU]; exact hps) |
                (rw [hscU]; exact hsc)
          · have ha0 := hlens1 a ha
            by_cases hgm : a ∈ defGatesM8Arrs
            · rw [evMergeArrVals_mem hgm]; rw [evMergeArrVals_mem hgm] at ha0
              cases a <;> first | exact ha0 | exact absurd hmem (by decide) |
                exact absurd hgm (by decide)
            · rw [evMergeArrVals_not_mem hgm]; rw [evMergeArrVals_not_mem hgm] at ha0; exact ha0
        have hfr2 : ElimVarFrame hm h2 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le,
           Nat.le_refl _, rfl, hfr1.cur_level_zero⟩
        have hlm2 : LitMarksClear h2.max_vars.toNat vsU.lit_mark := by
          have h1 : vsU.lit_mark = vsm.lit_mark :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .lit_mark) (by decide)
          have h2eq : vsmU.lit_mark = vsm.lit_mark :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .lit_mark) (by decide)
          rw [h1, ← h2eq]; exact hlm1
        have hnd2 : ArenaVarsNodup h2.arena_len.toNat vsU.arena := by
          rw [harU]; exact hnd1
        have hU_gu23 : vsU.glue_used[23]? = vs.glue_used[23]? := by
          have h1 : vsU.glue_used = vsm.glue_used :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .glue_used) (by decide)
          have h2eq : vsmU.glue_used = vsm.glue_used :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .glue_used) (by decide)
          rw [h1, ← h2eq]; exact hgu1
        exact ⟨hfr1.trans hfr2, hb2, hlens2, hw2, hlm2, hnd2,
          by rw [harU]; exact hrefs1, hal1, hcv1, hsc1, hU_gu23⟩
      | @setInconsistent _ _ lit hlit hfalse hent =>
        let h2 := hm.set_inconsistent 1#64
        have hvU_eq : vsmU.values = vs'.values :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .values) (by decide)
        have hfU : vsmU.values[lit.toNat]?.getD 0#8 = 0xFF#8 := by
          rw [hvU_eq]; exact hfalse
        have huns : (cnfOfClauses F_cur).Unsat :=
          dense_unsat_of_lit_neg hent (dense_vals_false_entails (hw1.toLevel0 hfr1.cur_level_zero)
            hlit hfU)
        have hw2 : CoreWitnessInv F0 F_cur h2 vsmU :=
          coreWitnessInv_congr hw1 rfl rfl rfl rfl rfl rfl (fun _ => huns)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hfr2 : ElimVarFrame hm h2 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le,
           Nat.le_refl _, rfl, hfr1.cur_level_zero⟩
        exact ⟨hfr1.trans hfr2, denseHdrBounds_set_inconsistent hb1 1#64,
          hlens1, hw2, hlm1, hnd1, hrefs1, hal1, hcv1, hsc1, hgu1⟩
      | @workScr _ _ fuel' tmp' wsort' tmk' gu' scr' hfuel htmp hwsort htmk hgu hscr hgu23 =>
        let h2 := hm.set_fuel fuel'
        let vsW : ArrVals :=
          { vsm with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                     glue_used := gu', scratch_buf := scr' }
        let vsU := evMergeArrVals defGatesM8Arrs vsW vs
        have hUnot : ∀ a ∉ ([.tmp_lits, .wsort, .tarjan_mark, .glue_used, .scratch_buf] :
            List ArrayFieldTag), vsU a = vsmU a := fun a ha => by
          by_cases hgm : a ∈ defGatesM8Arrs
          · have h1 : vsU a = vsW a := evMergeArrVals_mem hgm
            have h2eq : vsmU a = vsm a := evMergeArrVals_mem hgm
            rw [h1, h2eq]
            cases a <;> first | rfl | exact absurd ha (by decide)
          · exact (evMergeArrVals_not_mem hgm).trans (evMergeArrVals_not_mem hgm).symm
        have hU_lm : vsU.lit_mark = vsmU.lit_mark := hUnot .lit_mark (by decide)
        have hU_ar : vsU.arena = vsmU.arena := hUnot .arena (by decide)
        have hU_gu23 : vsU.glue_used[23]? = vs.glue_used[23]? := by
          have h1 : vsU.glue_used = gu' :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .glue_used) (by decide)
          have h2eq : vsmU.glue_used = vsm.glue_used :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .glue_used) (by decide)
          rw [h1, hgu23, ← h2eq]; exact hgu1
        have hw2 : CoreWitnessInv F0 F_cur h2 vsU :=
          coreWitnessInv_congr hw1 rfl rfl rfl rfl rfl rfl hw1.inconsistent_sound
            (hUnot .values (by decide)) (hUnot .level (by decide)) (hUnot .reason (by decide))
            (hUnot .trail (by decide)) (hUnot .trail_pos (by decide))
            (hUnot .frame_trail (by decide)) (hUnot .arena (by decide))
            (hUnot .watch_vec (by decide)) (hUnot .watch_stk (by decide))
        have hlens2 : ArrLensOk h2 elimVarArrs vsU := fun a ha => by
          by_cases hmem : a ∈ ([.tmp_lits, .wsort, .tarjan_mark, .glue_used, .scratch_buf] :
              List ArrayFieldTag)
          · rw [evMergeArrVals_mem (by
              have : [.tmp_lits, .wsort, .tarjan_mark, .glue_used, .scratch_buf] ⊆
                  defGatesM8Arrs := by decide
              exact this hmem)]
            cases a <;> first | exact htmp | exact hwsort | exact htmk | exact hgu | exact hscr |
              exact absurd hmem (by decide)
          · rw [hUnot a hmem]; exact hlens1 a ha
        have hfr2 : ElimVarFrame hm h2 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le, hfuel, rfl,
           hfr1.cur_level_zero⟩
        exact ⟨hfr1.trans hfr2, { hb1 with max_vars_lt := hb1.max_vars_lt }, hlens2, hw2,
          by rw [hU_lm]; exact hlm1,
          by rw [hU_ar]; exact hnd1,
          by rw [hU_ar]; exact hrefs1, hal1, hcv1, hsc1, hU_gu23⟩
      | @litMarkScr _ _ lm' scr' _ hlm_len hlm_clr hscr =>
        let vsL : ArrVals := { vsm with lit_mark := lm', scratch_buf := scr' }
        let vsU := evMergeArrVals defGatesM8Arrs vsL vs
        have hUnot : ∀ a ∉ ([.lit_mark, .scratch_buf] : List ArrayFieldTag),
            vsU a = vsmU a := fun a ha => by
          by_cases hgm : a ∈ defGatesM8Arrs
          · have h1 : vsU a = vsL a := evMergeArrVals_mem hgm
            have h2eq : vsmU a = vsm a := evMergeArrVals_mem hgm
            rw [h1, h2eq]
            cases a <;> first | rfl | exact absurd ha (by decide)
          · exact (evMergeArrVals_not_mem hgm).trans (evMergeArrVals_not_mem hgm).symm
        have hU_ar : vsU.arena = vsmU.arena := hUnot .arena (by decide)
        have hU_gu : vsU.glue_used = vsmU.glue_used := hUnot .glue_used (by decide)
        have hU_gu23 : vsU.glue_used[23]? = vs.glue_used[23]? := hU_gu ▸ hgu1
        have hw2 : CoreWitnessInv F0 F_cur h' vsU :=
          coreWitnessInv_congr hw1 rfl rfl rfl rfl rfl rfl hw1.inconsistent_sound
            (hUnot .values (by decide)) (hUnot .level (by decide)) (hUnot .reason (by decide))
            (hUnot .trail (by decide)) (hUnot .trail_pos (by decide))
            (hUnot .frame_trail (by decide)) (hUnot .arena (by decide))
            (hUnot .watch_vec (by decide)) (hUnot .watch_stk (by decide))
        have hlens2 : ArrLensOk h' elimVarArrs vsU := fun a ha => by
          by_cases hmem : a ∈ ([.lit_mark, .scratch_buf] : List ArrayFieldTag)
          · rw [evMergeArrVals_mem (by
              have : [.lit_mark, .scratch_buf] ⊆ defGatesM8Arrs := by decide
              exact this hmem)]
            cases a <;> first | exact hlm_len | exact hscr | exact absurd hmem (by decide)
          · rw [hUnot a hmem]; exact hlens1 a ha
        have hlm2 : LitMarksClear h'.max_vars.toNat vsU.lit_mark := fun l hl => by
          have h1 : vsU.lit_mark = lm' :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .lit_mark) (by decide)
          rw [h1]
          exact hlm_clr l (by omega)
        exact ⟨hfr1, hb1, hlens2, hw2, hlm2,
          by rw [hU_ar]; exact hnd1,
          by rw [hU_ar]; exact hrefs1, hal1, hcv1, hsc1, hU_gu23⟩
    | bveElim hhdr hval hlvl hrsn htrl htpos hph htmp hws htmk hgu hwvec hwstk hqs hsc
        hqp hqn hhp hps hlml hlmc hflrel hgarb hws1 hss hscrlen _hp _hn _hhi =>
      rcases hhdr with ⟨ag', ni', nr', rfl⟩
      let h2 := (((hm.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr')
      let vsU := evMergeArrVals defGatesM8Arrs vs' vs
      have hcfg2 : hm.CfgEq h2 := rfl
      have hlens2 : ArrLensOk h2 elimVarArrs vsU := fun a ha => by
        have ha0 := hlens1 a ha
        rw [expectedArrLen_congr_hdr (h := hm) (h' := h2) hcfg2]
        by_cases hgm : a ∈ defGatesM8Arrs
        · rw [evMergeArrVals_mem hgm]; rw [evMergeArrVals_mem hgm] at ha0
          cases a <;> simp only [ArrVals.get, expectedArrLen, ArrayFieldTag.elemTy, Val]
              at ha0 ⊢ <;>
            first | exact ha0 | (rw [hval]; exact ha0) | (rw [hlvl]; exact ha0) |
              (rw [hrsn]; exact ha0) | (rw [htrl]; exact ha0) | (rw [htpos]; exact ha0) |
              (rw [hph]; exact ha0) | (rw [htmp]; exact ha0) | (rw [hws]; exact ha0) |
              (rw [htmk]; exact ha0) | (rw [hgu]; exact ha0) | (rw [hwvec]; exact ha0) |
              (rw [hwstk]; exact ha0) | (rw [hqs]; exact ha0) | (rw [hsc]; exact ha0) |
              (rw [hqp]; exact ha0) | (rw [hqn]; exact ha0) | (rw [hhp]; exact ha0) |
              (rw [hps]; exact ha0) |
              (rw [hlml]; exact ha0) | (rw [hflrel.1]; exact ha0) |
              (rw [hgarb.1]; exact ha0) | exact hws1 | exact hss |
              (rw [hscrlen]; exact ha0) | exact absurd hgm (by decide)
        · rw [evMergeArrVals_not_mem hgm]; rw [evMergeArrVals_not_mem hgm] at ha0; exact ha0
      have har1_len : vsmU.arena.length = hm.arena_cap.toNat := hlens1 .arena (by decide)
      have hal1_le : hm.arena_len.toNat ≤ vsmU.arena.length := by
        have := hb1.arena_len_le; omega
      have hm_dm : hm.dense_mode ≠ 0#64 := by rw [hfr1.dense_mode]; exact hdm
      have hmw1 : DenseWatchesInv F_cur hm.cur_vars.toNat hm.arena_len.toNat hm.wlen.toNat
          vsmU.arena vsmU.watch_vec vsmU.watch_stk := by
        have hm0 := hw1.watches; unfold ModeWatchesInv at hm0
        rwa [ite_eq_right_iff.mpr (fun hd => absurd hd hm_dm)] at hm0
      have hgarbU : GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
          vsmU.arena vsU.arena := by
        have h1 : vsU.arena = vs'.arena :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .arena) (by decide)
        have h2eq : vsmU.arena = vsm.arena :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .arena) (by decide)
        rw [h1, h2eq]; exact hgarb
      obtain ⟨hrefs2, ha2, hsrch2, hnd2, hdw2⟩ :=
        gateClausesMarkedGarb_preserves_arena hal1_le hw1.arena hw1.srch_ok hgarbU
          (fun cr hcr => by rw [hrefs1]; exact hscr0 cr hcr)
      have hmw2 : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
          h2.dense_mode vsU.arena vsU.watch_vec vsU.watch_stk := by
        unfold ModeWatchesInv
        have h2_dm : h2.dense_mode ≠ 0#64 := hm_dm
        rw [ite_eq_right (fun hd => h2_dm hd)]
        have hwvU : vsU.watch_vec = vsmU.watch_vec := by
          have h1 : vsU.watch_vec = vs'.watch_vec :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_vec) (by decide)
          have h2eq : vsmU.watch_vec = vsm.watch_vec :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_vec) (by decide)
          rw [h1, hwvec, h2eq]
        have hwsU : vsU.watch_stk = vsmU.watch_stk := by
          have h1 : vsU.watch_stk = vs'.watch_stk :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_stk) (by decide)
          have h2eq : vsmU.watch_stk = vsm.watch_stk :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .watch_stk) (by decide)
          rw [h1, hwstk, h2eq]
        rw [hwvU, hwsU]
        exact hdw2 vsmU.watch_vec vsmU.watch_stk hm.wlen.toNat hmw1
      have hw2 : CoreWitnessInv F0 F_cur h2 vsU :=
        coreWitnessInv_update_arena_watches_lvl0 hw1 hfr1.cur_level_zero rfl
          hfr1.cur_level_zero rfl hw1.inconsistent_sound
          (by
            have h1 : vsU.values = vs'.values :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .values) (by decide)
            have h2eq : vsmU.values = vsm.values :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .values) (by decide)
            rw [h1, h2eq, hval])
          (by
            have h1 : vsU.level = vs'.level :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .level) (by decide)
            have h2eq : vsmU.level = vsm.level :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .level) (by decide)
            rw [h1, h2eq, hlvl])
          (by
            have h1 : vsU.reason = vs'.reason :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .reason) (by decide)
            have h2eq : vsmU.reason = vsm.reason :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .reason) (by decide)
            rw [h1, h2eq, hrsn])
          (by
            have h1 : vsU.trail = vs'.trail :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail) (by decide)
            have h2eq : vsmU.trail = vsm.trail :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail) (by decide)
            rw [h1, h2eq, htrl])
          (by
            have h1 : vsU.trail_pos = vs'.trail_pos :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail_pos) (by decide)
            have h2eq : vsmU.trail_pos = vsm.trail_pos :=
              evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .trail_pos) (by decide)
            rw [h1, h2eq, htpos])
          (by
            have h1 : vsU.frame_trail = vs.frame_trail :=
              evMergeArrVals_not_mem (sub := defGatesM8Arrs) (a := .frame_trail) (by decide)
            have h2eq : vsmU.frame_trail = vs.frame_trail :=
              evMergeArrVals_not_mem (sub := defGatesM8Arrs) (a := .frame_trail) (by decide)
            rw [h1, h2eq])
          ha2 hmw2 hsrch2
      have hlm2 : LitMarksClear h2.max_vars.toNat vsU.lit_mark := fun l hl => by
        have h1 : vsU.lit_mark = vs'.lit_mark :=
          evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .lit_mark) (by decide)
        have h0 : vsm.lit_mark.length = 2 * hm.max_vars.toNat := by
          have hl1 := hlens1 .lit_mark (by decide)
          rw [evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .lit_mark) (by decide)] at hl1
          exact hl1
        rw [h1]
        have hl' : l < 2 * h2.max_vars.toNat := hl
        change l < 2 * hm.max_vars.toNat at hl'
        exact hlmc l (by rw [hlml, h0]; omega)
      have hfr2 : ElimVarFrame hm h2 :=
        ⟨hcfg2, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le,
         Nat.le_refl _, rfl, hfr1.cur_level_zero⟩
      have hb2 : DenseHdrBounds h2 :=
        ⟨hb1.max_vars_lt, hb1.arena_cap_lt, hb1.wcap_lt, hb1.cur_vars_le,
         hb1.arena_len_le, hb1.wlen_le, hb1.trail_end_le, hb1.propagated_le⟩
      exact ⟨hfr1.trans hfr2, hb2, hlens2, hw2, hlm2, hnd2 hnd1,
        by change arenaClauseRefs vsU.arena hm.arena_len.toNat = _; rw [hrefs2, hrefs1],
        hal1, hcv1, hsc1,
        by
          have h1 : vsU.glue_used = vs'.glue_used :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .glue_used) (by decide)
          have h2eq : vsmU.glue_used = vsm.glue_used :=
            evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .glue_used) (by decide)
          rw [h1, hgu, ← h2eq]; exact hgu1⟩

private theorem elimVar_def_m8_post_inv {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    {np nn : BitVec 32} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscr0 : ∀ cr, ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat cr →
      cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hext : DefGatesM8Ext F_cur np.toNat nn.toNat vs.scratch_buf (h, vs) (h', vs'))
    (htmk' : TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ F hp h' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ defGatesM8Arrs)) vs ⋆ R)) m') :
    let vsU := evMergeArrVals defGatesM8Arrs vs' vs
    ElimVarInv F F0 F_cur hp h0 vs0 R h' vsU m' ∧
      arenaClauseRefs vsU.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat ∧
      h'.arena_len = h.arena_len ∧ h'.cur_vars = h.cur_vars ∧
      h'.scratch_cap = h.scratch_cap ∧ vsU.scratch_buf = vs'.scratch_buf := by
  dsimp only
  let vsU := evMergeArrVals defGatesM8Arrs vs' vs
  obtain ⟨hfr', hb', hlU, hwU, hlmU, hnd', hrefs', hal', hcv', hsc', hgu23'⟩ :=
    elimVar_def_m8_pure_inv hs.bounds hs.cap hs.lens hs.wit hs.lm hs.nodup
      hs.frame.cur_level_zero hs.dense hscr0 hext
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) defGatesM8Arrs evDefM8Arrs_sub
      elimVarArrs_nodup evDefM8Arrs_nodup]
    have h1 : ArrSet h' defGatesM8Arrs vsU = ArrSet h' defGatesM8Arrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ defGatesM8Arrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ defGatesM8Arrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]; exact ev_sep_carve_sub.mpr hm'
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have hcap' : ElimCapBounds h' :=
    ⟨by rw [hsc']; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     hfr'.extend_len_le, hfr'.tmp_len_le⟩
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs'.tarjan_mark := evMergeArrVals_mem (a := .tarjan_mark) (by decide)
    rw [this, hcv']; exact htmk'
  refine ⟨⟨hs.frame.trans hfr', hb', hcap', hlU, hwU, hlmU, htmkU, hnd',
    fun cr hcr => by rw [hrefs']; exact hs.refs_mono cr hcr,
    by rw [hfr'.dense_mode]; exact hs.dense, hgu23'.trans hs.gu23, hmemU⟩,
    hrefs', hal', hcv', hsc', hscrU⟩

public theorem elimVar_call_find_gates_dir {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32} {swap : Bool}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hFG : Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcap : m8MinCap ≤ h.scratch_cap.toNat)
    (hhi_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hv : v.toNat < h.cur_vars.toNat) (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hpos : ∀ i < np.toNat,
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat)
        (vs.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (2 * v.toNat + 1)
        (vs.scratch_buf[m8NegOff + j]?.getD 0#32))
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat →
      h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, .bool]) "kissat_find_gates_dir"
      (Arg.var hp, Arg.var v, Arg.var np, Arg.var nn, Arg.var swap, ()) k) m := by
  refine wp_call_of_spec _ _ (hFG (hp, v, np, nn, swap, ()) m _ _ ?_)
  dsimp only [findGatesDirSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) defGatesM8Arrs evDefM8Arrs_sub
    elimVarArrs_nodup evDefM8Arrs_nodup] at hm_c
  have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
    have : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
    rw [this]; exact hs.bounds.arena_len_le
  have hlm_clr : LitMarkClear vs.lit_mark := fun l hl => by
    have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hs.lens .lit_mark (by decide)
    exact hs.lm l (by omega)
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0
    exact hm0.layout
  have hscr0 : ∀ cr, ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat cr →
      cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    rintro cr (⟨i, hi, hnb, rfl⟩ | ⟨j, hj, hnb, rfl⟩)
    · have hp := hpos i hi; unfold BveEntryOk at hp
      rw [Nat.zero_add] at hnb
      rw [ite_eq_right (fun h => h hnb)] at hp
      simpa only [Nat.zero_add] using hp.1
    · have hn := hneg j hj; unfold BveEntryOk at hn
      change (vs.scratch_buf[m8NegOff + j]?.getD 0#32 &&& 0x80000000#32) = 0#32 at hnb
      rw [ite_eq_right (fun h => h hnb)] at hn
      exact hn.1
  have hdal : DefArrLensOk h defGatesM8Arrs vs := fun a ha => by
    rw [hs.lens a (evDefM8Arrs_sub ha)]
    cases a <;> first | rfl | exact absurd ha (by decide)
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ defGatesM8Arrs)) vs ⋆ R,
    ⟨⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.cap.scratch_cap_lt, hs.bounds.cur_vars_le,
      hs.bounds.arena_len_le, hs.bounds.trail_end_le, hs.frame.cur_level_zero, hs.dense⟩,
     hs.bounds.wcap_lt, hs.bounds.wlen_le, hcap⟩,
    hdal, defValsOk_of_coreWitness hs.wit hs.frame.cur_level_zero, hlm_clr, hs.tmk, hlay,
    hv, hnp, hnn,
    fun i hi => defEntryOk_of_bveEntryOk hal_le hs.wit.arena (hpos i hi),
    fun j hj => defEntryOk_of_bveEntryOk hal_le hs.wit.arena (hneg j hj),
    hhi_ok, defNonBinDisjoint_of_arenaClausesInv hs.wit.arena hscr0,
    ev_sep_carve_sub.mp hm_c, fun h' vs' m' hext htmk' hp' hn' hhi' hm' => ?_⟩
  obtain ⟨hsU, hrefsU, halU, hcvU, hscU, hscrU⟩ :=
    elimVar_def_m8_post_inv hs hscr0 hext htmk' hm'
  exact hK h' _ m' hsU hrefsU halU hcvU hscU
    (by rw [hscrU]; exact hhi')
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
      (1059 < h.scratch_cap.toNat → vs'.scratch_buf[1059]? = vs.scratch_buf[1059]?) →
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
    ev_sep_carve_sub.mp hm_c, fun h' vs' m' hext htmk' hp' hn' h1059 hm' => ?_⟩
  obtain ⟨hsU, harU, halU, hcvU, hscU, hscrU⟩ := elimVar_def_post_inv hs hext htmk' hm'
  exact hK h' _ m' hsU harU halU hcvU hscU
    (fun hcap1 => by rw [hscrU]; exact h1059 hcap1)
    (fun i hi => by rw [hscrU]; exact hp' i hi)
    (fun j hj => by rw [hscrU]; exact hn' j hj)

/-! ## 4. Resolution, Unit Assignment, Defrag, Commit & Flush Bridges -/

private theorem gateClausesMarkedGarb_clauseLits_eq {F_cur : List (List Nat)}
    {cv al r : Nat} {P : Nat → Prop} {ar ar' : List (BitVec 32)}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hgarb : GateClausesMarkedGarb P ar ar')
    (hP_ref : ∀ i, P i → i ∈ arenaClauseRefs ar al)
    (hr : r ∈ arenaClauseRefs ar al) :
    arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hwf := ha.refs_wf r hr
  have hnxt_le := hwf.2.2.2.1
  have hmid : ∀ j, r < j → j < arenaNextOff ar al r → ar'[j]? = ar[j]? := by
    intro j hj1 hj2
    rcases hgarb.2 j (by omega) with heq | ⟨hPj, _⟩
    · exact heq
    · exfalso
      have hjr := hP_ref j hPj
      have hle := arenaScanRefs_disjoint hr hjr hj1
      omega
  have hsz_eq : arenaClauseSize ar' r = arenaClauseSize ar r := by
    unfold arenaClauseSize; rw [hmid (r + 2) (by omega) (by omega)]
  have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by have := hwf.2.2.1; omega
  have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
    rw [hsz_eq, hgarb.1]; exact hbd1
  exact arenaClauseLits_eq_of_hold hbd1 hbd2 hsz_eq fun j hj =>
    hmid (r + 3 + j) (by omega) (by have := hwf.2.2.1; omega)

public theorem elimVar_call_gen_pair_lit {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {l0 pc nc : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscr_min : 1060 ≤ h.scratch_cap.toNat)
    (hhi_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hpc : if (pc &&& 0x80000000#32) ≠ 0#32 then
        let ot := (pc &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, ot])
      else
        pc.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        (∀ l ∈ arenaClauseLits vs.arena pc.toNat, l < 2 * h.cur_vars.toNat) ∧
        ((arenaClauseLits vs.arena pc.toNat).map (· / 2)).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vs.arena pc.toNat)))
    (hnc : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena (l0.toNat ^^^ 1) nc)
    (hpc_nsat : if (pc &&& 0x80000000#32) ≠ 0#32 then
        vs.values[(pc &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 ≠ 1#8
      else
        ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
          vs.values[l]?.getD 0#8 ≠ 1#8)
    (hK : ∀ (gr : BitVec 32) (tl' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      tl'.toNat ≤ h.cur_vars.toNat →
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap → h'.tmp_len = tl' → h.CfgEq h' →
      vs'.values = vs.values →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat →
      ((pc &&& 0x80000000#32) = 0#32 →
        arenaClauseLits vs'.arena pc.toNat = arenaClauseLits vs.arena pc.toNat) →
      ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      (gr = 0#32 ∨ gr = 1#32 ∨ gr = 2#32) →
      (gr = 1#32 → tl' = 1#64 →
        if (pc &&& 0x80000000#32) ≠ 0#32 then
          (vs'.tmp_lits[0]?.getD 0#32).toNat ≠ (pc &&& 0x7FFFFFFF#32).toNat
        else
          ∀ l ∈ arenaClauseLits vs.arena pc.toNat, l ≠ l0.toNat →
            l ≠ (vs'.tmp_lits[0]?.getD 0#32).toNat) →
      (gr ≠ 0#32 →
        (∀ k < tl'.toNat, (vs'.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        ((vs'.tmp_lits.take tl'.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs'.tmp_lits.take tl'.toNat).map BitVec.toNat))) →
      wp Γ Q X (k (gr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_generate_resolvent_pair_lit"
      (Arg.var hp, Arg.var l0, Arg.var pc, Arg.var nc, ()) k) m := by
  refine wp_call_of_spec _ _ (hGP (hp, l0, pc, nc, ()) m _ _ ?_)
  dsimp only [generateResolventPairLitSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) bveResolvePairArrs evResolvePairArrs_sub
    elimVarArrs_nodup evResolvePairArrs_nodup] at hm_c
  have hl0w := hs.wit.toLevel0 hs.frame.cur_level_zero
  have hvs : Level0ValsSound F_cur h.cur_vars.toNat vs.values :=
    level0ValsSound_of_level0 hl0w
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0
    exact hm0.layout
  have hP_ref : ∀ i, ((nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat) →
      i ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    rintro i ⟨hnb, rfl⟩
    unfold BveEntryOk at hnc
    rw [ite_eq_right (fun h => h hnb)] at hnc
    exact hnc.1
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs ⋆ F hp h ⋆ R,
    hs.bounds, hscr_min, hs.cap.scratch_cap_lt,
    fun a ha => hs.lens a (evResolvePairArrs_sub ha), hs.wit.arena, hs.wit.srch_ok, hs.nodup,
    hvs, hs.lm, hlay, hl0, hpc, hnc, hpc_nsat, hhi_ok,
    (by
      rw [show (Eq (h.At hp) ⋆ ArrSet h bveResolvePairArrs vs ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs ⋆ F hp h ⋆ R)) =
        (Eq (h.At hp) ⋆ (ArrSet h bveResolvePairArrs vs ⋆
          ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs) ⋆ F hp h ⋆ R) by ac_rfl]
      exact hm_c),
    fun gr ag' ni' nr' tl' vs' m' hl' hval' hwv' hwstk' _hqs' _hsc' hlm_clr _hflrel hgarb hscrf
        hhi' htl_le hgr_rng hgr_notpc hgr_post hm' => ?_⟩
  let h' := (((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr').set_tmp_len tl'
  let vsU := evMergeArrVals bveResolvePairArrs vs' vs
  have hcfg : h.CfgEq h' := rfl
  have hcv := hs.bounds.cur_vars_le
  have htl_mv : tl'.toNat ≤ h'.max_vars.toNat := by
    change tl'.toNat ≤ h.max_vars.toNat; omega
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ bveResolvePairArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hcfg]
      exact hs.lens a ha
  have harU : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
  have hvalU : vsU.values = vs.values := by
    have : vsU.values = vs'.values := evMergeArrVals_mem (a := .values) (by decide)
    rw [this, hval']
  have hwvU : vsU.watch_vec = vs.watch_vec := by
    have : vsU.watch_vec = vs'.watch_vec := evMergeArrVals_mem (a := .watch_vec) (by decide)
    rw [this, hwv']
  have hwsU : vsU.watch_stk = vs.watch_stk := by
    have : vsU.watch_stk = vs'.watch_stk := evMergeArrVals_mem (a := .watch_stk) (by decide)
    rw [this, hwstk']
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
    have h1 : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
    rw [h1]; exact hs.bounds.arena_len_le
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0; exact hm0
  obtain ⟨hrefs, ha', hsrch', hnd', hdw'⟩ :=
    gateClausesMarkedGarb_preserves_arena hal_le hs.wit.arena hs.wit.srch_ok hgarb hP_ref
  have hmwU : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vsU.arena vsU.watch_vec vsU.watch_stk := by
    unfold ModeWatchesInv
    have h_dm : h'.dense_mode ≠ 0#64 := hs.dense
    rw [ite_eq_right (fun hd => h_dm hd)]
    rw [harU, hwvU, hwsU]
    exact hdw' vs.watch_vec vs.watch_stk h.wlen.toNat hdw0
  have hwU : CoreWitnessInv F0 F_cur h' vsU :=
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound hvalU
      (evMergeArrVals_not_mem (a := .level) (by decide))
      (evMergeArrVals_not_mem (a := .reason) (by decide))
      (evMergeArrVals_not_mem (a := .trail) (by decide))
      (evMergeArrVals_not_mem (a := .trail_pos) (by decide))
      (evMergeArrVals_not_mem (a := .frame_trail) (by decide))
      (harU ▸ ha') hmwU (harU ▸ hsrch')
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs'.lit_mark := evMergeArrVals_mem (a := .lit_mark) (by decide)
    rw [this]; exact hlm_clr
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      evMergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this]; exact hs.tmk
  have hfrU : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, htl_mv, hs.frame.fuel_le,
     hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hbU : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcapU : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, htl_mv⟩
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) bveResolvePairArrs evResolvePairArrs_sub
      elimVarArrs_nodup evResolvePairArrs_nodup]
    have h1 : ArrSet h' bveResolvePairArrs vsU = ArrSet h' bveResolvePairArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs := by
      rw [ArrSet.congr_hdr hcfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2, ← hF hp h h' hcfg]
    rw [show (Eq (h'.At hp) ⋆ (ArrSet h' bveResolvePairArrs vs' ⋆
      ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs) ⋆ F hp h ⋆ R) =
      (Eq (h'.At hp) ⋆ ArrSet h' bveResolvePairArrs vs' ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs ⋆ F hp h ⋆ R)) by ac_rfl]
    exact hm'
  have htmpU : vsU.tmp_lits = vs'.tmp_lits := evMergeArrVals_mem (a := .tmp_lits) (by decide)
  have hguU : vsU.glue_used = vs.glue_used :=
    evMergeArrVals_not_mem (sub := bveResolvePairArrs) (a := .glue_used) (by decide)
  exact hK gr tl' h' vsU m' htl_le
    ⟨hfrU, hbU, hcapU, hlU, hwU, hlmU, htmkU, harU ▸ hnd' hs.nodup,
     fun cr hcr => by
       have hal_eq : h'.arena_len = h.arena_len := rfl
       rw [hal_eq, harU, hrefs]; exact hs.refs_mono cr hcr, hs.dense,
     hguU ▸ hs.gu23, hmemU⟩
    rfl rfl rfl rfl hcfg hvalU
    (by have hal_eq : h'.arena_len = h.arena_len := rfl; rw [hal_eq, harU, hrefs])
    (fun hnb => by
      rw [harU]
      have hpc_r : pc.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
        rw [ite_eq_right (fun h => h hnb)] at hpc; exact hpc.1
      exact gateClausesMarkedGarb_clauseLits_eq hal_le hs.wit.arena hgarb hP_ref hpc_r)
    (hscrU ▸ hscrf) (by rw [hscrU]; exact hhi')
    hgr_rng (htmpU ▸ hgr_notpc) (htmpU ▸ hgr_post)

public theorem elimVar_call_heap_push {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp hlen : BitVec 64} {uv : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhlen : hlen.toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (hlen' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      hlen'.toNat ≤ h.cur_vars.toNat →
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.scratch_buf = vs.scratch_buf → vs'.watch_vec = vs.watch_vec →
      vs'.watch_stk = vs.watch_stk → vs'.flags = vs.flags →
      wp Γ Q X (k (hlen', ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "kissat_elim_heap_push"
      (Arg.var hp, Arg.var hlen, Arg.var uv, ()) k) m := by
  refine wp_call_of_spec _ _ (hPush (hp, hlen, uv, ()) m _ _ ?_)
  dsimp only [elimHeapPushSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evPushArrs evPushArrs_sub
    elimVarArrs_nodup evPushArrs_nodup] at hm_c
  have hok : ElimHeapPushOk h vs.watch_vec vs.watch_stk vs.q_stamp vs.work_stk1 vs.score
      vs.sim_sig :=
    ⟨⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
      hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide),
      hs.lens .q_stamp (by decide), hs.lens .score (by decide)⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.cur_vars_le,
      hs.lens .work_stk1 (by decide), hs.lens .sim_sig (by decide)⟩⟩
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0
    exact hm0.layout
  simp only [evPushArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm_c
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.q_stamp, vs.work_stk1, vs.score, vs.sim_sig,
    ArrSet h (elimVarArrs.filter (· ∉ evPushArrs)) vs ⋆ R, hok, hlay, ev_sep_carve6_f.mp hm_c,
    fun hlen' ws1' ss' m' hws1 hss hle hm' => ?_⟩
  let vs' : ArrVals := { vs with work_stk1 := ws1', sim_sig := ss' }
  have hl' : ArrLensOk h elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hws1 | exact hss
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') evPushArrs evPushArrs_sub
      elimVarArrs_nodup evPushArrs_nodup,
      ev_rest_congr (sub := evPushArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd ha (by decide))]
    simp only [evPushArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact ev_sep_carve6_f.mpr hm'
  exact hK hlen' vs' m' (hle hhlen)
    ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
     hs.dense, hs.gu23, hmem'⟩ rfl rfl rfl rfl rfl rfl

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
      vs'.values = (vs.values.set ul.toNat 1#8).set (ul.toNat ^^^ 1) 0xFF#8 →
      h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_assign_at_level"
      (Arg.var hp, Arg.var ul, Arg.imm 0xFFFFFFFF#32, Arg.imm 0#32, ()) k) m := by
  refine wp_call_of_spec _ _ (hAsn (hp, ul, 0xFFFFFFFF#32, 0#32, ()) m _ _ ?_)
  dsimp only [assignAtLevelSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evAssignDeactArrs evAssignDeactArrs_sub
    elimVarArrs_nodup evAssignDeactArrs_nodup] at hm_c
  have hmv := hs.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hs.bounds.cur_vars_le
  have hl_val : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
  have hl_ph : vs.phases.length = h.max_vars.toNat := hs.lens .phases (by decide)
  have hl_fl : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hl_lvl : vs.level.length = h.max_vars.toNat := hs.lens .level (by decide)
  have hl_rsn : vs.reason.length = h.max_vars.toNat := hs.lens .reason (by decide)
  have hl_trl : vs.trail.length = h.max_vars.toNat := hs.lens .trail (by decide)
  have hl_tpos : vs.trail_pos.length = h.max_vars.toNat := hs.lens .trail_pos (by decide)
  have hl_qp : vs.q_prev.length = h.max_vars.toNat := hs.lens .q_prev (by decide)
  have hl_qn : vs.q_next.length = h.max_vars.toNat := hs.lens .q_next (by decide)
  have hl_qs : vs.q_stamp.length = h.max_vars.toNat := hs.lens .q_stamp (by decide)
  have hl_hp : vs.heap.length = h.max_vars.toNat := hs.lens .heap (by decide)
  have hl_ps : vs.pos.length = h.max_vars.toNat := hs.lens .pos (by decide)
  have hl_sc : vs.score.length = h.max_vars.toNat := hs.lens .score (by decide)
  have hok : AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos :=
    ⟨hcv,
     Nat.lt_trans hmv (by decide),
     hl_val.symm ▸ Nat.mul_le_mul_left 2 hcv,
     hl_ph.symm ▸ hcv, hl_fl.symm ▸ hcv, hl_lvl.symm ▸ hcv,
     hl_rsn.symm ▸ hcv, hl_tpos.symm ▸ hcv, hl_trl.symm ▸ Nat.le_refl _⟩
  have hdeact_ok : AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score :=
    ⟨hl_qp.symm ▸ hcv, hl_qn.symm ▸ hcv, hl_qs.symm ▸ hcv,
     hl_hp.symm ▸ hcv, hl_ps.symm ▸ hcv, hl_sc.symm ▸ hcv⟩
  let rest := ArrSet h (elimVarArrs.filter (· ∉ evAssignDeactArrs)) vs
  have hm_pre : (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail
      vs.trail_pos ⋆
      AssignDeactExtraMem h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score ⋆
      F hp h ⋆ (rest ⋆ R)) m := by
    unfold AssignMem AssignDeactExtraMem
    change (Eq (h.At hp) ⋆ (ArrSet h evAssignDeactArrs vs ⋆ rest) ⋆ F hp h ⋆ R) m at hm_c
    simp only [evAssignDeactArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm_c
    exact ev_sep_carve13_assign_in hm_c
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
    rest ⋆ R, hok, ?_⟩
  have hl0w := hs.wit.toLevel0 hs.frame.cur_level_zero
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned hl0w hul hun
  have hcond : ¬ (h.cur_vars.toNat ≤ ul.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[ul.toNat]?.getD 0#8 ≠ 0#8 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
    rintro (h1 | h2 | h3 | h4)
    · exact absurd (Nat.div_lt_of_lt_mul hul) (Nat.not_lt.mpr h1)
    · exact absurd (Nat.lt_of_lt_of_le hte_lt hcv) (Nat.not_lt.mpr h2)
    · exact h3 hun
    · exact h4 rfl
  split
  · exact absurd ‹_› hcond
  refine ⟨vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score, hdeact_ok, hm_pre, ?_⟩
  intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
    hfl_len hqp_len hqn_len hhp_len hps_len hm'
  let h' := assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
  let vals' := (vs.values.set ul.toNat 1#8).set (ul.toNat ^^^ 1) 0xFF#8
  let ph' :=
    if h.probing = 0#64 then
      vs.phases.set (ul.toNat / 2) (if (ul &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
    else vs.phases
  let lvl' := vs.level.set (ul.toNat / 2) 0#32
  let rsns' := vs.reason.set (ul.toNat / 2) 0xFFFFFFFF#32
  let tpos' := vs.trail_pos.set (ul.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
  let trl' := vs.trail.set h.trail_end.toNat ul
  let vs' : ArrVals :=
    { vs with values := vals', phases := ph', flags := fl', level := lvl',
              reason := rsns', trail := trl', trail_pos := tpos',
              q_prev := qp', q_next := qn', heap := hp', pos := ps' }
  have hdp : ArrLensOk h densePropArrs vs := fun a ha => hs.lens a (by
    have : densePropArrs ⊆ elimVarArrs := by decide
    exact this ha)
  have hph_len : ph'.length = h.max_vars.toNat := by
    dsimp only [ph']; split <;> first | (rw [List.length_set]; exact hl_ph) | exact hl_ph
  have hfl_len' : fl'.length = h.max_vars.toNat := hfl_len.trans hl_fl
  have hl0' := level0WitnessInv_assignLvl0 hs.bounds hdp hl0w hul hun hent hfl_len' hph_len
    unass' (h.unflushed + 1#64)
  have hte_inc : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hte_lt hcv)) hmv) (by decide))
  have hcfg : h.CfgEq h' := rfl
  have hw_tmp := hl0'.2.2.toCore0
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_congr hw_tmp rfl rfl rfl rfl rfl rfl hw_tmp.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hb' : DenseHdrBounds h' :=
    ⟨hl0'.1.max_vars_lt, hl0'.1.arena_cap_lt, hl0'.1.wcap_lt, hl0'.1.cur_vars_le,
     hl0'.1.arena_len_le, hl0'.1.wlen_le, hl0'.1.trail_end_le, hl0'.1.propagated_le⟩
  have hl_vals' : vals'.length = 2 * h.max_vars.toNat := by
    simp only [vals', List.length_set]; exact hl_val
  have hl_lvl' : lvl'.length = h.max_vars.toNat := by
    simp only [lvl', List.length_set]; exact hl_lvl
  have hl_rsns' : rsns'.length = h.max_vars.toNat := by
    simp only [rsns', List.length_set]; exact hl_rsn
  have hl_trl' : trl'.length = h.max_vars.toNat := by
    simp only [trl', List.length_set]; exact hl_trl
  have hl_tpos' : tpos'.length = h.max_vars.toNat := by
    simp only [tpos', List.length_set]; exact hl_tpos
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h') hcfg]
    have h0 := hs.lens a ha
    cases a <;> simp only [ArrVals.get, expectedArrLen, ArrayFieldTag.elemTy, Val] at h0 ⊢ <;>
      (first
        | exact h0 | exact hl_vals' | exact hph_len | exact hfl_len'
        | exact hl_lvl' | exact hl_rsns' | exact hl_trl' | exact hl_tpos'
        | exact hqp_len.trans h0 | exact hqn_len.trans h0
        | exact hhp_len.trans h0 | exact hps_len.trans h0)
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vs') evAssignDeactArrs evAssignDeactArrs_sub
      elimVarArrs_nodup evAssignDeactArrs_nodup]
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ evAssignDeactArrs)) vs' = rest := by
      rw [ArrSet.congr_hdr hcfg.symm]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ evAssignDeactArrs := by
          simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
        cases a <;> first | rfl | exact absurd hnot (by decide)
    change (Eq (h'.At hp) ⋆ (ArrSet h' evAssignDeactArrs vs' ⋆
      ArrSet h' (elimVarArrs.filter (· ∉ evAssignDeactArrs)) vs') ⋆ F hp h' ⋆ R) m'
    rw [h2]
    unfold assignPostLvl0Mem AssignMem AssignDeactExtraMem at hm'
    simp only [evAssignDeactArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    rw [← sep_assoc] at hm'
    exact ev_sep_carve13_assign_out hm'
  exact hK h' vs' m'
    ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense,
     hs.gu23, hmem'⟩
    rfl rfl rfl rfl rfl rfl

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
    ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense,
     hs.gu23, hmem'⟩
    rfl rfl rfl rfl rfl

public theorem elimVar_call_commit {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp r_off r_end : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscr_min : 1060 ≤ h.scratch_cap.toNat)
    (hhi_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hlo : r_off.toNat ≤ r_end.toNat) (hhi : r_end.toNat ≤ h.scratch_cap.toNat)
    (hres : ResBufOk F_cur h.cur_vars.toNat vs.scratch_buf r_end.toNat r_off.toNat)
    (hK : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf →
      (∀ cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h'.cur_vars = h.cur_vars → h'.scratch_cap = h.scratch_cap →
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
    hs.bounds, hscr_min, hs.cap.scratch_cap_lt, fun a ha => hs.lens a (ev_commit_sub ha),
    hs.wit, hs.nodup, hs.frame.cur_level_zero, hs.dense, hlo, hhi, hhi_ok, hres,
    ev_sep_carve_sub.mp hm_c,
    fun r h' vs' m' hfr' hb' hl' hw' hnd' hscr' hmono hrdom huns hgu23' hm' => ?_⟩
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
  have hscrU : vsU.scratch_buf = vs.scratch_buf :=
    (evMergeArrVals_mem (a := .scratch_buf) (by decide)).trans hscr'
  have hguU : vsU.glue_used[23]? = vs0.glue_used[23]? := by
    have h1 : vsU.glue_used = vs'.glue_used := evMergeArrVals_mem (a := .glue_used) (by decide)
    rw [h1, hgu23']; exact hs.gu23
  exact hK r h' vsU m'
    ⟨hfrU, hb', hcap', hlU, hwU, hlmU, htmkU, harU ▸ hnd',
     fun cr hcr => harU ▸ hmono cr (hs.refs_mono cr hcr),
     by rw [hfr'.dense_mode]; exact hs.dense, hguU, hmemU⟩
    hscrU (fun cr hcr => harU ▸ hmono cr hcr) hfr'.hdr.cur_vars hsc hrdom huns

public theorem elimVar_call_flush {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hFl : Γ.Has "kissat_dense_flush_units"
      (denseFlushUnitsSpecWith (fun _ _ => True) DenseFlushFrame F))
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
    trivial, hs.bounds, fun a ha => hs.lens a (ev_unit_sub ha), hs.wit, hs.nodup,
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
  have hguU : vsU.glue_used = vs.glue_used :=
    evMergeArrVals_not_mem (sub := denseUnitArrs) (a := .glue_used) (by decide)
  exact hK ok h' vsU m'
    ⟨hfrU, hb', hcap', hlU, hwU, hlmU, htmkU, harU ▸ hnd',
     by rw [harU, hfr'.arena_refs]; exact hs.refs_mono,
     by rw [hfr'.dense_mode]; exact hs.dense,
     hguU ▸ hs.gu23, hmemU⟩ huns

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
