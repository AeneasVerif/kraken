/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2Part1
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shard-2 `Spec.Le` Callee Adapters (`Proofs.Full.Adapters2`)

Weakens all `14` Definition & Probe local callee contracts to canonical `Spec.<Callee>.<fn>Spec`
counterparts (`0` `FrameCalc`, `0` 41-way `cases`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Full

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib

/-! ## 4. Definition Adapters (`Gates`, `Backtrack`, & `Kitten`) -/

private theorem def_bv32_bit0_cases (x : BitVec 32) :
    x &&& 1#32 = 0#32 ∨ x &&& 1#32 = 1#32 := by
  have hlt : (x &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rcases (by omega : (x &&& 1#32).toNat = 0 ∨ (x &&& 1#32).toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))

private theorem defGate_carve {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ Spec.Definition.defGateCallArrs) (hnd : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defGateCallArrs vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m :=
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defGateCallArrs vs ⋆
      (Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m := sep_cast hm (by ac_rfl)
  sep_cast (arrSet_carve_wrap hsub Proofs.Definition.defGateCallArrs_nodup hnd hm0) (by ac_rfl)

private theorem defGate_merge {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ Spec.Definition.defGateCallArrs) (hnd : sub.Nodup)
    (hunw : ∀ a ∈ Spec.Definition.defGateCallArrs.filter (· ∉ sub), vs' a = vs a)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m') :
    (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defGateCallArrs vs' ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs' ⋆ R) m' := by
  have hm0' : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter (· ∉ sub)) vs ⋆
        (Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R))) m' := sep_cast hm' (by ac_rfl)
  have hm0 := arrSet_merge_wrap (hp := hp) (h := h) (h' := h) rfl hsub
    Proofs.Definition.defGateCallArrs_nodup hnd hunw hm0'
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm0 ⊢
  exact sep_cast hm0 (by ac_rfl)

private theorem defArrLen_eq_expected_defAssign (h : FullHdr) :
    ∀ a ∈ Spec.Definition.defAssignArrs,
      Spec.Definition.defArrLen h a = Spec.Dense.expectedArrLen h a := by
  dsimp only [Spec.Definition.defAssignArrs]
  repeat (first | exact forall_mem_nil | refine forall_mem_cons rfl ?_)

private theorem defArrLen_eq_expected_bveGateM8 (h : FullHdr) :
    ∀ a ∈ Spec.Gates.bveGateM8Arrs,
      Spec.Definition.defArrLen h a = Spec.Dense.expectedArrLen h a := by
  dsimp only [Spec.Gates.bveGateM8Arrs]
  repeat (first | exact forall_mem_nil | refine forall_mem_cons rfl ?_)

private theorem defArrLen_eq_expected_bveElim (h : FullHdr) :
    ∀ a ∈ Spec.Gates.bveElimClauseArrs,
      Spec.Definition.defArrLen h a = Spec.Dense.expectedArrLen h a := by
  dsimp only [Spec.Gates.bveElimClauseArrs]
  repeat (first | exact forall_mem_nil | refine forall_mem_cons rfl ?_)

public theorem def_assignAtLevel0_le :
    Proofs.Definition.assignAtLevel0Spec.Le Spec.Backtrack.assignAtLevelSpec := by
  rintro ⟨hp, lit, rsn, lvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlit, hte, hval, hlvl, hm, hQ⟩
  have hlen_d : Spec.Dense.ArrLensOk h Spec.Definition.defAssignArrs vs := fun a ha =>
    (hlen a ha).trans (defArrLen_eq_expected_defAssign h a ha)
  dsimp only [Proofs.Definition.defUnitEmpFrame] at hm
  refine assignAtLevel_deact_core_le (as := Spec.Definition.defAssignArrs) (R := R)
    (by decide) (by decide) (dimacs2_lt_i31 hb.max_vars_lt) hb.cur_vars_le hlen_d
    (by simpa only [sep_emp, sep_assoc] using hm)
    (fun hbad => by
      rcases hbad with h1 | h2 | h3
      · omega
      · have := hb.cur_vars_le; omega
      · exact False.elim (h3 hval)) ?_
  intro _ fl' unass' qsi' qss' qf' ql' hl' qp' qn' hp' ps' phases' m'
    hfl' hph' hqp' hqn' hhp' hps' _ h' vs' hm'
  dsimp only [h', vs'] at hm'; rw [hlvl] at hm'; simp only [↓reduceIte] at hm'
  exact hQ fl' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
    hfl' hqp' hqn' hhp' hps' hph'
    (by dsimp only [Proofs.Definition.defUnitEmpFrame]; simpa only [sep_emp, sep_assoc] using hm')

public theorem def_findEquivGateDirM8_le :
    (Proofs.Definition.findEquivGateDirM8SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findEquivalenceGateDirSpec := by
  rintro ⟨hp, np, nn, _swap, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hcap, hnp, hnn, hbinp, hbinn, hm, hQ⟩
  have hsub : ([.values, .lit_mark, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defGateCallArrs := by decide
  have hm1 := defGate_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm1
  have hcv := hb.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine ⟨h, vs.values, vs.lit_mark, vs.scratch_buf, h.cur_vars.toNat,
    ArrSet h (Spec.Definition.defGateCallArrs.filter
      (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
      Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R,
    by change 2 * h.cur_vars.toNat ≤ vs.values.length; omega,
    by change 2 * h.cur_vars.toNat ≤ vs.lit_mark.length; omega,
    hlm, hsl ▸ hcap, hnp, hnn, hbinp, hbinn, sep_cast hm1 (by ac_rfl), ?_⟩
  intro ok lm' scr' m' hlm_len hlm' hscr hm'
  let vs' := (vs.set .lit_mark lm').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.values, .lit_mark, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defGateCallArrs.filter
        (· ∉ [.values, .lit_mark, .scratch_buf])) vs ⋆
        Proofs.Definition.defGatesEmpFrame hp h vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, vs', sep_emp]
    exact sep_cast hm' (by ac_rfl)
  have hm_post := defGate_merge hsub (by decide) (fun a ha => by
    have hn : a ∉ ([.values, .lit_mark, .scratch_buf] : List ArrayFieldTag) :=
      of_decide_eq_true (List.mem_filter.mp ha).2
    exact (ArrVals.get_set_of_not_mem (a := .scratch_buf) (by decide) hn).trans
      (ArrVals.get_set_of_not_mem (a := .lit_mark) (by decide) hn))
    hm_sub
  exact hQ ok lm' scr' m' (by change lm'.length = 2 * h.max_vars.toNat; omega) hlm' hscr hm_post

public theorem def_findAndGateM8Bve_le :
    (Proofs.Definition.findAndGateM8BveSpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findAndGateSpec := by
  rintro ⟨hp, _lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hlm, hwsl, _hlit, hln, hon, hgl, hgo, hhp, hm, hQ⟩
  have hgm8 : Spec.Gates.gatesM8.capMin ≤ h.scratch_cap.toNat := Nat.le_trans (by decide) hb.m8_cap
  have hbve : Spec.Gates.GatesBveBounds h :=
    ⟨hb.hdr.max_vars_lt, hb.hdr.arena_cap_lt, hb.wcap_lt, hb.hdr.scratch_cap_lt,
      hb.hdr.cur_vars_le, hb.hdr.arena_len_le, hb.wlen_le, Nat.le_trans (by decide) hb.m8_cap⟩
  have hlen' : Spec.Dense.ArrLensOk h Spec.Gates.bveGateM8Arrs vs := fun a ha =>
    (hlen a ha).trans (defArrLen_eq_expected_bveGateM8 h a ha)
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm
  refine ⟨h, vs, R, hbve, hgm8, hlen', hlm, hwsl, hln, hon, hgl, hgo, hhp,
    by simpa only [sep_emp, sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hrel har_len hv hwv hws hqs hsc hlm' hfl har hslen hscr hhp' hm'
  refine hQ ok h' vs' m' hrel
    (fun a ha => (har_len a ha).trans (defArrLen_eq_expected_bveGateM8 h' a ha).symm)
    hv hwv hws hqs hsc hlm' hfl har hslen hscr hhp'
    (by dsimp only [Proofs.Definition.defGatesEmpFrame]; simpa only [sep_emp, sep_assoc] using hm')

public theorem def_findIteGateSideM8_le :
    (Proofs.Definition.findIteGateSideM8SpecWith Proofs.Definition.defGatesEmpFrame).Le
      Spec.Gates.findIteGateSideSpec := by
  rintro ⟨hp, v, np, nn, _neg, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hwsl, hv, hnp, hnn, hgp, hgn, hhp, hm, hQ⟩
  have hite : Spec.Gates.gatesM8Ite.capMin ≤ h.scratch_cap.toNat :=
    Nat.le_trans (by decide) hb.m8_cap
  have hbve : Spec.Gates.GatesBveBounds h :=
    ⟨hb.hdr.max_vars_lt, hb.hdr.arena_cap_lt, hb.wcap_lt, hb.hdr.scratch_cap_lt,
      hb.hdr.cur_vars_le, hb.hdr.arena_len_le, hb.wlen_le, Nat.le_trans (by decide) hb.m8_cap⟩
  have hlen' : Spec.Dense.ArrLensOk h Spec.Gates.bveElimClauseArrs vs := fun a ha =>
    (hlen a ha).trans (defArrLen_eq_expected_bveElim h a ha)
  dsimp only [Proofs.Definition.defGatesEmpFrame] at hm
  refine ⟨h, vs, R, hbve, hite, hlen', hwsl, hv, hnp, hnn,
    (fun i hi h0 => by have hg := hgp i hi; unfold Spec.Gates.GateEntryOk at hg
                       simp only [h0] at hg; have := hg.1; omega),
    (fun j hj h0 => by have hg := hgn j hj; unfold Spec.Gates.GateEntryOk at hg
                       simp only [h0] at hg; have := hg.1; omega),
    hhp, by simpa only [sep_emp, sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hrel har_len hv' hwv hws hqs hsc hfl har hscr hhp' hm'
  refine hQ ok h' vs' m' hrel
    (fun a ha => (har_len a ha).trans (defArrLen_eq_expected_bveElim h' a ha).symm)
    hv' hwv hws hqs hsc hfl har hscr hhp'
    (by dsimp only [Proofs.Definition.defGatesEmpFrame]; simpa only [sep_emp, sep_assoc] using hm')

private theorem defUnitArrs_nodup : Spec.Definition.defUnitArrs.Nodup := by decide

private theorem defUnit_carve {hp : BitVec 64} {h : FullHdr} {sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ Spec.Definition.defUnitArrs) (hnd : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defUnitArrs vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m :=
  have hm0 : (Eq (h.At hp) ⋆ ArrSet h Spec.Definition.defUnitArrs vs ⋆
      (Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m := sep_cast hm (by ac_rfl)
  sep_cast (arrSet_carve_wrap hsub defUnitArrs_nodup hnd hm0) (by ac_rfl)

private theorem defUnit_merge {hp : BitVec 64} {h h' : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcfg : h.CfgEq h') (hsub : sub ⊆ Spec.Definition.defUnitArrs) (hnd : sub.Nodup)
    (hunw : ∀ a ∈ Spec.Definition.defUnitArrs.filter (· ∉ sub), vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ sub)) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' Spec.Definition.defUnitArrs vs' ⋆
      Proofs.Definition.defUnitEmpFrame hp h' ⋆ R) m' := by
  have hm0' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ sub)) vs ⋆
        (Proofs.Definition.defUnitEmpFrame hp h ⋆ R))) m' := sep_cast hm' (by ac_rfl)
  have hm0 := arrSet_merge_wrap hcfg hsub defUnitArrs_nodup hnd hunw hm0'
  dsimp only [Proofs.Definition.defUnitEmpFrame] at hm0 ⊢
  exact sep_cast hm0 (by ac_rfl)

public theorem def_kitten_init_le :
    Proofs.Definition.kittenInitUnitSpec.Le Spec.Kitten.kittenInitFullSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hge, hnv, hhwm, hm, hQ⟩
  have hsub : ([.glue_used, .scratch_buf] : List ArrayFieldTag) ⊆
      Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm1
  refine ⟨h, vs.glue_used, vs.scratch_buf,
    ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    hlen .glue_used (by decide), hlen .scratch_buf (by decide),
    hb.scratch_cap_lt, hge, hnv, hhwm, sep_cast hm1 (by ac_rfl), ?_⟩
  intro gu' scr' m' hpost hm'
  let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.glue_used, .scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, vs', sep_emp]
    exact sep_cast hm' (by ac_rfl)
  exact hQ gu' scr' m' hpost.gu_len hpost.scr_len hpost.prefix_eq hpost.hwmClean hpost.inv
    hpost.sync hpost.lvl_eq hpost.nv_eq hpost.nassump_eq
    (hpost.gu_other 23 (by decide) (by decide) (by decide))
    (defUnit_merge (vs' := vs') rfl hsub (by decide) (fun a ha => by
      have hn : a ∉ ([.glue_used, .scratch_buf] : List ArrayFieldTag) :=
        of_decide_eq_true (List.mem_filter.mp ha).2
      exact (ArrVals.get_set_of_not_mem (a := .scratch_buf) (by decide) hn).trans
        (ArrVals.get_set_of_not_mem (a := .glue_used) (by decide) hn))
      hm_sub)

public theorem def_kitten_addClause_le :
    Proofs.Definition.kittenAddClauseUnitSpec.Le Spec.Kitten.kittenAddClauseFullSpec := by
  rintro ⟨hp, lp, sz, ⟨⟩⟩ m Q X
    ⟨h, P, vs, R, hb, hlen, hge, hlp, hinv, hsync, hlvl, hna, hhwm, hsz_le, hsz_lt, hxs, hent,
      hm, hQ⟩
  subst hlp
  have hsub : ([.glue_used, .scratch_buf, .tmp_lits] : List ArrayFieldTag) ⊆
      Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm1
  refine ⟨h, P, vs.glue_used, vs.scratch_buf, vs.tmp_lits,
    ArrSet h (Spec.Definition.defUnitArrs.filter
        (· ∉ [.glue_used, .scratch_buf, .tmp_lits])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    hge, hb.scratch_cap_lt, hlen .glue_used (by decide), hlen .scratch_buf (by decide),
    hinv, hsync, hlvl, hsz_le, hsz_lt, hxs, hent, hhwm, sep_cast hm1 (by ac_rfl), ?_⟩
  intro ok gu' scr' m' hpost hm'
  let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h [.glue_used, .scratch_buf, .tmp_lits] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter
          (· ∉ [.glue_used, .scratch_buf, .tmp_lits])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, vs', sep_emp]
    exact sep_cast hm' (by ac_rfl)
  exact hQ ok gu' scr' m' hpost.gu_len hpost.scr_len hpost.prefix_eq hpost.hwmClean hpost.inv
    hpost.sync hpost.lvl_zero hpost.nv_eq (hpost.nassump_eq.trans hna)
    (hpost.gu_other 23 (by decide) (by decide) (by decide))
    (defUnit_merge (vs' := vs') rfl hsub (by decide) (fun a ha => by
      have hn : a ∉ ([.glue_used, .scratch_buf, .tmp_lits] : List ArrayFieldTag) :=
        of_decide_eq_true (List.mem_filter.mp ha).2
      exact (ArrVals.get_set_of_not_mem (a := .scratch_buf) (by decide) hn).trans
        (ArrVals.get_set_of_not_mem (a := .glue_used) (by decide) hn))
      hm_sub)

public theorem def_kitten_solve_le :
    Proofs.Definition.kittenSolveUnitSpec.Le Spec.Kitten.kittenSolveFullSpec := by
  rintro ⟨hp, _tl, ⟨⟩⟩ m Q X ⟨h, P, vs, R, hb, hlen, hge, hinv, hna, hm, hQ⟩
  have hsub : ([.scratch_buf] : List ArrayFieldTag) ⊆ Spec.Definition.defUnitArrs := by decide
  have hm1 := defUnit_carve hsub (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm1
  refine ⟨P, h, vs.scratch_buf,
    ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf])) vs ⋆
      Proofs.Definition.defUnitEmpFrame hp h ⋆ R,
    ⟨hge, hb.scratch_cap_lt, hlen .scratch_buf (by decide), hinv⟩,
    sep_cast hm1 (by ac_rfl), ?_⟩
  intro r fuel' scr' m' hpost hm'
  let h' := h.set_fuel fuel'
  let vs' := vs.set .scratch_buf scr'
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' [.scratch_buf] vs' ⋆
      (ArrSet h (Spec.Definition.defUnitArrs.filter (· ∉ [.scratch_buf])) vs ⋆
        Proofs.Definition.defUnitEmpFrame hp h ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, vs', h', FullHdr.set_fuel, sep_emp]
    exact sep_cast hm' (by ac_rfl)
  refine hQ r fuel' scr' m' hpost.scr_len hpost.fuel_le hpost.prefix_eq (fun hr20 β hP => ?_)
    (defUnit_merge rfl hsub (by decide) (fun a ha =>
      ArrVals.get_set_of_not_mem (a := .scratch_buf) (by decide)
        (of_decide_eq_true (List.mem_filter.mp ha).2))
      hm_sub)
  apply hpost.unsat_ok hr20 β hP
  have hna' : (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 :=
    hpost.nassump_eq.trans hna
  have heq_nil : Spec.Kitten.kittenAssumpLits (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr') = [] := by
    unfold Spec.Kitten.kittenAssumpLits; rw [hna']; rfl
  rw [heq_nil]; simp [unitsCnf]

/-! ## 5. Probe Adapters
(`Internal`, `Congruence`, `Substitute`, `Backbone`, `Vivify`, `Sweep`, `Factor`) -/

public theorem probe_classify_le :
    (Proofs.Probe.classifySpecWith Proofs.Probe.probeEmpFrame).Le
      Spec.Internal.kissatClassifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, hsp, hm, hQ⟩
  refine ⟨h, ext, ArrSet h Spec.Probe.probeArrs vs ⋆ Spec.swpSchedRegion h ⋆
      Proofs.Probe.probeEmpFrame hp h ⋆ R, hg,
    by dsimp only [Spec.Probe.ProbeMem] at hm; exact sep_cast hm (by ac_rfl), ?_⟩
  dsimp only
  intro ext' m' hext' hm'
  have hg' : M6Geom hp ext' := by
    rw [hext']; exact ⟨hg.cfg, by simp only [Spec.Float64.wm4Write]; split <;> simp [hg.len]⟩
  exact hQ h ext' vs m' hg' rfl hb hlen rfl hsp
    (by dsimp only [Spec.Probe.ProbeMem]; exact sep_cast hm' (by ac_rfl))

private theorem probe_cw_merge {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hmem : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub)
    (hc : Spec.Dense.CoreWitnessInv F0 F_cur h' vs') :
    Spec.Dense.CoreWitnessInv F0 F_cur h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  Proofs.Probe.coreWitnessInv_congr_vals
    (Proofs.Probe.mergeArrVals_mem (hmem .values (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .level (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .reason (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail_pos (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .frame_trail (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_vec (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .arena (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_stk (by decide))) hc

private theorem probe_l0_merge {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hmem : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos,
      .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub)
    (hl0 : Spec.Dense.Level0WitnessInv F0 F_cur h' vs') :
    Spec.Dense.Level0WitnessInv F0 F_cur h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  Proofs.Probe.level0WitnessInv_congr_vals
    (Proofs.Probe.mergeArrVals_mem (hmem .values (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .level (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .reason (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .trail_pos (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_vec (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .arena (by decide)))
    (Proofs.Probe.mergeArrVals_mem (hmem .watch_stk (by decide))) hl0

private theorem probe_dense_merge {sub : List ArrayFieldTag}
    (hsub : sub ⊆ Spec.Probe.probeArrs) (hnd : sub.Nodup)
    {hp : BitVec 64} {h h' : FullHdr} (hc : h.CfgEq h')
    {ext : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R)) m') :
    (Spec.Probe.ProbeMem hp h' ext (Proofs.Probe.mergeArrVals sub vs' vs) ⋆
      Proofs.Probe.probeEmpFrame hp h' ⋆ R) m' := by
  have hm0 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ (Proofs.Probe.probeEmpFrame hp h ⋆ R))) m' :=
    sep_cast hm' (by ac_rfl)
  have hm1 := Proofs.Probe.probeMem_merge_sub sub hsub hnd hp hc hm0
  dsimp only [Proofs.Probe.probeEmpFrame] at hm1 ⊢
  exact sep_cast hm1 (by ac_rfl)

private theorem probe_m6_merge {sub : List ArrayFieldTag}
    (hsub : sub ⊆ Spec.Probe.probeArrs) (hnd : sub.Nodup)
    {hp : BitVec 64} {h h' : FullHdr} (hc : h.CfgEq h')
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R)) m') :
    (Spec.Probe.ProbeMem hp h' ext' (Proofs.Probe.mergeArrVals sub vs' vs) ⋆
      Proofs.Probe.probeEmpFrame hp h' ⋆ R) m' := by
  have hm0 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (Spec.Probe.probeArrs.filter (· ∉ sub)) vs ⋆
        Spec.swpSchedRegion h ⋆ (Proofs.Probe.probeEmpFrame hp h ⋆ R))) m' :=
    sep_cast hm' (by ac_rfl)
  have hm1 := Proofs.Probe.probeMem_merge_sub sub hsub hnd hp hc hm0
  dsimp only [Proofs.Probe.probeEmpFrame] at hm1 ⊢
  exact sep_cast hm1 (by ac_rfl)

private theorem probe_hdrBounds_of_cfg {h h' : FullHdr} (hcfg : h.CfgEq h')
    (hb : Spec.Probe.ProbeHdrBounds h) (hd : Spec.Dense.DenseHdrBounds h')
    (htl : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat)
    (hexl : h'.extend_len.toNat ≤ h'.extend_cap.toNat) : Spec.Probe.ProbeHdrBounds h' :=
  have hdcap : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hscap : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hrcap : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  ⟨hd, ⟨hdcap ▸ hb.caps.delayed_cap_lt, hscap ▸ hb.caps.scratch_cap_lt⟩,
    htl, hmcl, hxcap ▸ hb.extend_cap_lt, hrcap ▸ hb.red_cap_lt, hexl⟩

private theorem probe_hdrBounds_keep_lens {h h' : FullHdr} (hcfg : h.CfgEq h')
    (hb : Spec.Probe.ProbeHdrBounds h) (hd : Spec.Dense.DenseHdrBounds h')
    (htl : h'.tmp_len = h.tmp_len) (hmcl : h'.min_clr_len = h.min_clr_len)
    (hexl : h'.extend_len = h.extend_len) : Spec.Probe.ProbeHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  probe_hdrBounds_of_cfg hcfg hb hd (htl ▸ hmax ▸ hb.tmp_len_le)
    (hmcl ▸ hmax ▸ hb.min_clr_len_le) (hexl ▸ hxcap ▸ hb.extend_len_le)

private theorem probe_mark_unowned {sub : List ArrayFieldTag} {h h' : FullHdr} {vs vs' : ArrVals}
    (hnm : .mark ∉ sub) (hcfg : h.CfgEq h')
    (hmrk : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8) :
    ∀ v < h'.max_vars.toNat, (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8 := by
  intro v hv
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have heq : (Proofs.Probe.mergeArrVals sub vs' vs).mark = vs.mark :=
    Proofs.Probe.mergeArrVals_not_mem hnm
  rw [heq]; exact hmrk v (hmax ▸ hv)

private theorem probe_mark_owned {sub : List ArrayFieldTag} {h' : FullHdr} {vs vs' : ArrVals}
    (hm : .mark ∈ sub) (hmrk' : ∀ v < h'.max_vars.toNat, vs'.mark[v]?.getD 0#8 = 0#8) :
    ∀ v < h'.max_vars.toNat, (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8 := by
  intro v hv
  have heq : (Proofs.Probe.mergeArrVals sub vs' vs).mark = vs'.mark :=
    Proofs.Probe.mergeArrVals_mem hm
  rw [heq]; exact hmrk' v hv

private theorem probe_ll_unowned {sub : List ArrayFieldTag} {h h' : FullHdr} {vs vs' : ArrVals}
    (har_in : .arena ∈ sub) (hll_nm : .last_learned ∉ sub)
    (hrefs : ∀ r, r ∈ Spec.Dense.arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ Spec.Dense.arenaClauseRefs vs'.arena h'.arena_len.toNat)
    (hll : Spec.Dense.LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) :
    Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned := fun i hi => by
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  have hll_eq : (Proofs.Probe.mergeArrVals sub vs' vs).last_learned = vs.last_learned :=
    Proofs.Probe.mergeArrVals_not_mem hll_nm
  rw [har_eq, hll_eq]; exact (hll i hi).imp id (fun hr => hrefs _ hr)

private theorem probe_ll_owned {sub : List ArrayFieldTag} {h' : FullHdr} {vs vs' : ArrVals}
    (har_in : .arena ∈ sub) (hll_in : .last_learned ∈ sub)
    (hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned) :
    Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned := by
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  have hll_eq : (Proofs.Probe.mergeArrVals sub vs' vs).last_learned = vs'.last_learned :=
    Proofs.Probe.mergeArrVals_mem hll_in
  rwa [har_eq, hll_eq]

private theorem probe_fr_unowned {sub : List ArrayFieldTag} {h h' : FullHdr} {vs vs' : ArrVals}
    (har_in : .arena ∈ sub) (hfr_eq : h'.first_reducible = h.first_reducible)
    (hrefs : ∀ r, r ∈ Spec.Dense.arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ Spec.Dense.arenaClauseRefs vs'.arena h'.arena_len.toNat)
    (hfr : Spec.Dense.FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena) :
    Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible
      (Proofs.Probe.mergeArrVals sub vs' vs).arena := by
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  rw [Spec.Dense.FirstReducibleOk, har_eq, hfr_eq]
  exact hfr.imp id (fun hr => hrefs _ hr)

private theorem probe_fr_owned {sub : List ArrayFieldTag} {h' : FullHdr} {vs vs' : ArrVals}
    (har_in : .arena ∈ sub)
    (hfr' : Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena) :
    Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible
      (Proofs.Probe.mergeArrVals sub vs' vs).arena := by
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  rwa [Spec.Dense.FirstReducibleOk, har_eq]

private theorem probe_denseInv_build {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur' : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hlm_in : .lit_mark ∈ sub) (har_in : .arena ∈ sub) (hgu_in : .glue_used ∈ sub)
    (hcw : Spec.Dense.CoreWitnessInv F0 F_cur' h' (Proofs.Probe.mergeArrVals sub vs' vs))
    (hcl0 : h'.cur_level = 0#64) (hdnz : h'.dense_mode ≠ 0#64)
    (hmrk' : ∀ v < h'.max_vars.toNat,
      (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8)
    (hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8)
    (hnd' : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned)
    (hfr' : Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible
      (Proofs.Probe.mergeArrVals sub vs' vs).arena)
    (hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) :
    Proofs.Probe.ProbeDenseInv F0 h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  have hlm_eq : (Proofs.Probe.mergeArrVals sub vs' vs).lit_mark = vs'.lit_mark :=
    Proofs.Probe.mergeArrVals_mem hlm_in
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem har_in
  have hgu_eq : (Proofs.Probe.mergeArrVals sub vs' vs).glue_used = vs'.glue_used :=
    Proofs.Probe.mergeArrVals_mem hgu_in
  ⟨F_cur', {
    witness := hcw
    watch_ok := fun hdm => absurd hdm hdnz
    cur_level_zero := hcl0
    marks_clear := ⟨hmrk', fun l hl => by rw [hlm_eq]; exact hlm' l hl⟩
    arena_nodup := har_eq ▸ hnd'
    last_learned := hll'
    first_red_ok := hfr'
    dense_nz := hdnz
    swp_sched_len_le := by rw [hgu_eq]; exact hgu' }⟩

private theorem probe_sparseInv_build {sub : List ArrayFieldTag}
    {F0 : Std.Sat.CNF Nat} {F_cur' : List (List Nat)} {h' : FullHdr} {vs vs' : ArrVals}
    (hcw_sub : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .watch_vec, .arena, .watch_stk] : List ArrayFieldTag), a ∈ sub)
    (hlm_in : .lit_mark ∈ sub) (hgu_in : .glue_used ∈ sub)
    (hcw' : Spec.Dense.CoreWitnessInv F0 F_cur' h' vs')
    (hwat' : h'.oom = 0#64 → Spec.Dense.DenseWatchLargeOk h' vs')
    (hcl0 : h'.cur_level = 0#64) (hdm0 : h'.dense_mode = 0#64)
    (hmrk' : ∀ v < h'.max_vars.toNat,
      (Proofs.Probe.mergeArrVals sub vs' vs).mark[v]?.getD 0#8 = 0#8)
    (hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8)
    (hnd' : Spec.Dense.ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hll' : Spec.Dense.LastLearnedWf h'.arena_len.toNat
      (Proofs.Probe.mergeArrVals sub vs' vs).arena
      (Proofs.Probe.mergeArrVals sub vs' vs).last_learned)
    (hfr' : Spec.Dense.FirstReducibleOk h'.arena_len.toNat h'.first_reducible
      (Proofs.Probe.mergeArrVals sub vs' vs).arena)
    (hgu' : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) :
    Spec.Probe.ProbeSparseInv F0 h' (Proofs.Probe.mergeArrVals sub vs' vs) :=
  have hlm_eq : (Proofs.Probe.mergeArrVals sub vs' vs).lit_mark = vs'.lit_mark :=
    Proofs.Probe.mergeArrVals_mem hlm_in
  have har_eq : (Proofs.Probe.mergeArrVals sub vs' vs).arena = vs'.arena :=
    Proofs.Probe.mergeArrVals_mem (hcw_sub .arena (by decide))
  have hwv_eq : (Proofs.Probe.mergeArrVals sub vs' vs).watch_vec = vs'.watch_vec :=
    Proofs.Probe.mergeArrVals_mem (hcw_sub .watch_vec (by decide))
  have hws_eq : (Proofs.Probe.mergeArrVals sub vs' vs).watch_stk = vs'.watch_stk :=
    Proofs.Probe.mergeArrVals_mem (hcw_sub .watch_stk (by decide))
  have hgu_eq : (Proofs.Probe.mergeArrVals sub vs' vs).glue_used = vs'.glue_used :=
    Proofs.Probe.mergeArrVals_mem hgu_in
  ⟨F_cur', {
    witness := probe_cw_merge hcw_sub hcw'
    watch_ok := fun hoom' => by
      have hw1 := hwat' hoom'
      unfold Spec.Dense.DenseWatchLargeOk at hw1 ⊢
      rwa [har_eq, hwv_eq, hws_eq]
    cur_level_zero := hcl0
    marks_clear := ⟨hmrk', fun l hl => by rw [hlm_eq]; exact hlm' l hl⟩
    arena_nodup := har_eq ▸ hnd'
    last_learned := hll'
    first_red_ok := hfr'
    dense_zero := hdm0
    swp_sched_len_le := by rw [hgu_eq]; exact hgu' }⟩

public theorem probe_congruence_le :
    (Proofs.Probe.probeDenseCallSpec [i64] true Proofs.Probe.probeEmpFrame).Le
      Spec.Congruence.congDenseSpec := by
  rintro ⟨hp, _lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Congruence.congAllArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Congruence.congAllArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Congruence.congAllArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    fun a ha => hlen a (hsub ha),
    ⟨hb.dense, ⟨hb.caps.scratch_cap_lt, hb.red_cap_lt⟩, hw.witness,
      hw.arena_nodup, hw.first_red_ok, hw.cur_level_zero, hw.dense_nz⟩,
    hw.marks_clear.2, sep_cast hm1 (by ac_rfl), ?_⟩
  intro r F_cur' h' vs' m' hcfg hlen' hcore hlm' hcv hfl _harl htl hmcl hel _hdl _hd har hr
    hunsat hgu23 hm'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hdn' := probe_denseInv_build (sub := Spec.Congruence.congAllArrs)
    (by decide) (by decide) (by decide) (probe_cw_merge (by decide) hcore.witness)
    hcore.cur_level_zero hcore.dense_nonzero
    (probe_mark_unowned (by decide) hcfg hw.marks_clear.1) hlm' hcore.nodup
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => har ▸ hr) hw.last_learned)
    (probe_fr_owned (by decide) hcore.first_red_ok)
    (by rw [hgu23, hmax]; exact hw.swp_sched_len_le)
  exact hQ r h' _ m' hcfg (probe_hdrBounds_keep_lens hcfg hb hcore.bounds htl hmcl hel)
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn'
    (by rw [hcv]; exact Nat.le_refl _) (by rw [hfl]; exact Nat.le_refl _)
    hr hunsat (probe_dense_merge hsub (by decide) hcfg hm')

public theorem probe_substitute_le :
    (Proofs.Probe.probeSparseM6CallSpec [] Proofs.Probe.probeEmpFrame false).Le
      Spec.Substitute.substituteSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Substitute.substArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Substitute.substArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  refine ⟨F0, h, ext, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Substitute.substArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hg, ⟨hb.dense, hb.caps, hb.tmp_len_le, hb.min_clr_len_le, hb.extend_cap_lt, hb.extend_len_le⟩,
    fun a ha => hlen a (hsub ha),
    ⟨F_cur, ⟨hw.witness, hw.marks_clear.2, hw.arena_nodup, hw.last_learned, hw.first_red_ok,
      hw.dense_zero⟩⟩,
    (fun h => h.elim hw.watch_ok (fun hne => absurd hw.cur_level_zero hne)),
    by dsimp only [Spec.Substitute.SubstM6Mem]; exact sep_cast hm1 (by ac_rfl), ?_⟩
  intro r h' ext' vs' m' hg' _hw2a hfrm hb' hlen' ⟨F_cur', hsw'⟩ hwok' hl0' hfl' hr hunsat
    hgu23 hm'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrm.cfg
  have hsp'' : r = 1#64 → Spec.Probe.ProbeSparseInv F0 h'
      (Proofs.Probe.mergeArrVals Spec.Substitute.substArrs vs' vs) := fun hr1 =>
    probe_sparseInv_build (by decide) (by decide) (by decide) hsw'.witness (hwok' hr1)
      hl0' hsw'.dense_zero (probe_mark_unowned (by decide) hfrm.cfg hw.marks_clear.1)
      hsw'.lit_mark_zero hsw'.arena_nodup (probe_ll_owned (by decide) (by decide) hsw'.last_learned)
      (probe_fr_owned (by decide) hsw'.first_red_ok)
      (by rw [hgu23, hmax]; exact hw.swp_sched_len_le)
  dsimp only [Spec.Substitute.SubstM6Mem] at hm'
  exact hQ r h' ext' _ m' hg' hfrm.cfg
    (probe_hdrBounds_of_cfg hfrm.cfg hb hb'.dense hb'.tmp_len_le hb'.min_clr_len_le
      hb'.extend_len_le)
    (Proofs.Probe.arrLensOk_merge_sub hfrm.cfg hlen' hlen) hfl' hr hunsat hsp''
    (probe_m6_merge hsub (by decide) hfrm.cfg hm')

public theorem probe_backbone_le :
    (Proofs.Probe.probeSparseM6CallSpec [i64] Proofs.Probe.probeEmpFrame).Le
      Spec.Backbone.binaryClausesBackboneSpec := by
  rintro ⟨hp, _lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Backbone.bbTopArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Backbone.bbTopArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  refine ⟨h, F0, ext, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Backbone.bbTopArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hg, hb.dense, hb.caps, fun a ha => hlen a (hsub ha), ⟨F_cur, hw.witness⟩,
      hw.watch_ok, hw.marks_clear.1, hw.arena_nodup, hw.last_learned, hw.first_red_ok,
      hw.dense_zero⟩,
    sep_cast hm1 (by ac_rfl), ?_⟩
  rintro r h' ext' vs' m' ⟨tok, hfr, _hext, hl0, _hpr, hfl, hlm_eq, hgu_eq, hr, h20⟩ hm'
  rcases tok.witness with ⟨F_cur', hcw'⟩
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hsp'' := probe_sparseInv_build (sub := Spec.Backbone.bbTopArrs) (vs := vs)
    (by decide) (by decide) (by decide) hcw' tok.watch_ok hl0 tok.dense_zero
    (probe_mark_owned (by decide) tok.mrk_zero)
    (fun l hl => by rw [hlm_eq]; exact hw.marks_clear.2 l (hmax ▸ hl))
    tok.arena_nodup (probe_ll_owned (by decide) (by decide) tok.last_learned_wf)
    (probe_fr_owned (by decide) tok.first_red_ok)
    (by rw [hgu_eq, hmax]; exact hw.swp_sched_len_le)
  exact hQ r h' ext' _ m' tok.m6_geom hfr.cfg
    (probe_hdrBounds_keep_lens hfr.cfg hb tok.bounds hfr.tmp_len hfr.min_clr_len hfr.extend_len)
    (Proofs.Probe.arrLensOk_merge_sub hfr.cfg tok.arrs_ok hlen) hfl (Or.imp id Or.inr hr) h20
    hsp'' (probe_m6_merge hsub (by decide) hfr.cfg hm')

public theorem probe_vivify_le :
    Spec.Le (Proofs.Probe.probeSparseM6CallSpec [] Proofs.Probe.probeEmpFrame)
      Spec.Vivify.vivifySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Vivify.vivFullArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Vivify.vivFullArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  refine ⟨F0, F_cur, ext, h, vs,
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Vivify.vivFullArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    hg, hb.dense, ⟨hb.red_cap_lt, hb.caps.scratch_cap_lt, hb.caps.delayed_cap_lt⟩,
    fun a ha => hlen a (hsub ha), hw.witness, hw.arena_nodup, hw.watch_ok,
    hw.marks_clear.2, hw.marks_clear.1, hw.dense_zero, sep_cast hm1 (by ac_rfl), ?_⟩
  intro r ext' h' vs' m' hcfg hg' _hm6 hdb' hlen' ⟨F_cur', hcw'⟩ hnd' hlm' hmrk' hdm' hcl' _hpr
    hfl' htl' hmcl' hext' _har' hfr_eq hrefs' hdw' _hun hr h20 hgu23 hm'
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsp'' := probe_sparseInv_build (sub := Spec.Vivify.vivFullArrs) (vs := vs)
    (by decide) (by decide) (by decide) hcw' (hdw' hw.watch_ok) hcl' hdm'
    (probe_mark_owned (by decide) hmrk') hlm' hnd'
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => hrefs' ▸ hr) hw.last_learned)
    (probe_fr_unowned (by decide) hfr_eq (fun _ hr => hrefs' ▸ hr) hw.first_red_ok)
    (by rw [hgu23, hmax]; exact hw.swp_sched_len_le)
  exact hQ r h' ext' _ m' hg' hcfg
    (probe_hdrBounds_keep_lens hcfg hb hdb' htl' hmcl' hext')
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hfl' hr h20 hsp''
    (probe_m6_merge hsub (by decide) hcfg hm')

public theorem probe_sweep_le :
    (Proofs.Probe.probeDenseCallSpec [i64, i64] true Proofs.Probe.probeEmpFrame).Le
      Spec.Sweep.sweepDenseSpec := by
  rintro ⟨hp, _budget, _tlim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Sweep.sweepVarsArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Sweep.sweepVarsArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  refine ⟨h, F0, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Sweep.sweepVarsArrs)) vs ⋆
      Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hb.dense, hb.caps.scratch_cap_lt, hb.tmp_len_le, hb.min_clr_len_le⟩,
    ⟨F_cur, hw.witness, hw.cur_level_zero, hw.marks_clear.2, hw.arena_nodup, hw.dense_nz⟩,
    fun a ha => hlen a (hsub ha), hw.swp_sched_len_le, sep_cast hm1 (by ac_rfl), ?_⟩
  intro r h' vs' m' hfr hcv_ge hfl_le hg' ⟨F_cur', hw'⟩ hlen' hrefs hgu' hr hunsat hm'
  have hcfg : h.CfgEq h' := hfr.hdr.cfg
  have hxcap : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hdn'' := probe_denseInv_build (sub := Spec.Sweep.sweepVarsArrs)
    (by decide) (by decide) (by decide) (probe_cw_merge (by decide) hw'.witness)
    hw'.cur_level_zero hw'.dense_nz (probe_mark_unowned (by decide) hcfg hw.marks_clear.1)
    hw'.lit_marks_clear hw'.arena_nodup
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => hrefs ▸ hr) hw.last_learned)
    (probe_fr_unowned (by decide) hfr.first_reducible (fun _ hr => hrefs ▸ hr) hw.first_red_ok)
    hgu'
  rw [Spec.swpSchedRegion_cfgEq hcfg] at hm'
  exact hQ r h' _ m' hcfg
    (probe_hdrBounds_of_cfg hcfg hb hg'.dense hg'.tmp_len_le hg'.min_clr_len_le
      (hfr.hdr.extend_len ▸ hxcap ▸ hb.extend_len_le))
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn''
    (by rw [hcv_ge]; exact Nat.le_refl _) hfl_le (by simp [hr]) hunsat
    (probe_dense_merge hsub (by decide) hcfg (sep_cast hm' (by ac_rfl)))

public theorem probe_factor_le :
    (Proofs.Probe.probeDenseCallSpec [i64] false Proofs.Probe.probeEmpFrame).Le
      Spec.Factor.factorSpec := by
  rintro ⟨hp, _lim, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, _hg, hb, hlen, ⟨F_cur, hw⟩, hm, hQ⟩
  have hsub : Spec.Factor.factorAllArrs ⊆ Spec.Probe.probeArrs := by decide
  have hm1 := Proofs.Probe.probeMem_carve_sub Spec.Factor.factorAllArrs hsub
    (by decide) hp h ext vs (Proofs.Probe.probeEmpFrame hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  have hsc : h.scratch_cap.toNat < 2 * dimacsBound := by
    have := hb.caps.scratch_cap_lt; unfold dimacsBound at *; omega
  refine ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (Spec.Probe.probeArrs.filter (· ∉ Spec.Factor.factorAllArrs)) vs ⋆
      Spec.swpSchedRegion h ⋆ Proofs.Probe.probeEmpFrame hp h ⋆ R,
    ⟨hb.dense, hsc⟩, fun a ha => hlen a (hsub ha), hw.witness.toLevel0 hw.cur_level_zero,
    hw.arena_nodup, hw.marks_clear.1, hw.marks_clear.2, hw.dense_nz,
    sep_cast hm1 (by ac_rfl), ?_⟩
  intro res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
    bva' qcs' qsi' qss' asz' rsz' vs' m'
  dsimp only
  intro hfb' hlen' ⟨F_cur', hl0w'⟩ hnd' hmz' hlz' hdnz' hcv_le _hal_le har_mono _hte_le hgu23
    hres hm'
  let h' := Spec.Factor.factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl'
    qf' ql' inc' oom' bva' qcs' qsi' qss' asz' rsz'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hfl' : h'.fuel = h.fuel := by cases h; rfl
  have htmp' : h'.tmp_len = h.tmp_len := by cases h; rfl
  have hmcl' : h'.min_clr_len = h.min_clr_len := by cases h; rfl
  have hexl' : h'.extend_len = h.extend_len := by cases h; rfl
  have hmax' : h'.max_vars = h.max_vars := by cases h; rfl
  have hdn' := probe_denseInv_build (sub := Spec.Factor.factorAllArrs) (vs := vs)
    (by decide) (by decide) (by decide) (probe_l0_merge (by decide) hl0w').toCore0
    hl0w'.cur_level_zero hdnz' (probe_mark_owned (by decide) hmz') hlz' hnd'
    (probe_ll_unowned (by decide) (by decide) (fun _ hr => har_mono _ hr) hw.last_learned)
    (probe_fr_unowned (by decide) (by cases h; rfl) (fun _ hr => har_mono _ hr) hw.first_red_ok)
    (by rw [hgu23, hmax']; exact hw.swp_sched_len_le)
  exact hQ res h' _ m' hcfg
    (probe_hdrBounds_keep_lens hcfg hb hfb'.toDenseHdrBounds htmp' hmcl' hexl')
    (Proofs.Probe.arrLensOk_merge_sub hcfg hlen' hlen) hdn' hcv_le
    (by rw [hfl']; exact Nat.le_refl _) hres (fun h20 => by simp [hres] at h20)
    (probe_dense_merge hsub (by decide) hcfg hm')

end LeanQbe.T.Examples.Kissat.Proofs.Full
