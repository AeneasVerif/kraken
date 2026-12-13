/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Forward Subsumption Helpers (`Proofs.Congruence.FwdSubsumeHelpers`)

Shared separation-logic `ArrSet` carving helpers, `CongCoreState` transition lemmas, literal
marking / clause-reduction semantic invariants, and watch-flush pure helpers for
`kissat_congruence_forward_subsume`. Zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 1. `ArrSet` Carving Helpers for `congFwdSubsumeArrs` -/

public theorem fs_carve_assignUnit (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (ArrSet h assignUnitArrs vs ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs) :=
  ArrSet.carve assignUnitArrs assignUnitArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup (by decide)

public theorem fs_carve_denseProp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (ArrSet h densePropArrs vs ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs) :=
  ArrSet.carve densePropArrs densePropArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup (by decide)

public theorem fs_carve_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (ArrSet h watchPushArrs vs ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ watchPushArrs)) vs) :=
  ArrSet.carve watchPushArrs watchPushArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup (by decide)

public theorem fs_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs) [.arena]
    (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs) [.scratch_buf]
    (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_w2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs) [.work_stk2]
    (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_mchInit (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.min_clr, .flags, .repr] (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_clearLm (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.tmp_lits, .lit_mark] (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_reduce1 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) h.repr vs.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits]
    (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_reduce2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.repr vs.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.arena, .values, .repr, .lit_mark, .tmp_lits])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.arena, .values, .repr, .lit_mark, .tmp_lits]
    (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_subsumption (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.repr vs.repr ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
                .arena, .values, .repr, .lit_mark])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.tmp_lits, .work_stk2, .watch_vec, .watch_stk, .arena, .values, .repr, .lit_mark]
    (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

public theorem fs_carve_flush (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.work_stk2, .watch_vec, .watch_stk] (by decide) congFwdSubsumeArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

/-! ## 2. `CongCoreState` Transition Lemmas for `forward_subsume` -/

public theorem fs_coreState_set_arr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hna : a ∈ ([.min_clr, .tmp_lits, .lit_mark, .scratch_buf, .work_stk2] :
      List ArrayFieldTag))
    (hlen : xs.length = expectedArrLen h a) :
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 (vs.set a xs) := by
  let vs' := vs.set a xs
  have hun : ∀ b, b ≠ a → vs'.get b = vs.get b := fun b hb => ArrVals.get_set_ne vs hb xs
  have hlen' : ArrLensOk h congFwdSubsumeArrs vs' := cg_arrLensOk_set hst.arr_lens hlen
  have hne : ∀ b ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail,
      .arena, .watch_vec, .watch_stk, .repr, .glue_used] : List ArrayFieldTag), b ≠ a := by
    intro b hb he; subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hna
    rcases hna with rfl | rfl | rfl | rfl | rfl <;> revert hb <;> decide
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (hne .values (by decide))) (hun .level (hne .level (by decide)))
    (hun .reason (hne .reason (by decide))) (hun .trail (hne .trail (by decide)))
    (hun .trail_pos (hne .trail_pos (by decide)))
    (hun .frame_trail (hne .frame_trail (by decide)))
    (hun .arena (hne .arena (by decide))) (hun .watch_vec (hne .watch_vec (by decide)))
    (hun .watch_stk (hne .watch_stk (by decide)))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    change arenaClauseRefs (vs'.get .arena) h.arena_len.toNat = _
    rw [hun .arena (hne .arena (by decide))]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
    change CongReprInv F_cur (2 * h.cur_vars.toNat) (vs'.get .repr)
    rw [hun .repr (hne .repr (by decide))]; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (hne .glue_used (by decide))]
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr, hrefs', hrepr', hgu'⟩

public theorem fs_coreState_set_repr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {repr' : List (BitVec 32)} (hlen : repr'.length = 2 * h.max_vars.toNat)
    (hrepr' : CongReprInv F_cur (2 * h.cur_vars.toNat) repr') :
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 (vs.set .repr repr') := by
  let vs' := vs.set .repr repr'
  have hun : ∀ b, b ≠ .repr → vs'.get b = vs.get b := fun b hb => ArrVals.get_set_ne vs hb repr'
  have hlen' : ArrLensOk h congFwdSubsumeArrs vs' := cg_arrLensOk_set hst.arr_lens hlen
  have hcore' := cg_congDenseCore_congr hst.core rfl rfl rfl rfl rfl rfl hst.core.cur_level_zero
    rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  have hrefs' : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    change arenaClauseRefs (vs'.get .arena) h.arena_len.toNat = _
    rw [hun .arena (by decide)]; exact hst.arena_refs
  have hrep : vs'.get .repr = repr' := ArrVals.get_set_self vs .repr repr'
  change CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs'
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore', hst.hdr, hrefs', by
    change CongReprInv _ _ (vs'.get .repr); rw [hrep]; exact hrepr', hgu'⟩

public theorem fs_coreState_set_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hu : (cnfOfClauses F_cur).Unsat) (inc' : BitVec 64) :
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 (h.set_inconsistent inc') vs0 vs := by
  let h' := h.set_inconsistent inc'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' : ArrLensOk h' congFwdSubsumeArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr hst.core hhdr.cfg rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl (fun _ => hu) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩

public theorem fs_coreState_markGarb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_len : cref < vs.arena.length) (ag' : BitVec 64) :
    let h' := h.set_arena_garbage ag'
    let vs' := vs.set .arena (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32))
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' := by
  intro h' vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  obtain ⟨hrefs_mg, har_inv', hnd_fn, _, _⟩ :=
    arenaClausesInv_markGarb (by have := hst.core.bounds.arena_len_le; omega)
      hst.core.witness.arena href
  have hhdr_eq : arenaHdr vs.arena cref = vs.arena[cref]'hcr_len := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_len, Option.getD_some]
  have har'_eq : vs'.arena = vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32) := by
    dsimp only [vs']; rw [hhdr_eq]; rfl
  have hrefs_eq : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [show h'.arena_len = h.arena_len from rfl, har'_eq]; exact hrefs_mg
  have har_inv'' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl, har'_eq]
    exact har_inv'
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
    rw [show h'.arena_len = h.arena_len from rfl, har'_eq]
    exact hnd_fn hst.core.nodup
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl,
      show h'.wlen = h.wlen from rfl, show h'.dense_mode = h.dense_mode from rfl,
      show vs'.watch_vec = vs.watch_vec from rfl, show vs'.watch_stk = vs.watch_stk from rfl,
      har'_eq]
    exact modeWatchesInv_with_refs hst.core.witness.watches (fun r hr => hrefs_mg ▸ hr)
  have hlen' : ArrLensOk h' congFwdSubsumeArrs vs' := by
    have hxs_len : (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32)).length =
        expectedArrLen h .arena := by
      dsimp only [expectedArrLen]; rw [List.length_set]; exact har_len
    have h1 := cg_arrLensOk_set hst.arr_lens (a := .arena) hxs_len
    intro a ha; rw [expectedArrLen_congr_hdr hhdr.cfg a]; exact h1 a ha
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hst.core.witness.lvl_le i hi
    rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena := by
      rw [show h'.arena_len = h.arena_len from rfl, har'_eq]
      exact arenaLargeSrchOk_markGarb (by have := hst.core.bounds.arena_len_le; omega)
        hst.core.witness.arena href hst.core.witness.srch_ok
    refine { hst.core.witness with
      arena := har_inv''
      watches := hwt'
      reason_inv := fun idx hi => by
        dsimp only; intro hne
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      reason_lit_mem := fun idx hi => by
        dsimp only; intro hne _
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      srch_ok := hsrch' }
  have hb' := cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨hb', cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hnd',
      by unfold FirstReducibleOk; rw [hrefs_eq]; exact hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := hst.repr_inv
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs_eq.trans hst.arena_refs, hrepr',
    hst.glue_used23_eq⟩

public abbrev FwdArenaTail (h0 : FullHdr) (vs0 vs : ArrVals) : Prop :=
  ∀ idx, h0.arena_len.toNat ≤ idx → vs.arena[idx]? = vs0.arena[idx]?

public theorem fs_arenaTail_markGarb {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (htail : FwdArenaTail h0 vs0 vs) (hal : h.arena_len = h0.arena_len)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_len : cref < vs.arena.length) :
    FwdArenaTail h0 vs0
      (vs.set .arena (vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 0x00080000#32))) := by
  intro idx hidx
  have hwf := har.refs_wf cref href
  have hlt : cref < h0.arena_len.toNat := by rw [← hal]; omega
  change (vs.arena.set cref _)[idx]? = _
  rw [List.getElem?_set_ne (by omega)]
  exact htail idx hidx

public theorem fs_coreState_swapLits {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    {p sz a b : Nat} (href : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz : arenaClauseSize vs.arena p = sz) (ha : a < sz) (hb : b < sz)
    (hpa : p + 3 + a < vs.arena.length) (hpb : p + 3 + b < vs.arena.length) :
    let pa := p + 3 + a
    let pb := p + 3 + b
    let ar' := (vs.arena.set pa (vs.arena[pb]'hpb)).set pb (vs.arena[pa]'hpa)
    let vs' := vs.set .arena ar'
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs' ∧ FwdArenaTail h0 vs0 vs' := by
  have hwf := hst.core.witness.arena.refs_wf p href
  have har_le := hst.core.bounds.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  intro pa pb ar' vs'
  have hlen_ar' : ar'.length = vs.arena.length := by simp [ar']
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize vs.arena p ≤ i →
      ar'[i]? = vs.arena[i]? := fun i hi => by
    dsimp only [ar', pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h2 : ar'[p + 2]? = vs.arena[p + 2]? := by
    dsimp only [ar', pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hperm : (arenaClauseLits ar' p).Perm (arenaClauseLits vs.arena p) := by
    unfold arenaClauseLits
    have hsz' : arenaClauseSize ar' p = sz := by
      unfold arenaClauseSize; rw [h2]; exact hsz
    rw [hsz', hsz]
    exact swapClauseLits_perm ha hb (by omega)
  obtain ⟨har_inv', hpe⟩ := modifyClauseBody_preserves_arena (by omega) hlen_ar'
    hst.core.witness.arena href hout h2 hperm
  have hrefs_eq : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := hpe.1
  have hnd' : ArenaVarsNodup h.arena_len.toNat vs'.arena := by
    intro r hr hng
    have hr0 : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := hpe.1 ▸ hr
    have hm := hpe.2 r hr0
    have hng0 : arenaClauseGarb vs.arena r = false := by rw [← hm.2.1]; exact hng
    exact (hm.2.2.map (· / 2)).nodup_iff.mpr (hst.core.nodup r hr0 hng0)
  have hwt' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk :=
    modeWatchesInv_with_refs hst.core.witness.watches (fun r hr => hpe.1 ▸ hr)
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena := by
    intro r hr hng
    have hr0 : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := hpe.1 ▸ hr
    have hneq_hdr : ∀ k, k < 3 → ar'[r + k]? = vs.arena[r + k]? := fun k hk => by
      by_cases hrp : r = p
      · subst r; dsimp only [ar', pa, pb]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · rcases Nat.lt_or_gt_of_ne hrp with hlt | hgt
        · have hd := arenaScanRefs_disjoint hr0 href hlt
          have := (hst.core.witness.arena.refs_wf r hr0).2.2.1
          exact hout (r + k) (Or.inl (by omega))
        · have hd := arenaScanRefs_disjoint href hr0 hgt
          exact hout (r + k) (Or.inr (by omega))
    have h0 := hneq_hdr 0 (by omega)
    have h1 := hneq_hdr 1 (by omega)
    have h2' := hneq_hdr 2 (by omega)
    simp only [Nat.add_zero] at h0
    change ((ar'[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false at hng
    rw [h0] at hng
    change 2 ≤ (ar'[r + 1]?.getD 0#32).toNat ∧
      (ar'[r + 1]?.getD 0#32).toNat < (ar'[r + 2]?.getD 0#32).toNat
    rw [h1, h2']
    exact hst.core.witness.srch_ok r hr0 hng
  have hzero : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hst.core.witness.lvl_le i hi
    rw [hst.core.cur_level_zero] at this; exact Nat.le_zero.mp this
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    { hst.core.witness with
      arena := har_inv'
      watches := hwt'
      reason_inv := fun idx hi => by
        dsimp only; intro hne
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      reason_lit_mem := fun idx hi => by
        dsimp only; intro hne _
        have hnr := hst.core.witness.vals_level0_rsn_none _
          (hst.core.witness.trail_lits_lt idx hi) (hst.core.witness.trail_vals_true idx hi)
          (hzero idx hi)
        exact absurd hnr hne
      srch_ok := hsrch' }
  have hlen' : ArrLensOk h congFwdSubsumeArrs vs' :=
    cg_arrLensOk_set hst.arr_lens (a := .arena) (hlen_ar'.trans har_len)
  have hcore' : CongDenseCore F0 F_cur h vs' :=
    ⟨hst.core.bounds, hst.core.caps, hw', hnd',
      by unfold FirstReducibleOk; rw [hrefs_eq]; exact hst.core.first_red_ok,
      hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  have htail' : FwdArenaTail h0 vs0 vs' := fun idx hidx => by
    have hal : h.arena_len = h0.arena_len := hst.hdr.arena_len
    change ar'[idx]? = _
    rw [hout idx (Or.inr (by rw [← hal] at hidx; omega))]
    exact htail idx hidx
  exact ⟨⟨hlen', hcore', hst.hdr, hrefs_eq.trans hst.arena_refs, hst.repr_inv,
    hst.glue_used23_eq⟩, htail'⟩

public theorem fs_coreState_of_pushWatch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {lit w0 w1 : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hwb' : WatchHdrBounds (pushWatchHdr h wlen' wu'))
    (hlen_wp : ArrLensOk (pushWatchHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hoth : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * h.cur_vars.toNat ∧
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 2 ∧
      (∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? =
          vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)
    (hno : ok = false → lit.toNat < 2 * h.cur_vars.toNat →
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
      ∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hocc : (w0 &&& 0x80000000#32) = 0#32 ∧ w1.toNat < 0x80000000 ∧
      w1.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ 3 ≤ w0.toNat) :
    let h' := pushWatchHdr h wlen' wu'
    let vs_wp := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    let vs' := cgOverlay watchPushArrs vs_wp vs
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' := by
  intro h' vs_wp vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlen' := cgOverlay_arrLensOk hhdr.cfg hlen_wp hst.arr_lens
  have heq_wp : ∀ a ∈ watchPushArrs, vs' a = vs_wp a := fun a ha => cgOverlay_mem ha
  have hne_wp : ∀ a ∉ watchPushArrs, vs' a = vs a := fun a ha => cgOverlay_not_mem ha
  have hwv' : vs'.watch_vec = wvec' := heq_wp .watch_vec (by decide)
  have hws' : vs'.watch_stk = wstk' := heq_wp .watch_stk (by decide)
  have har' : vs'.arena = vs.arena := hne_wp .arena (by decide)
  have hmw' := cg_modeWatchesInv_of_pushWatch (h := h) (h' := h') (vs := vs) (vs' := vs')
    (ar := vs.arena) (lit := lit) (w0 := w0) (w1 := w1) (cnt := 2#32) (ok := ok)
    rfl rfl rfl hst.core.witness.watches (by rw [hwv', hws']; exact hlay')
    (by rw [hwv', hws']; exact hoth)
    (fun ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok ht
      rw [hwv', hws']
      exact ⟨h1, Or.inr rfl, h2, h3, h4, fun _ => h5⟩)
    (fun hf hl => by rw [hwv', hws']; exact hno hf hl)
    (fun _ h1 => by cases h1) (fun _ _ => ⟨hocc.1, hocc.2.1, hocc.2.2.1, fun _ => hocc.2.2.2⟩)
  have htr : vs'.trail = vs.trail := hne_wp .trail (by decide)
  have hva : vs'.values = vs.values := hne_wp .values (by decide)
  have hlv : vs'.level = vs.level := hne_wp .level (by decide)
  have hrs : vs'.reason = vs.reason := hne_wp .reason (by decide)
  have htp_e : vs'.trail_pos = vs.trail_pos := hne_wp .trail_pos (by decide)
  have hft_e : vs'.frame_trail = vs.frame_trail := hne_wp .frame_trail (by decide)
  have hrp_e : vs'.repr = vs.repr := hne_wp .repr (by decide)
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hst.core.witness.ext_sound
      inconsistent_sound := hst.core.witness.inconsistent_sound
      arena := by rw [har']; exact hst.core.witness.arena
      watches := by rw [← har'] at hmw'; exact hmw'
      cur_level_le := hst.core.witness.cur_level_le
      trail_lits_lt := by rw [htr]; exact hst.core.witness.trail_lits_lt
      trail_vars_nodup := by rw [htr]; exact hst.core.witness.trail_vars_nodup
      vals_domain := by rw [hva]; exact hst.core.witness.vals_domain
      vals_neg_iff := by rw [hva]; exact hst.core.witness.vals_neg_iff
      trail_vals_true := by rw [hva, htr]; exact hst.core.witness.trail_vals_true
      vals_pos_on_trail := by rw [hva, hlv, htr]; exact hst.core.witness.vals_pos_on_trail
      vals_lvl_le := by rw [hva, hlv]; exact hst.core.witness.vals_lvl_le
      dec_earliest := by rw [hlv, htr, hrs]; exact hst.core.witness.dec_earliest
      levels_inhabited := by rw [hlv, htr]; exact hst.core.witness.levels_inhabited
      vals_level0_sound := by rw [hva, hlv]; exact hst.core.witness.vals_level0_sound
      trail_pos_inv := by rw [htp_e, htr]; exact hst.core.witness.trail_pos_inv
      vals_level0_rsn_none := by rw [hva, hlv, hrs]; exact hst.core.witness.vals_level0_rsn_none
      frame_trail_lt := by rw [hft_e]; exact hst.core.witness.frame_trail_lt
      frame_trail_mono := by rw [hft_e]; exact hst.core.witness.frame_trail_mono
      frame_trail_before_lt := by
        rw [hft_e, hlv, htr]; exact hst.core.witness.frame_trail_before_lt
      reason_inv := by rw [htr, hrs, hlv, hva, har']; exact hst.core.witness.reason_inv
      reason_lit_mem := by rw [htr, hrs, har']; exact hst.core.witness.reason_lit_mem
      srch_ok := by rw [har']; exact hst.core.witness.srch_ok }
  have hcore'' : CongDenseCore F0 F_cur h' vs' :=
    { bounds :=
        { max_vars_lt := hwb'.max_vars_lt
          arena_cap_lt := hst.core.bounds.arena_cap_lt
          wcap_lt := hwb'.wcap_lt
          cur_vars_le := hwb'.cur_vars_le
          arena_len_le := hst.core.bounds.arena_len_le
          wlen_le := hwb'.wlen_le
          trail_end_le := hst.core.bounds.trail_end_le
          propagated_le := hst.core.bounds.propagated_le }
      caps := cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg
      witness := hw'
      nodup := by rw [har']; exact hst.core.nodup
      first_red_ok := by rw [har']; exact hst.core.first_red_ok
      cur_level_zero := hst.core.cur_level_zero
      dense_nonzero := hst.core.dense_nonzero }
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har']; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [hrp_e]; exact hst.repr_inv
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hne_wp .glue_used (by decide)]
    exact hst.glue_used23_eq
  exact ⟨hlen', hcore'', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩

public theorem fs_coreState_shrink_slice {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    {lit new_sz : Nat} (hlit : lit < 2 * h.cur_vars.toNat)
    (hle : new_sz ≤ watchSize vs.watch_vec lit)
    {wstk' : List (BitVec 32)} (hwl' : wstk'.length = h.wcap.toNat) (wu' : BitVec 64)
    (hout : ∀ idx, idx < watchOff vs.watch_vec lit ∨
      watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hslice : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' lit
      (watchOff vs.watch_vec lit) new_sz) :
    let h' := h.set_wusable wu'
    let vs' := (vs.set .watch_vec (vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz))).set
      .watch_stk wstk'
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' := by
  intro h' vs'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hcv_le := hst.core.bounds.cur_vars_le
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hwv1 : 2 * lit + 1 < vs.watch_vec.length := by rw [hwv_len]; omega
  have hsz_lt : new_sz < 2 ^ 32 := by
    have := (vs.watch_vec[2 * lit + 1]?.getD 0#32).isLt
    change (vs.watch_vec[2 * lit + 1]?.getD 0#32).toNat < 2 ^ 32 at this
    change new_sz ≤ (vs.watch_vec[2 * lit + 1]?.getD 0#32).toNat at hle; omega
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hw := hst.core.witness.watches
    unfold ModeWatchesInv at hw; simpa [hst.core.dense_nonzero] using hw
  have hlay := hdw.layout
  let wvec' := vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz)
  have hoff_eq : ∀ l, watchOff wvec' l = watchOff vs.watch_vec l := fun l => by
    unfold watchOff wvec'; rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' lit = new_sz := by
    unfold watchSize wvec'
    rw [List.getElem?_set_self hwv1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hsz_ne : ∀ l, l ≠ lit → watchSize wvec' l = watchSize vs.watch_vec l := fun l hne => by
    unfold watchSize wvec'; rw [List.getElem?_set_ne (by omega)]
  have hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl; by_cases e : l = lit
      · subst l; rw [hoff_eq, hsz_self]; have := hlay.bounds lit hlit; omega
      · rw [hoff_eq, hsz_ne l e]; exact hlay.bounds l hl
    · intro l hl hpos; by_cases e : l = lit
      · subst l; rw [hoff_eq]; rw [hsz_self] at hpos; exact hlay.pos_off lit hlit (by omega)
      · rw [hoff_eq]; rw [hsz_ne l e] at hpos; exact hlay.pos_off l hl hpos
    · intro l1 l2 h1 h2 hne hp1 hp2; rw [hoff_eq, hoff_eq]
      by_cases e1 : l1 = lit
      · subst l1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne l2 (Ne.symm hne)] at hp2 ⊢
        rcases hlay.disjoint lit l2 h1 h2 hne (by omega) hp2 with ha | hb
        · exact Or.inl (by omega)
        · exact Or.inr hb
      · rw [hsz_ne l1 e1] at hp1 ⊢
        by_cases e2 : l2 = lit
        · subst l2; rw [hsz_self] at hp2 ⊢
          rcases hlay.disjoint l1 lit h1 h2 hne hp1 (by omega) with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by omega)
        · rw [hsz_ne l2 e2] at hp2 ⊢; exact hlay.disjoint l1 l2 h1 h2 hne hp1 hp2
    · intro l hl idx hidx; rw [hoff_eq]
      by_cases e : l = lit
      · subst l; rw [hsz_self] at hidx
        have hns : ∀ {p rem}, DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
            vs.arena wstk' lit p rem → ∀ {j}, j < rem → wstk'[p + j]? ≠ some 0xFFFFFFFF#32 := by
          intro p rem hs; induction hs with
          | empty => intro j hj; omega
          | bin hp _ hne _ _ _ ih =>
            intro j hj; cases j with
            | zero =>
              intro hs; simp only [Nat.add_zero] at hs
              rw [hp] at hs; cases hs; exact hne rfl
            | succ k => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by omega)
          | occ hp1 hp2 hf _ hlt _ _ ih =>
            intro j hj; cases j with
            | zero =>
              intro hs; simp only [Nat.add_zero] at hs; rw [hp1] at hs; cases hs
              revert hf; decide
            | succ k =>
              cases k with
              | zero =>
                intro hs; rw [hp2] at hs; cases hs
                revert hlt; decide
              | succ m =>
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by omega)
        exact hns hslice hidx
      · rw [hsz_ne l e] at hidx
        have hkeep_l : wstk'[watchOff vs.watch_vec l + idx]? =
            vs.watch_stk[watchOff vs.watch_vec l + idx]? := by
          by_cases hsz0 : watchSize vs.watch_vec lit = 0
          · exact hout _ (by omega)
          · rcases hlay.disjoint l lit hl hlit e (by omega) (by omega) with ha | hb
            · exact hout _ (Or.inl (by omega))
            · exact hout _ (Or.inr (by omega))
        rw [hkeep_l]; exact hlay.no_sentinel l hl idx hidx
  have hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena wvec' wstk' := by
    refine ⟨hlay', fun l hl => ?_⟩
    by_cases e : l = lit
    · subst l; rw [hoff_eq, hsz_self]; exact hslice
    · rw [hoff_eq, hsz_ne l e]
      refine Dense.denseWatchSliceOk_relocate (fun idx hidx => ?_) (hdw.slices l hl)
      by_cases hsz0 : watchSize vs.watch_vec lit = 0
      · exact hout _ (by omega)
      · rcases hlay.disjoint l lit hl hlit e (by omega) (by omega) with ha | hb
        · exact hout _ (Or.inl (by omega))
        · exact hout _ (Or.inr (by omega))
  have hlen' : ArrLensOk h' congFwdSubsumeArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr hhdr.cfg a]
    by_cases hwv : a = .watch_vec
    · subst hwv
      change (vs'.watch_vec).length = 4 * h.max_vars.toNat
      have hweq : vs'.watch_vec = vs.watch_vec.set (2 * lit + 1) (BitVec.ofNat 32 new_sz) := rfl
      rw [hweq, List.length_set]; exact hwv_len
    · by_cases hws : a = .watch_stk
      · subst hws
        change (vs'.watch_stk).length = h.wcap.toNat
        have hseq : vs'.watch_stk = wstk' := rfl
        rw [hseq]; exact hwl'
      · change (vs' a).length = expectedArrLen h a
        rw [ArrVals.get_set_ne _ hws wstk', ArrVals.get_set_ne _ hwv wvec']
        exact hst.arr_lens a ha
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [show h'.cur_vars = h.cur_vars from rfl, show h'.arena_len = h.arena_len from rfl,
      show h'.wlen = h.wlen from rfl, show h'.dense_mode = h.dense_mode from rfl,
      show vs'.arena = vs.arena from rfl]
    unfold ModeWatchesInv
    simp only [hst.core.dense_nonzero, ↓reduceIte]
    exact hdw'
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { hst.core.witness with watches := hwt' }
  have hcore' : CongDenseCore F0 F_cur h' vs' :=
    ⟨cg_denseHdrBounds_of_same hst.core.bounds hhdr.cfg rfl rfl rfl rfl rfl,
     cg_congCapBounds_of_cfgEq hst.core.caps hhdr.cfg, hw', hst.core.nodup,
     hst.core.first_red_ok, hst.core.cur_level_zero, hst.core.dense_nonzero⟩
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := hst.repr_inv
  exact ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hst.glue_used23_eq⟩

/-! ## 3. BitVec, Mark-Invariant & Clause-Reduction Semantics Helpers -/

public theorem fs_bv8_sext32_slt0_true {x : BitVec 8}
    (h : (x.signExtend 32).slt 0#32 = true) : x.slt 0#8 = true := by
  have hi : (x.signExtend 32).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend, show min 32 8 = 8 from rfl, Int.bmod_def]
    have h1 := BitVec.le_toInt x; have h2 := @BitVec.toInt_lt 8 x
    rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl]; split <;> omega
  simpa [BitVec.slt, hi] using h

private theorem fs_bv8_sext32_sgt0_true {x : BitVec 8}
    (h : (0#32 : BitVec 32).slt (x.signExtend 32) = true) : (0#8 : BitVec 8).slt x = true := by
  have hi : (x.signExtend 32).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend, show min 32 8 = 8 from rfl, Int.bmod_def]
    have h1 := BitVec.le_toInt x; have h2 := @BitVec.toInt_lt 8 x
    rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl]; split <;> omega
  simpa [BitVec.slt, hi] using h

private theorem fs_lit_false_of_vals_slt0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hdc : CongDenseCore F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat)
    (hslt : (vs.values[l]?.getD 0#8).slt 0#8 = true) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l = false := by
  intro α hα
  have hff : vs.values[l]?.getD 0#8 = 0xFF#8 :=
    (cg_bv8_slt0_iff (hdc.witness.vals_domain l hl)).mp hslt
  have hvs := cg_congValsSound_of_core hdc.witness hdc.cur_level_zero
  exact cg_entails_neg_eval_false (hvs.false_sound l hl hff) hα

private theorem fs_litEquiv_eval {F : CNF Nat} {l1 l2 : Nat}
    (heqv : LitEquiv F l1 l2) {α : Nat → Bool} (hα : F.Sat α) :
    evalLitVal α l1 = evalLitVal α l2 :=
  litEquiv_eval hα heqv

/-- Literal-marking invariant inside clause reduction (`tmp_lits[0 ..< msz)`). -/
@[expose] public def FsMarkOk (maxv cv0 msz : Nat) (tmp : List (BitVec 32))
    (lm : List (BitVec 8)) : Prop :=
  (∀ j < msz, (tmp[j]?.getD 0#32).toNat < 2 * cv0) ∧
  (∀ l < 2 * maxv, lm[l]?.getD 0#8 = 0#8 ∨
    (∃ j < msz, (tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0))

public theorem fsMarkOk_empty {maxv cv0 : Nat} {tmp : List (BitVec 32)} {lm : List (BitVec 8)}
    (hlm : CongLitMarksClear maxv lm) : FsMarkOk maxv cv0 0 tmp lm :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun l hl => Or.inl (hlm l hl)⟩

public theorem fsMarkOk_push {maxv cv0 msz : Nat} {tmp : List (BitVec 32)}
    {lm : List (BitVec 8)} {r : BitVec 32} (hm : FsMarkOk maxv cv0 msz tmp lm)
    (hr : r.toNat < 2 * cv0) (hmsz : msz < tmp.length) :
    FsMarkOk maxv cv0 (msz + 1) (tmp.set msz r) (lm.set r.toNat 1#8) := by
  refine ⟨fun j hj => ?_, fun l hl => ?_⟩
  · by_cases hjm : j = msz
    · subst hjm; rw [List.getElem?_set_self hmsz, Option.getD_some]; exact hr
    · rw [List.getElem?_set_ne (Ne.symm hjm)]; exact hm.1 j (by omega)
  · by_cases hlr : l = r.toNat
    · subst hlr; right; refine ⟨msz, Nat.lt_succ_self _, ?_, hr⟩
      rw [List.getElem?_set_self hmsz, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hlr)]
      rcases hm.2 l hl with h0 | ⟨j, hj, hjl, hlc⟩
      · exact Or.inl h0
      · right; refine ⟨j, by omega, ?_, hlc⟩
        rw [List.getElem?_set_ne (by omega)]; exact hjl

public theorem fs_lm_clear_step {maxv cv0 msz k : Nat} {tmp : List (BitVec 32)}
    {lm : List (BitVec 8)} (hk : k < msz) (hk_lt : k < tmp.length)
    (htk_len : (tmp[k]'hk_lt).toNat < lm.length)
    (hinv : ∀ l < 2 * maxv, lm[l]?.getD 0#8 = 0#8 ∨
      (∃ j, k ≤ j ∧ j < msz ∧ (tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0)) :
    ∀ l < 2 * maxv, (lm.set (tmp[k]'hk_lt).toNat 0#8)[l]?.getD 0#8 = 0#8 ∨
      (∃ j, k + 1 ≤ j ∧ j < msz ∧ (tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0) := by
  intro l hl; by_cases hlk : l = (tmp[k]'hk_lt).toNat
  · subst hlk; left; rw [List.getElem?_set_self htk_len, Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hlk)]
    rcases hinv l hl with h0 | ⟨j, hkj, hjm, hjl, hlc⟩
    · exact Or.inl h0
    · right; have hjk : j ≠ k := fun he => by
        subst he; rw [List.getElem?_eq_getElem hk_lt, Option.getD_some] at hjl; exact hlk hjl.symm
      exact ⟨j, by omega, hjm, hjl, hlc⟩

public theorem fsMarkOk_clear_zero {maxv cv0 msz : Nat} {tmp : List (BitVec 32)}
    {lm : List (BitVec 8)} (h : FsMarkOk maxv cv0 msz tmp lm) :
    ∀ l < 2 * maxv, lm[l]?.getD 0#8 = 0#8 ∨
      (∃ j, 0 ≤ j ∧ j < msz ∧ (tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0) :=
  fun l hl =>
    (h.2 l hl).elim Or.inl fun ⟨j, hj, hjl, hlc⟩ => Or.inr ⟨j, Nat.zero_le _, hj, hjl, hlc⟩

public theorem fsMarkOk_clear_done {maxv cv0 msz : Nat} {tmp : List (BitVec 32)}
    {lm : List (BitVec 8)} (h : ∀ l < 2 * maxv, lm[l]?.getD 0#8 = 0#8 ∨
      (∃ j, msz ≤ j ∧ j < msz ∧ (tmp[j]?.getD 0#32).toNat = l ∧ l < 2 * cv0)) :
    CongLitMarksClear maxv lm := fun l hl =>
  (h l hl).elim id fun ⟨_, hj1, hj2, _⟩ => by omega

/-- Semantic clause reduction invariant up to literal index `k < sz`:
every satisfied literal in `ar[p+3 ..< p+3+k)` implies one of `tmp[0 ..< msz)` is satisfied. -/
@[expose] public def FsRedSem (F_cur : List (List Nat)) (ar tmp : List (BitVec 32))
    (p k msz : Nat) : Prop :=
  ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    ∀ j < k, evalLitVal α (ar[p + 3 + j]?.getD 0#32).toNat = true →
      ∃ q < msz, evalLitVal α (tmp[q]?.getD 0#32).toNat = true

public theorem fsRedSem_zero (F_cur : List (List Nat)) (ar tmp : List (BitVec 32)) (p : Nat) :
    FsRedSem F_cur ar tmp p 0 0 := fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)

public theorem fsRedSem_false {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {tmp : List (BitVec 32)} {p k msz : Nat}
    (hdc : CongDenseCore F0 F_cur h vs) (hsem : FsRedSem F_cur vs.arena tmp p k msz)
    (hk_arr : p + 3 + k < vs.arena.length)
    (hl_lt : (vs.arena[p + 3 + k]'hk_arr).toNat < 2 * h.cur_vars.toNat)
    (hslt : (vs.values[(vs.arena[p + 3 + k]'hk_arr).toNat]?.getD 0#8).slt 0#8 = true) :
    FsRedSem F_cur vs.arena tmp p (k + 1) msz := by
  intro α hα j hj het; by_cases hjk : j < k
  · exact hsem α hα j hjk het
  · obtain rfl : j = k := by omega
    rw [List.getElem?_eq_getElem hk_arr, Option.getD_some] at het
    have hf := fs_lit_false_of_vals_slt0 hdc hl_lt hslt α hα; rw [het] at hf; cases hf

public theorem fsRedSem_equiv {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {tmp : List (BitVec 32)} {p k msz : Nat} {r : BitVec 32}
    (hdc : CongDenseCore F0 F_cur h vs) (hsem : FsRedSem F_cur vs.arena tmp p k msz)
    (hk_arr : p + 3 + k < vs.arena.length) (hr_lt : r.toNat < 2 * h.cur_vars.toNat)
    (heqv : LitEquiv (cnfOfClauses F_cur) (vs.arena[p + 3 + k]'hk_arr).toNat r.toNat)
    (hslt : (vs.values[r.toNat]?.getD 0#8).slt 0#8 = true) :
    FsRedSem F_cur vs.arena tmp p (k + 1) msz := by
  intro α hα j hj het; by_cases hjk : j < k
  · exact hsem α hα j hjk het
  · obtain rfl : j = k := by omega
    rw [List.getElem?_eq_getElem hk_arr, Option.getD_some] at het
    have hev_r : evalLitVal α r.toNat = true := by
      have h1 := fs_litEquiv_eval heqv hα; rwa [← h1]
    have hf := fs_lit_false_of_vals_slt0 hdc hr_lt hslt α hα; rw [hev_r] at hf; cases hf

public theorem fsRedSem_mem {F_cur : List (List Nat)} {maxv cv0 p k msz : Nat}
    {ar tmp : List (BitVec 32)} {lm : List (BitVec 8)} {r : BitVec 32}
    (hsem : FsRedSem F_cur ar tmp p k msz) (hk_arr : p + 3 + k < ar.length)
    (hr_lt : r.toNat < 2 * cv0) (hcv : cv0 ≤ maxv)
    (hm : FsMarkOk maxv cv0 msz tmp lm) (hneq : lm[r.toNat]?.getD 0#8 ≠ 0#8)
    (heqv : LitEquiv (cnfOfClauses F_cur) (ar[p + 3 + k]'hk_arr).toNat r.toNat) :
    FsRedSem F_cur ar tmp p (k + 1) msz := by
  intro α hα j hj het; by_cases hjk : j < k
  · exact hsem α hα j hjk het
  · obtain rfl : j = k := by omega
    rw [List.getElem?_eq_getElem hk_arr, Option.getD_some] at het
    rcases hm.2 r.toNat (by omega) with h0 | ⟨q, hq, hqr, _⟩
    · exact absurd h0 hneq
    · refine ⟨q, hq, ?_⟩; rw [hqr, ← fs_litEquiv_eval heqv hα]; exact het

public theorem fsRedSem_push {F_cur : List (List Nat)} {p k msz : Nat}
    {ar tmp : List (BitVec 32)} {r : BitVec 32}
    (hsem : FsRedSem F_cur ar tmp p k msz) (hk_arr : p + 3 + k < ar.length)
    (hmsz_lt : msz < tmp.length)
    (heqv : LitEquiv (cnfOfClauses F_cur) (ar[p + 3 + k]'hk_arr).toNat r.toNat) :
    FsRedSem F_cur ar (tmp.set msz r) p (k + 1) (msz + 1) := by
  intro α hα j hj het; by_cases hjk : j < k
  · obtain ⟨q, hq, hqt⟩ := hsem α hα j hjk het
    refine ⟨q, by omega, ?_⟩; rw [List.getElem?_set_ne (by omega)]; exact hqt
  · obtain rfl : j = k := by omega
    rw [List.getElem?_eq_getElem hk_arr, Option.getD_some] at het
    refine ⟨msz, Nat.lt_succ_self _, ?_⟩
    rw [List.getElem?_set_self hmsz_lt, Option.getD_some, ← fs_litEquiv_eval heqv hα]; exact het

public theorem fs_msz0_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)} {p sz : Nat}
    (har_len : vs.arena.length = h.arena_cap.toNat) (hdc : CongDenseCore F0 F_cur h vs)
    (hp_ref : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p = false) (hsz : arenaClauseSize vs.arena p = sz)
    (hsem : FsRedSem F_cur vs.arena tmp p sz 0) :
    (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hα
  have hwf := hdc.witness.arena.refs_wf p hp_ref
  have hbd : p + 3 + arenaClauseSize vs.arena p ≤ vs.arena.length := by
    have := hdc.bounds.arena_len_le; omega
  have hsat := CNF.entails_clause_def.mp (hdc.witness.arena.entails p hp_ref hng) α hα
  rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_true⟩ := hsat
  rcases List.mem_iff_getElem.mp hl_mem with ⟨j, hj, hget⟩
  have hj_ar : j < arenaClauseSize vs.arena p := by rwa [arenaClauseLits_length hbd] at hj
  have hj_sz : j < sz := hsz ▸ hj_ar
  have hj_eq : (vs.arena[p + 3 + j]?.getD 0#32).toNat = l := by
    have hg := arenaClauseLits_getElem hj_ar hbd
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hg]; exact hget
  obtain ⟨_, hq, _⟩ := hsem α hα j hj_sz (hj_eq ▸ hl_true)
  exact absurd hq (Nat.not_lt_zero _)

public theorem fs_msz1_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {tmp : List (BitVec 32)} {p sz : Nat}
    (har_len : vs.arena.length = h.arena_cap.toNat) (hdc : CongDenseCore F0 F_cur h vs)
    (hp_ref : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p = false) (hsz : arenaClauseSize vs.arena p = sz)
    (hsem : FsRedSem F_cur vs.arena tmp p sz 1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmp[0]?.getD 0#32).toNat]) := by
  refine cg_entails_of_eval_mem fun α hα => ⟨(tmp[0]?.getD 0#32).toNat, by simp, ?_⟩
  have hwf := hdc.witness.arena.refs_wf p hp_ref
  have hbd : p + 3 + arenaClauseSize vs.arena p ≤ vs.arena.length := by
    have := hdc.bounds.arena_len_le; omega
  have hsat := CNF.entails_clause_def.mp (hdc.witness.arena.entails p hp_ref hng) α hα
  rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_true⟩ := hsat
  rcases List.mem_iff_getElem.mp hl_mem with ⟨j, hj, hget⟩
  have hj_ar : j < arenaClauseSize vs.arena p := by rwa [arenaClauseLits_length hbd] at hj
  have hj_sz : j < sz := hsz ▸ hj_ar
  have hj_eq : (vs.arena[p + 3 + j]?.getD 0#32).toNat = l := by
    have hg := arenaClauseLits_getElem hj_ar hbd
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hg]; exact hget
  obtain ⟨q, hq, hqt⟩ := hsem α hα j hj_sz (hj_eq ▸ hl_true)
  obtain rfl : q = 0 := by omega
  exact hqt

public theorem fs_k_lit_lt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {p : BitVec 64} {sz k : BitVec 32}
    (har_len : vs.arena.length = h.arena_cap.toNat) (hdc : CongDenseCore F0 F_cur h vs)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p.toNat = false)
    (hsz : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hk : k.toNat < sz.toNat) :
    p.toNat + 3 + k.toNat < vs.arena.length ∧
    (vs.arena[p.toNat + 3 + k.toNat]'(by
      have := hdc.witness.arena.refs_wf p.toNat hp_ref
      have := hdc.bounds.arena_len_le
      omega)).toNat < 2 * h.cur_vars.toNat := by
  have hwf := hdc.witness.arena.refs_wf p.toNat hp_ref
  have hle := hdc.bounds.arena_len_le
  have hbd : p.toNat + 3 + k.toNat < vs.arena.length := by omega
  refine ⟨hbd, ?_⟩
  have hl_mem : (vs.arena[p.toNat + 3 + k.toNat]'hbd).toNat ∈
      arenaClauseLits vs.arena p.toNat :=
    (arenaClauseLits_mem_iff (by omega)).mpr ⟨k.toNat, by omega, by
      rw [List.getElem?_eq_getElem hbd, Option.getD_some]⟩
  exact hdc.witness.arena.lits_lt p.toNat hp_ref hng _ hl_mem

public theorem fs_congPairsOk_push {P : BitVec 32 → BitVec 32 → Prop} {a : List (BitVec 32)}
    {n : Nat} {key cr : BitVec 32} (hok : CongPairsOk P a n) (hbd : 2 * n + 1 < a.length)
    (hp : P key cr) : CongPairsOk P ((a.set (2 * n) key).set (2 * n + 1) cr) (n + 1) := by
  intro i hi; by_cases hin : i = n
  · subst hin; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
      List.getElem?_set_self (by simp; omega), Option.getD_some, Option.getD_some]; exact hp
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hok i (by omega)

public theorem fs_w0_pack_props (c_red : Bool) (msz : BitVec 32) :
    let w0 := 0x20000000#32 ||| (if c_red then 0x40000000#32 else 0#32) |||
      (msz &&& 0x1FFFFFFF#32)
    (w0 &&& 0x80000000#32) = 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧ 3 ≤ w0.toNat := by
  intro w0
  have h1 : (msz &&& 0x1FFFFFFF#32).toNat < 2 ^ 29 := by
    rw [BitVec.toNat_and, show (0x1FFFFFFF#32 : BitVec 32).toNat = 2 ^ 29 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hmsb : (w0 &&& 0x80000000#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    simp only [BitVec.toNat_and, Nat.testBit_and,
      show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
      Nat.testBit_two_pow, BitVec.toNat_zero, Nat.zero_testBit]
    by_cases h31 : i = 31
    · subst h31; dsimp only [w0]
      rw [BitVec.toNat_or, BitVec.toNat_or, Nat.testBit_or, Nat.testBit_or]
      have ht : (msz &&& 0x1FFFFFFF#32).toNat.testBit 31 = false :=
        Nat.testBit_lt_two_pow (by omega)
      rw [ht]; cases c_red <;> decide
    · simp [Ne.symm h31]
  have hne : w0 ≠ 0xFFFFFFFF#32 := fun h => by rw [h] at hmsb; revert hmsb; decide
  have hge3 : 3 ≤ w0.toNat := by
    dsimp only [w0]; rw [BitVec.toNat_or, BitVec.toNat_or]
    exact Nat.le_trans (by decide : 3 ≤ (0x20000000#32 : BitVec 32).toNat)
      (Nat.le_trans Nat.left_le_or Nat.left_le_or)
  exact ⟨hmsb, hne, hge3⟩

public theorem fs_flush_bin_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {wstk1 : List (BitVec 32)} {lit wp wq wend : Nat} {w0 : BitVec 32}
    (hwl : wstk1.length = h.wcap.toNat) (hoff_wq : watchOff vs.watch_vec lit ≤ wq)
    (hwq_wp : wq ≤ wp) (hwp_end : wp < wend) (hend_le : wend ≤ h.wcap.toNat)
    (hkeep : ∀ idx, idx < watchOff vs.watch_vec lit ∨ wp ≤ idx →
      wstk1[idx]? = vs.watch_stk[idx]?)
    (hsl_rem : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      vs.watch_stk lit wp (wend - wp))
    (hsl_pre : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      wstk1 lit (watchOff vs.watch_vec lit) (wq - watchOff vs.watch_vec lit))
    (hw0_eq : wstk1[wp]? = some w0) (hmsb : (w0 &&& 0x80000000#32) ≠ 0#32) :
    let wstk2 := wstk1.set wq w0
    wstk2.length = h.wcap.toNat ∧
    (∀ idx, idx < watchOff vs.watch_vec lit ∨ wp + 1 ≤ idx →
      wstk2[idx]? = vs.watch_stk[idx]?) ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      vs.watch_stk lit (wp + 1) (wend - (wp + 1)) ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      wstk2 lit (watchOff vs.watch_vec lit) (wq + 1 - watchOff vs.watch_vec lit) := by
  intro wstk2
  have hw0_s : vs.watch_stk[wp]? = some w0 := by
    rw [← hw0_eq]; exact (hkeep wp (Or.inr (Nat.le_refl _))).symm
  obtain ⟨_, hlt, hent, hrest⟩ := denseSlice_step_bin hsl_rem (by omega) hw0_s hmsb
  have hne : w0 ≠ 0xFFFFFFFF#32 := by
    generalize hrem : wend - wp = rem at hsl_rem
    cases hsl_rem with
    | empty => omega
    | bin hp _ hne _ _ _ => rw [hw0_s] at hp; cases hp; exact hne
    | occ hp _ hocc => rw [hw0_s] at hp; cases hp; exact absurd hocc hmsb
  have hkeep' : ∀ idx, idx < watchOff vs.watch_vec lit ∨ wp + 1 ≤ idx →
      wstk2[idx]? = vs.watch_stk[idx]? := fun idx hidx => by
    dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega)]; exact hkeep idx (by omega)
  have hwq_lt : wq < wstk1.length := by omega
  have hsl_pre' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      wstk2 lit (watchOff vs.watch_vec lit) ((wq - watchOff vs.watch_vec lit) + 1) := by
    have hrel := Dense.denseWatchSliceOk_relocate (wstk' := wstk2) (p' := watchOff vs.watch_vec lit)
      (fun idx hidx => by dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega)]) hsl_pre
    have hpos : wstk2[watchOff vs.watch_vec lit + (wq - watchOff vs.watch_vec lit)]? = some w0 := by
      dsimp only [wstk2]
      rw [show watchOff vs.watch_vec lit + (wq - watchOff vs.watch_vec lit) = wq by omega]
      rw [List.getElem?_set_self hwq_lt]
    generalize hrem0 : wq - watchOff vs.watch_vec lit = rem0 at hrel hpos
    have hgen : ∀ p0 rem1,
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk2 lit p0 rem1 →
        wstk2[p0 + rem1]? = some w0 →
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
          wstk2 lit p0 (rem1 + 1) := by
      intro p0 rem1 h0
      induction h0 with
      | empty => intro hp0; exact .bin (by simpa using hp0) hmsb hne hlt hent .empty
      | bin hp hf hn hl he _ ih =>
        intro hp0
        refine .bin hp hf hn hl he (ih ?_)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp0
      | occ hp1 hp2 hf h3 hl href _ ih =>
        intro hp0
        refine .occ hp1 hp2 hf h3 hl href (ih ?_)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp0
    exact hgen _ _ hrel hpos
  rw [show wq + 1 - watchOff vs.watch_vec lit = (wq - watchOff vs.watch_vec lit) + 1 by omega]
  exact ⟨by simp [wstk2, hwl], hkeep', hrest, hsl_pre'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
