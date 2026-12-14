/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Second-Half Callee Bridges & Resolvent Helpers for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarResHelpers`)

Zero `public section`, zero `Src.*` imports, zero `Proof.*` imports.
Provides `ElimVarInv` bridges for `find_gates_dir`, `generate_resolvent_pair_lit`,
`elim_heap_push`, `assign_at_level`, `defrag_vectors`, `bve_commit_resolvents`,
plus `ResBufOk` write / unit-unsat helpers.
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib

c0_arr_set_lens!

/-! ## 1. Carve Tags -/

@[expose] public def evScrArrs : List ArrayFieldTag := [.scratch_buf]
@[expose] public def evTmpValArrs : List ArrayFieldTag := [.tmp_lits, .values]
@[expose] public def evResWrArrs : List ArrayFieldTag := [.scratch_buf, .tmp_lits, .watch_vec]

public theorem evScrArrs_sub : evScrArrs ⊆ elimVarArrs := by decide
public theorem evScrArrs_nodup : evScrArrs.Nodup := by decide
public theorem evTmpValArrs_sub : evTmpValArrs ⊆ elimVarArrs := by decide
public theorem evTmpValArrs_nodup : evTmpValArrs.Nodup := by decide

/-! ## 2. Scratch / Value Carving & Unsat Helpers -/

public theorem elimVar_carve_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have _ := hs.mem; framecalc

public theorem elimVar_carve_val {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ ([.values] : List ArrayFieldTag))) vs ⋆
        (F hp h ⋆ R)))) m := by
  have _ := hs.mem; framecalc

public theorem elimVar_carve_tmp_val {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array (t := i8) h.values vs.values ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evTmpValArrs)) vs ⋆ (F hp h ⋆ R))))) m := by
  have _ := hs.mem; framecalc

public theorem elimVar_carve_res_wr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evResWrArrs)) vs ⋆ (F hp h ⋆ R)))))) m := by
  have _ := hs.mem; framecalc

public theorem elimVar_update_scr_res {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hlen : scr'.length = h.scratch_cap.toNat)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evResWrArrs)) vs ⋆ (F hp h ⋆ R)))))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .scratch_buf scr' hlen,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23,
   by rw [ArrSet.carve evResWrArrs (by decide) (by decide) (by decide)]
      simp only [evResWrArrs, ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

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

/-! ## 3. Gate-Finding Callee Bridge (`find_gates_dir`) -/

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
      rcases Nat.lt_or_gt_of_ne (by omega : j ≠ r) with hlt | hgt
      · omega
      · have := arenaScanRefs_disjoint hr hjr hgt; omega
  have hhbits : ∀ r ∈ arenaClauseRefs ar al,
      (ar'[r]?.getD 0#32 &&& 0x00800000#32) = (ar[r]?.getD 0#32 &&& 0x00800000#32) := by
    intro r hr
    rcases hgarb.2 r (by have := (ha.refs_wf r hr).1; omega) with heq | ⟨_, heq⟩
    · rw [heq]
    · rw [heq, Option.getD_some]; exact (bv32_or_garb_bits (ar[r]?.getD 0#32)).2.2
  have hnxt : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    have h1 : ¬ (r + 3 > al) := by omega
    have h2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > al) := by
      unfold arenaClauseSize at hwf; omega
    unfold arenaNextOff
    simp only [h1, ↓reduceIte, hmid r hr (r + 2) (by omega) (by omega), h2, hhbits r hr]
    split
    · rename_i hshrk
      refine arenaSkipShrk_congr fun i hi1 hi2 => hmid r hr i (by omega) ?_
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2, hshrk, ne_eq, not_false_eq_true]; exact hi2
    · rfl
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al := arenaClauseRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs ar al, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr; have hwf := ha.refs_wf r hr; have hnxt_le := hwf.2.2.2.1
    unfold arenaClauseSize; rw [hmid r hr (r + 2) (by omega) (by omega)]
  have hng_inv : ∀ r ∈ arenaClauseRefs ar al, arenaClauseGarb ar' r = false →
      ar'[r]? = ar[r]? ∧ arenaClauseGarb ar r = false ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr hng
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    have hr_eq : ar'[r]? = ar[r]? := by
      rcases hgarb.2 r (by omega) with heq | ⟨_, heq⟩
      · exact heq
      · exfalso
        have hne := bne_iff_ne.mpr (bv32_or_garb_bits (ar[r]?.getD 0#32)).1
        unfold arenaClauseGarb arenaHdr at hng
        rw [heq, Option.getD_some, hne] at hng; cases hng
    have hng0 : arenaClauseGarb ar r = false := by
      unfold arenaClauseGarb arenaHdr at hng ⊢; rwa [hr_eq] at hng
    have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by have := hwf.2.2.1; omega
    have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq r hr, har_len]; exact hbd1
    exact ⟨hr_eq, hng0, arenaClauseLits_eq_of_hold hbd1 hbd2 (hsz_eq r hr) fun j hj =>
      hmid r hr (r + 3 + j) (by omega) (by have := hwf.2.2.1; omega)⟩
  have ha' : ArenaClausesInv F_cur cv al ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; rw [hnxt r hr, hsz_eq r hr]; exact ha.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      have hwf := ha.refs_wf r hr
      have hnxt_le := hwf.2.2.2.1
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢; simpa [hhbits r hr] using hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      have hget_r : ar[r]? = some (arenaHdr ar r) := by
        unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      obtain ⟨t0, ht0_lo, ht0_lt, _, ht0_sent⟩ := arenaNextOff_hits_sentinel hwf.1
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
    intro r hr hng; rw [hrefs] at hr
    have hwf := ha.refs_wf r hr
    have hnxt_le := hwf.2.2.2.1
    have hr_eq : ar'[r]? = ar[r]? := by
      rcases hgarb.2 r (by omega) with heq | ⟨_, heq⟩
      · exact heq
      · exfalso
        have hne := bne_iff_ne.mpr (bv32_or_garb_bits (ar[r]?.getD 0#32)).1
        rw [heq, Option.getD_some, hne] at hng; cases hng
    rw [hmid r hr (r + 1) (by omega) (by omega), hmid r hr (r + 2) (by omega) (by omega)]
    exact hsrch r hr (by rwa [hr_eq] at hng)
  refine ⟨hrefs, ha', hsrch', fun hnd r hr hng => ?_, fun wvec wstk wlen hdw => ?_⟩
  · rw [hrefs] at hr; obtain ⟨_, hng0, hlits⟩ := hng_inv r hr hng
    rw [hlits]; exact hnd r hr hng0
  · refine ⟨hdw.layout, fun l hl => ?_⟩
    have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
      rw [CNF.entails_def]; exact fun _ hc => hc
    exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun r hr => by rw [hrefs]; exact hr)
      (fun _ _ => rfl) (hdw.slices l hl)

private theorem m8_get_eq {vs1 vs2 vs : ArrVals} {a : ArrayFieldTag}
    (heq : a ∈ defGatesM8Arrs → vs1 a = vs2 a) :
    (evMergeArrVals defGatesM8Arrs vs1 vs) a = (evMergeArrVals defGatesM8Arrs vs2 vs) a := by
  by_cases hm : a ∈ defGatesM8Arrs
  · rw [evMergeArrVals_mem hm, evMergeArrVals_mem hm, heq hm]
  · rw [evMergeArrVals_not_mem hm, evMergeArrVals_not_mem hm]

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
    have hU : ∀ a, (evMergeArrVals defGatesM8Arrs vs vs) a = vs a := fun a => by
      by_cases hm : a ∈ defGatesM8Arrs
      · exact evMergeArrVals_mem hm
      · exact evMergeArrVals_not_mem hm
    have hU_lm : (evMergeArrVals defGatesM8Arrs vs vs).lit_mark = vs.lit_mark := hU .lit_mark
    have hU_ar : (evMergeArrVals defGatesM8Arrs vs vs).arena = vs.arena := hU .arena
    have hU_gu : (evMergeArrVals defGatesM8Arrs vs vs).glue_used = vs.glue_used := hU .glue_used
    exact ⟨ElimVarFrame.refl hcap.extend_len_le hcap.tmp_len_le hl0, hb,
      fun a ha => by rw [hU a]; exact hlens a ha,
      coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
        (hU .values) (hU .level) (hU .reason) (hU .trail) (hU .trail_pos)
        (hU .frame_trail) (hU .arena) (hU .watch_vec) (hU .watch_stk),
      hU_lm ▸ hlm, hU_ar ▸ hnd, by rw [hU_ar], rfl, rfl, rfl, congrArg (·[23]?) hU_gu⟩
  | tail _ hstep ih =>
    cases hp2
    rename_i stMid _
    rcases stMid with ⟨hm, vsm⟩
    let vsmU := evMergeArrVals defGatesM8Arrs vsm vs
    obtain ⟨hfr1, hb1, hlens1, hw1, hlm1, hnd1, hrefs1, hal1, hcv1, hsc1, hgu1⟩ := ih rfl
    have hec1 : hm.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr1.cfg
    have hcap1 : ElimCapBounds hm :=
      ⟨by rw [hsc1]; exact hcap.scratch_cap_lt, by rw [hec1]; exact hcap.extend_cap_lt,
       hfr1.extend_len_le, hfr1.tmp_len_le⟩
    cases hstep with
    | unit hustep =>
      cases hustep with
      | @assignL0 _ _ lit fl' qp' qn' qs' hp' ps' sc' ph'
          unass' unfl' qsi' qss' qf' ql' hl' hlit hun hent hfl hqp hqn hqs hhp hps hsc hph =>
        let h2 :=
          (((((((hm.set_trail_end (hm.trail_end + 1#64)).set_unassigned unass').set_unflushed
            unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
            ql').set_heap_len hl'
        let vsA : ArrVals :=
          { vsm with
            values := (vsm.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := fl', level := vsm.level.set (lit.toNat / 2) 0#32
            reason := vsm.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
            trail := vsm.trail.set hm.trail_end.toNat lit
            trail_pos := vsm.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 hm.trail_end.toNat)
            phases := ph'
            q_prev := qp', q_next := qn', q_stamp := qs', heap := hp', pos := ps', score := sc' }
        let vsU := evMergeArrVals defGatesM8Arrs vsA vs
        have hcfg2 : hm.CfgEq h2 := rfl
        have hvU_eq : vsmU.values = vsm.values := evMergeArrVals_mem (a := .values) (by decide)
        have hl0w := hw1.toLevel0 hfr1.cur_level_zero
        have hl0' := level0WitnessInv_assignLvl0 hb1 (arrLensOk_subset (by decide) hlens1)
          hl0w hlit (hvU_eq.symm ▸ hun) hent hfl hph unass' unfl'
        have hw_dp := hl0'.2.2.toCore0
        have hfr2 : ElimVarFrame hm h2 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le,
           Nat.le_refl _, rfl, hfr1.cur_level_zero, rfl⟩
        have hb2 : DenseHdrBounds h2 :=
          ⟨hl0'.1.max_vars_lt, hl0'.1.arena_cap_lt, hl0'.1.wcap_lt, hl0'.1.cur_vars_le,
           hl0'.1.arena_len_le, hl0'.1.wlen_le, hl0'.1.trail_end_le, hl0'.1.propagated_le⟩
        have hlens2 : ArrLensOk h2 elimVarArrs vsU := fun a ha => by
          rw [expectedArrLen_congr_hdr hcfg2]
          have ha0 := hlens1 a ha
          by_cases hgm : a ∈ defGatesM8Arrs
          · rw [evMergeArrVals_mem hgm]
            rw [evMergeArrVals_mem hgm] at ha0
            cases a <;> dsimp only [vsA, ArrVals.coe_eq_get, ArrVals.get, ArrayFieldTag.elemTy,
              Val] at ha0 ⊢ <;>
              (first
                | exact ha0
                | (rw [List.length_set, List.length_set]; exact ha0)
                | (rw [List.length_set]; exact ha0)
                | exact hfl | exact hph | exact hqp | exact hqn | exact hqs
                | exact hhp | exact hps | exact hsc)
          · rw [evMergeArrVals_not_mem hgm]; rw [evMergeArrVals_not_mem hgm] at ha0; exact ha0
        have harU : vsU.arena = vsmU.arena := m8_get_eq (a := .arena) (fun _ => rfl)
        have hlmU : vsU.lit_mark = vsmU.lit_mark := m8_get_eq (a := .lit_mark) (fun _ => rfl)
        have hguU : vsU.glue_used = vsmU.glue_used := m8_get_eq (a := .glue_used) (fun _ => rfl)
        have hlvM : vsmU.level = vsm.level := evMergeArrVals_mem (a := .level) (by decide)
        have hrsM : vsmU.reason = vsm.reason := evMergeArrVals_mem (a := .reason) (by decide)
        have htrM : vsmU.trail = vsm.trail := evMergeArrVals_mem (a := .trail) (by decide)
        have htpM : vsmU.trail_pos = vsm.trail_pos :=
          evMergeArrVals_mem (a := .trail_pos) (by decide)
        have hvaU : vsU.values = (vsmU.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8 := by
          have h1 : vsU.values = vsA.values := evMergeArrVals_mem (a := .values) (by decide)
          rw [h1]; dsimp only [vsA]; rw [hvU_eq]
        have hlvU : vsU.level = vsmU.level.set (lit.toNat / 2) 0#32 := by
          have h1 : vsU.level = vsA.level := evMergeArrVals_mem (a := .level) (by decide)
          rw [h1]; dsimp only [vsA]; rw [hlvM]
        have hrsU : vsU.reason = vsmU.reason.set (lit.toNat / 2) 0xFFFFFFFF#32 := by
          have h1 : vsU.reason = vsA.reason := evMergeArrVals_mem (a := .reason) (by decide)
          rw [h1]; dsimp only [vsA]; rw [hrsM]
        have htrU : vsU.trail = vsmU.trail.set hm.trail_end.toNat lit := by
          have h1 : vsU.trail = vsA.trail := evMergeArrVals_mem (a := .trail) (by decide)
          rw [h1]; dsimp only [vsA]; rw [htrM]
        have htpU : vsU.trail_pos =
            vsmU.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 hm.trail_end.toNat) := by
          have h1 : vsU.trail_pos = vsA.trail_pos :=
            evMergeArrVals_mem (a := .trail_pos) (by decide)
          rw [h1]; dsimp only [vsA]; rw [htpM]
        exact ⟨hfr1.trans hfr2, hb2, hlens2,
          coreWitnessInv_congr hw_dp rfl rfl rfl rfl rfl rfl hw_dp.inconsistent_sound
            hvaU hlvU hrsU htrU htpU (m8_get_eq (a := .frame_trail) (fun _ => rfl))
            harU (m8_get_eq (a := .watch_vec) (fun _ => rfl))
            (m8_get_eq (a := .watch_stk) (fun _ => rfl)),
          hlmU ▸ hlm1, harU ▸ hnd1, by rw [harU]; exact hrefs1, hal1, hcv1, hsc1,
          by rw [hguU]; exact hgu1⟩
      | @setInconsistent _ _ lit hlit hfalse hent =>
        let h2 := hm.set_inconsistent 1#64
        have hvU_eq : vsmU.values = vs'.values := evMergeArrVals_mem (a := .values) (by decide)
        have huns : (cnfOfClauses F_cur).Unsat :=
          dense_unsat_of_lit_neg hent
            (dense_vals_false_entails (hw1.toLevel0 hfr1.cur_level_zero) hlit
              (hvU_eq.symm ▸ hfalse))
        have hfr2 : ElimVarFrame hm h2 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le,
           Nat.le_refl _, rfl, hfr1.cur_level_zero, rfl⟩
        exact ⟨hfr1.trans hfr2, denseHdrBounds_set_inconsistent hb1 1#64,
          hlens1, coreWitnessInv_congr hw1 rfl rfl rfl rfl rfl rfl (fun _ => huns)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          hlm1, hnd1, hrefs1, hal1, hcv1, hsc1, hgu1⟩
      | @workScr _ _ fuel' tmp' wsort' tmk' gu' scr' hfuel htmp hwsort htmk hgu hscr hgu23 =>
        let h2 := hm.set_fuel fuel'
        let vsW : ArrVals :=
          { vsm with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                     glue_used := gu', scratch_buf := scr' }
        let vsU := evMergeArrVals defGatesM8Arrs vsW vs
        have hfr2 : ElimVarFrame hm h2 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le, hfuel, rfl,
           hfr1.cur_level_zero, rfl⟩
        have hlens2 : ArrLensOk h2 elimVarArrs vsU := fun a ha => by
          have ha0 := hlens1 a ha
          by_cases hgm : a ∈ defGatesM8Arrs
          · rw [evMergeArrVals_mem hgm]; rw [evMergeArrVals_mem hgm] at ha0
            cases a <;> dsimp only [vsW, ArrVals.coe_eq_get, ArrVals.get] at ha0 ⊢ <;>
              (first
                | exact ha0 | exact htmp | exact hwsort | exact htmk | exact hgu | exact hscr)
          · rw [evMergeArrVals_not_mem hgm]; rw [evMergeArrVals_not_mem hgm] at ha0; exact ha0
        have harU : vsU.arena = vsmU.arena := m8_get_eq (a := .arena) (fun _ => rfl)
        have hlmU : vsU.lit_mark = vsmU.lit_mark := m8_get_eq (a := .lit_mark) (fun _ => rfl)
        have hguU23 : vsU.glue_used[23]? = vs.glue_used[23]? := by
          have h1 : vsU.glue_used = gu' := evMergeArrVals_mem (a := .glue_used) (by decide)
          have h2eq : vsmU.glue_used = vsm.glue_used :=
            evMergeArrVals_mem (a := .glue_used) (by decide)
          rw [h1, hgu23, ← h2eq]; exact hgu1
        exact ⟨hfr1.trans hfr2, { hb1 with max_vars_lt := hb1.max_vars_lt }, hlens2,
          coreWitnessInv_congr hw1 rfl rfl rfl rfl rfl rfl hw1.inconsistent_sound
            (m8_get_eq (a := .values) (fun _ => rfl)) (m8_get_eq (a := .level) (fun _ => rfl))
            (m8_get_eq (a := .reason) (fun _ => rfl)) (m8_get_eq (a := .trail) (fun _ => rfl))
            (m8_get_eq (a := .trail_pos) (fun _ => rfl))
            (m8_get_eq (a := .frame_trail) (fun _ => rfl)) harU
            (m8_get_eq (a := .watch_vec) (fun _ => rfl))
            (m8_get_eq (a := .watch_stk) (fun _ => rfl)),
          hlmU ▸ hlm1, harU ▸ hnd1, by rw [harU]; exact hrefs1, hal1, hcv1, hsc1, hguU23⟩
      | @litMarkScr _ _ lm' scr' _ hlm_len hlm_clr hscr =>
        let vsL : ArrVals := { vsm with lit_mark := lm', scratch_buf := scr' }
        let vsU := evMergeArrVals defGatesM8Arrs vsL vs
        have hlens2 : ArrLensOk h' elimVarArrs vsU := fun a ha => by
          have ha0 := hlens1 a ha
          by_cases hgm : a ∈ defGatesM8Arrs
          · rw [evMergeArrVals_mem hgm]; rw [evMergeArrVals_mem hgm] at ha0
            cases a <;> dsimp only [vsL, ArrVals.coe_eq_get, ArrVals.get] at ha0 ⊢ <;>
              (first | exact ha0 | exact hlm_len | exact hscr)
          · rw [evMergeArrVals_not_mem hgm]; rw [evMergeArrVals_not_mem hgm] at ha0; exact ha0
        have harU : vsU.arena = vsmU.arena := m8_get_eq (a := .arena) (fun _ => rfl)
        have hguU : vsU.glue_used = vsmU.glue_used := m8_get_eq (a := .glue_used) (fun _ => rfl)
        have hlm2 : LitMarksClear h'.max_vars.toNat vsU.lit_mark := fun l hl => by
          have h1 : vsU.lit_mark = lm' := evMergeArrVals_mem (a := .lit_mark) (by decide)
          rw [h1]; exact hlm_clr l (by rw [hlm_len]; exact hl)
        exact ⟨hfr1, hb1, hlens2,
          coreWitnessInv_congr hw1 rfl rfl rfl rfl rfl rfl hw1.inconsistent_sound
            (m8_get_eq (a := .values) (fun _ => rfl)) (m8_get_eq (a := .level) (fun _ => rfl))
            (m8_get_eq (a := .reason) (fun _ => rfl)) (m8_get_eq (a := .trail) (fun _ => rfl))
            (m8_get_eq (a := .trail_pos) (fun _ => rfl))
            (m8_get_eq (a := .frame_trail) (fun _ => rfl)) harU
            (m8_get_eq (a := .watch_vec) (fun _ => rfl))
            (m8_get_eq (a := .watch_stk) (fun _ => rfl)),
          hlm2, harU ▸ hnd1, by rw [harU]; exact hrefs1, hal1, hcv1, hsc1, hguU ▸ hgu1⟩
    | bveElim hhdr hval hlvl hrsn htrl htpos hph htmp hws htmk hgu hwvec hwstk hqs hsc
        hqp hqn hhp hps hlml hlmc hflrel hgarb hws1 hss hscrlen _hp _hn _hhi =>
      rcases hhdr with ⟨ag', ni', nr', rfl⟩
      let h2 := (((hm.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr')
      let vsU := evMergeArrVals defGatesM8Arrs vs' vs
      have hcfg2 : hm.CfgEq h2 := rfl
      have hlens2 : ArrLensOk h2 elimVarArrs vsU := fun a ha => by
        have ha0 := hlens1 a ha
        rw [expectedArrLen_congr_hdr hcfg2]
        by_cases hgm : a ∈ defGatesM8Arrs
        · rw [evMergeArrVals_mem hgm]; rw [evMergeArrVals_mem hgm] at ha0
          cases a <;> dsimp only [ArrVals.coe_eq_get, ArrVals.get, ArrayFieldTag.elemTy, Val]
              at ha0 ⊢ <;>
            (first
              | exact ha0 | (rw [hval]; exact ha0) | (rw [hlvl]; exact ha0)
              | (rw [hrsn]; exact ha0) | (rw [htrl]; exact ha0) | (rw [htpos]; exact ha0)
              | (rw [hph]; exact ha0) | (rw [htmp]; exact ha0) | (rw [hws]; exact ha0)
              | (rw [htmk]; exact ha0) | (rw [hgu]; exact ha0) | (rw [hwvec]; exact ha0)
              | (rw [hwstk]; exact ha0) | (rw [hqs]; exact ha0) | (rw [hsc]; exact ha0)
              | (rw [hqp]; exact ha0) | (rw [hqn]; exact ha0) | (rw [hhp]; exact ha0)
              | (rw [hps]; exact ha0) | (rw [hlml]; exact ha0) | (rw [hflrel.1]; exact ha0)
              | (rw [hgarb.1]; exact ha0) | exact hws1 | exact hss | (rw [hscrlen]; exact ha0)
              | exact absurd hgm (by decide))
        · rw [evMergeArrVals_not_mem hgm]; rw [evMergeArrVals_not_mem hgm] at ha0; exact ha0
      have har1_len : vsmU.arena.length = hm.arena_cap.toNat := hlens1 .arena (by decide)
      have hal1_le : hm.arena_len.toNat ≤ vsmU.arena.length := by
        have := hb1.arena_len_le; omega
      have hm_dm : hm.dense_mode ≠ 0#64 := hfr1.dense_mode.symm ▸ hdm
      have hmw1 : DenseWatchesInv F_cur hm.cur_vars.toNat hm.arena_len.toNat hm.wlen.toNat
          vsmU.arena vsmU.watch_vec vsmU.watch_stk := by
        have hm0 := hw1.watches; unfold ModeWatchesInv at hm0
        rwa [ite_eq_right_iff.mpr (fun hd => absurd hd hm_dm)] at hm0
      have harU_eq : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
      have harM_eq : vsmU.arena = vsm.arena := evMergeArrVals_mem (a := .arena) (by decide)
      have hgarbU : GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
          vsmU.arena vsU.arena := by rw [harU_eq, harM_eq]; exact hgarb
      obtain ⟨hrefs2, ha2, hsrch2, hnd2, hdw2⟩ :=
        gateClausesMarkedGarb_preserves_arena hal1_le hw1.arena hw1.srch_ok hgarbU
          (fun cr hcr => hrefs1.symm ▸ hscr0 cr hcr)
      have hwvU : vsU.watch_vec = vsmU.watch_vec := m8_get_eq (a := .watch_vec) (fun _ => hwvec)
      have hwsU : vsU.watch_stk = vsmU.watch_stk := m8_get_eq (a := .watch_stk) (fun _ => hwstk)
      have hmw2 : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
          h2.dense_mode vsU.arena vsU.watch_vec vsU.watch_stk := by
        simp only [ModeWatchesInv, show h2.dense_mode ≠ 0#64 from hm_dm, ↓reduceIte, hwvU, hwsU]
        exact hdw2 vsmU.watch_vec vsmU.watch_stk hm.wlen.toNat hmw1
      have hw2 : CoreWitnessInv F0 F_cur h2 vsU :=
        coreWitnessInv_update_arena_watches_lvl0 hw1 hfr1.cur_level_zero rfl
          hfr1.cur_level_zero rfl hw1.inconsistent_sound
          (m8_get_eq (a := .values) (fun _ => hval)) (m8_get_eq (a := .level) (fun _ => hlvl))
          (m8_get_eq (a := .reason) (fun _ => hrsn)) (m8_get_eq (a := .trail) (fun _ => htrl))
          (m8_get_eq (a := .trail_pos) (fun _ => htpos))
          (m8_get_eq (a := .frame_trail) (fun h => absurd h (by decide))) ha2 hmw2 hsrch2
      have hlm2 : LitMarksClear h2.max_vars.toNat vsU.lit_mark := fun l hl => by
        have h1 : vsU.lit_mark = vs'.lit_mark := evMergeArrVals_mem (a := .lit_mark) (by decide)
        have h0 : vsm.lit_mark.length = 2 * hm.max_vars.toNat := by
          have hl1 := hlens1 .lit_mark (by decide)
          rwa [evMergeArrVals_mem (sub := defGatesM8Arrs) (a := .lit_mark) (by decide)] at hl1
        rw [h1]; exact hlmc l (by rw [hlml, h0]; exact hl)
      have hfr2 : ElimVarFrame hm h2 :=
        ⟨hcfg2, rfl, rfl, rfl, rfl, rfl, hcap1.extend_len_le, hcap1.tmp_len_le,
         Nat.le_refl _, rfl, hfr1.cur_level_zero, rfl⟩
      have hb2 : DenseHdrBounds h2 :=
        ⟨hb1.max_vars_lt, hb1.arena_cap_lt, hb1.wcap_lt, hb1.cur_vars_le,
         hb1.arena_len_le, hb1.wlen_le, hb1.trail_end_le, hb1.propagated_le⟩
      have hguU : vsU.glue_used = vsmU.glue_used := m8_get_eq (a := .glue_used) (fun _ => hgu)
      exact ⟨hfr1.trans hfr2, hb2, hlens2, hw2, hlm2, hnd2 hnd1,
        hrefs2.trans hrefs1, hal1, hcv1, hsc1, by rw [hguU]; exact hgu1⟩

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
  have _ := hs.mem
  refine wp_call_of_spec _ _ (hFG (hp, v, np, nn, swap, ()) m _ _ ?_)
  have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
    have h1 : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
    rw [h1]; exact hs.bounds.arena_len_le
  have hlm_clr : LitMarkClear vs.lit_mark := fun l hl => by
    have h1 : vs.lit_mark.length = 2 * h.max_vars.toNat := hs.lens .lit_mark (by decide)
    rw [h1] at hl; exact hs.lm l hl
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0; exact hm0.layout
  have hscr0 : ∀ cr, ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat cr →
      cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    rintro cr (⟨i, hi, hnb, rfl⟩ | ⟨j, hj, hnb, rfl⟩)
    · have hp0 := hpos i hi; unfold BveEntryOk at hp0
      rw [Nat.zero_add] at hnb; rw [ite_eq_right (fun h => h hnb)] at hp0
      simpa only [Nat.zero_add] using hp0.1
    · have hn0 := hneg j hj; unfold BveEntryOk at hn0
      change (vs.scratch_buf[m8NegOff + j]?.getD 0#32 &&& 0x80000000#32) = 0#32 at hnb
      rw [ite_eq_right (fun h => h hnb)] at hn0; exact hn0.1
  have hdal : DefArrLensOk h defGatesM8Arrs vs := fun a ha => by
    rw [hs.lens a ((by decide : defGatesM8Arrs ⊆ elimVarArrs) ha)]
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
    by framecalc, fun h' vs' m' hext htmk' hp' hn' hhi' hm' => ?_⟩
  let vsU := evMergeArrVals defGatesM8Arrs vs' vs
  obtain ⟨hfr', hb', hlU, hwU, hlmU, hnd', hrefs', hal', hcv', hsc', hgu23'⟩ :=
    elimVar_def_m8_pure_inv hs.bounds hs.cap hs.lens hs.wit hs.lm hs.nodup
      hs.frame.cur_level_zero hs.dense hscr0 hext
  have hcfg := hfr'.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have htmkU : vsU.tarjan_mark = vs'.tarjan_mark :=
    evMergeArrVals_mem (a := .tarjan_mark) (by decide)
  have hmerge : (ArrSet h' defGatesM8Arrs vs' ⋆
      ArrSet h (elimVarArrs.filter (· ∉ defGatesM8Arrs)) vs) = ArrSet h' elimVarArrs vsU :=
    ArrSetAuto.arrSet_merge_congr_both (by decide) elimVarArrs_nodup (by decide)
      (ArrSet.congr_vals fun a ha => (evMergeArrVals_mem ha).symm)
      (arrSet_congr_hdr_vals hcfg.symm fun a ha =>
        (evMergeArrVals_not_mem (by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2)).symm)
  exact hK h' vsU m'
    ⟨hs.frame.trans hfr', hb',
     ⟨by rw [hsc']; exact hs.cap.scratch_cap_lt,
      by rw [hec]; exact hs.cap.extend_cap_lt,
      hfr'.extend_len_le, hfr'.tmp_len_le⟩,
     hlU, hwU, hlmU, by rw [htmkU, hcv']; exact htmk', hnd',
     fun cr hcr => hrefs' ▸ hs.refs_mono cr hcr,
     by rw [hfr'.dense_mode]; exact hs.dense, hgu23'.trans hs.gu23,
     by rw [← hmerge]; framecalc⟩
    hrefs' hal' hcv' hsc' (by rw [hscrU]; exact hhi')
    (fun i hi => by rw [hscrU]; exact hp' i hi)
    (fun j hj => by rw [hscrU]; exact hn' j hj)

/-! ## 4. Resolution, Unit Assignment, Defrag & Commit Bridges -/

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
    · have := arenaScanRefs_disjoint hr (hP_ref j hPj) hj1; omega
  have hsz_eq : arenaClauseSize ar' r = arenaClauseSize ar r := by
    unfold arenaClauseSize; rw [hmid (r + 2) (by omega) (by omega)]
  have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by have := hwf.2.2.1; omega
  have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by rw [hsz_eq, hgarb.1]; exact hbd1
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
  have _ := hs.lens; have _ := hs.mem
  refine wp_call_of_spec _ _ (hGP (hp, l0, pc, nc, ()) m _ _ ?_)
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0; exact hm0.layout
  have hP_ref : ∀ i, ((nc &&& 0x80000000#32) = 0#32 ∧ i = nc.toNat) →
      i ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    rintro i ⟨hnb, rfl⟩; unfold BveEntryOk at hnc
    rw [ite_eq_right (fun h => h hnb)] at hnc; exact hnc.1
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ bveResolvePairArrs)) vs ⋆ F hp h ⋆ R,
    hs.bounds, hscr_min, hs.cap.scratch_cap_lt, by arr_lens_sub,
    hs.wit.arena, hs.wit.srch_ok, hs.nodup,
    level0ValsSound_of_level0 (hs.wit.toLevel0 hs.frame.cur_level_zero), hs.lm, hlay, hl0, hpc,
    hnc, hpc_nsat, hhi_ok, by framecalc,
    fun gr ag' ni' nr' tl' vs' m' hl' hval' hwv' hwstk' _ _ hlm_clr _ hgarb hscrf
        hhi' htl_le hgr_rng hgr_notpc hgr_post hm' => ?_⟩
  let h' := (((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr').set_tmp_len tl'
  let vsU := ArrVals.ofFn fun a => if a ∈ bveResolvePairArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have htl_mv : tl'.toNat ≤ h'.max_vars.toNat := Nat.le_trans htl_le hs.bounds.cur_vars_le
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
    simp only [ModeWatchesInv, show h'.dense_mode ≠ 0#64 from hs.dense, ↓reduceIte]
    change DenseWatchesInv _ _ _ _ vs'.arena vs'.watch_vec vs'.watch_stk
    rw [hwv', hwstk']; exact hdw' vs.watch_vec vs.watch_stk h.wlen.toNat hdw0
  exact hK gr tl' h' vsU m' htl_le
    ⟨⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
      hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, htl_mv, hs.frame.fuel_le,
      hs.frame.dense_mode, hs.frame.cur_level_zero, hs.frame.first_reducible⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
      hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩,
     ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, htl_mv⟩,
     arrLensOk_ofFn_merge hcfg hs.lens hl',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound hval' rfl rfl rfl rfl rfl
       ha' hmwU hsrch',
     hlm_clr, hs.tmk, hnd' hs.nodup, fun cr hcr => hrefs ▸ hs.refs_mono cr hcr, hs.dense, hs.gu23,
     by rw [← hF hp h h' hcfg, ← ArrSetAuto.arrSet_merge_ofFn hcfg (by decide) (by decide)
          (by decide)]; framecalc⟩
    rfl rfl rfl rfl hcfg hval' hrefs
    (fun hnb => by
      have hpc_r : pc.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
        rw [ite_eq_right (fun h => h hnb)] at hpc; exact hpc.1
      exact gateClausesMarkedGarb_clauseLits_eq hal_le hs.wit.arena hgarb hP_ref hpc_r)
    hscrf hhi' hgr_rng hgr_notpc hgr_post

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
  have _ := hs.mem
  refine wp_call_of_spec _ _ (hPush (hp, hlen, uv, ()) m _ _ ?_)
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hm0 := hs.wit.watches; unfold ModeWatchesInv at hm0
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hm0; exact hm0.layout
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.q_stamp, vs.work_stk1, vs.work_stk2, vs.score,
    vs.sim_sig,
    ArrSet h (elimVarArrs.filter (· ∉
      ([.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig] :
        List ArrayFieldTag))) vs ⋆ R,
    ⟨⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
      hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide),
      hs.lens .q_stamp (by decide), hs.lens .score (by decide)⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.cur_vars_le,
      hs.lens .work_stk1 (by decide), hs.lens .sim_sig (by decide)⟩⟩,
    hs.lens .work_stk2 (by decide), hlay, by framecalc,
    fun hlen' ws1' ss' m' hws1 hss hle hm' => ?_⟩
  let vs' : ArrVals := { vs with work_stk1 := ws1', sim_sig := ss' }
  exact hK hlen' vs' m' (hle hhlen)
    ⟨hs.frame, hs.bounds, hs.cap,
     arrLensOk_set (arrLensOk_set hs.lens .work_stk1 ws1' hws1) .sim_sig ss' hss,
     coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23,
     by fcarve [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig]
        simp only [vs', ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩
    rfl rfl rfl rfl rfl rfl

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
  have _ := hs.lens; have hmem := hs.mem
  refine wp_call_of_spec _ _ (hAsn (hp, ul, 0xFFFFFFFF#32, 0#32, ()) m _ _ ?_)
  have hmv := hs.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hs.bounds.cur_vars_le
  have hl_fl : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hl_ph : vs.phases.length = h.max_vars.toNat := hs.lens .phases (by decide)
  have hok : AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos :=
    ⟨hcv, Nat.lt_trans hmv (by decide),
     (hs.lens .values (by decide)).symm ▸ Nat.mul_le_mul_left 2 hcv,
     hl_ph.symm ▸ hcv, hl_fl.symm ▸ hcv, (hs.lens .level (by decide)).symm ▸ hcv,
     (hs.lens .reason (by decide)).symm ▸ hcv, (hs.lens .trail_pos (by decide)).symm ▸ hcv,
     (hs.lens .trail (by decide)).symm ▸ Nat.le_refl _⟩
  have hdeact_ok : AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos vs.score :=
    ⟨(hs.lens .q_prev (by decide)).symm ▸ hcv, (hs.lens .q_next (by decide)).symm ▸ hcv,
     (hs.lens .q_stamp (by decide)).symm ▸ hcv, (hs.lens .heap (by decide)).symm ▸ hcv,
     (hs.lens .pos (by decide)).symm ▸ hcv, (hs.lens .score (by decide)).symm ▸ hcv⟩
  refine ⟨h, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
    ArrSet h (elimVarArrs.filter (· ∉
      ([.values, .phases, .flags, .level, .reason, .trail, .trail_pos,
        .q_prev, .q_next, .q_stamp, .heap, .pos, .score] : List ArrayFieldTag))) vs ⋆ R,
    hok, ?_⟩
  have hl0w := hs.wit.toLevel0 hs.frame.cur_level_zero
  have hte_lt := level0WitnessInv_trail_end_lt_of_unassigned hl0w hul hun
  split
  · exfalso
    rcases ‹_› with h1 | h2 | h3 | h4
    · omega
    · omega
    · exact h3 hun
    · exact h4 rfl
  refine ⟨vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score, hdeact_ok,
    by unfold AssignMem AssignDeactExtraMem
       fcarve [.values, .phases, .flags, .level, .reason, .trail, .trail_pos,
               .q_prev, .q_next, .q_stamp, .heap, .pos, .score] at hmem
       simp only [ArrSet.cons, ArrSet.nil, arrset_simp] at hmem; framecalc, ?_⟩
  intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m'
    hfl_len hqp_len hqn_len hhp_len hps_len hm'
  let h' := assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
  let ph' :=
    if h.probing = 0#64 then
      vs.phases.set (ul.toNat / 2) (if (ul &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
    else vs.phases
  let vs' : ArrVals :=
    { vs with values := (vs.values.set ul.toNat 1#8).set (ul.toNat ^^^ 1) 0xFF#8,
              phases := ph', flags := fl', level := vs.level.set (ul.toNat / 2) 0#32,
              reason := vs.reason.set (ul.toNat / 2) 0xFFFFFFFF#32,
              trail := vs.trail.set h.trail_end.toNat ul,
              trail_pos := vs.trail_pos.set (ul.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat),
              q_prev := qp', q_next := qn', heap := hp', pos := ps' }
  have hcfg : h.CfgEq h' := rfl
  have hph_len : ph'.length = h.max_vars.toNat := by
    dsimp only [ph']; split <;> simp [hl_ph]
  have hfl_len' : fl'.length = h.max_vars.toNat := hfl_len.trans hl_fl
  have hqp_len' : qp'.length = h.max_vars.toNat := hqp_len.trans (hs.lens .q_prev (by decide))
  have hqn_len' : qn'.length = h.max_vars.toNat := hqn_len.trans (hs.lens .q_next (by decide))
  have hhp_len' : hp'.length = h.max_vars.toNat := hhp_len.trans (hs.lens .heap (by decide))
  have hps_len' : ps'.length = h.max_vars.toNat := hps_len.trans (hs.lens .pos (by decide))
  have hl0' := level0WitnessInv_assignLvl0 hs.bounds (arrLensOk_subset (by decide) hs.lens)
    hl0w hul hun hent hfl_len' hph_len unass' (h.unflushed + 1#64)
  have hw_tmp := hl0'.2.2.toCore0
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr hcfg]
    have h0 := hs.lens a ha
    cases a <;> dsimp only [vs', ArrVals.coe_eq_get, ArrVals.get, ArrayFieldTag.elemTy, Val]
      at h0 ⊢ <;>
      (first
        | exact h0
        | (rw [List.length_set, List.length_set]; exact h0)
        | (rw [List.length_set]; exact h0)
        | exact hph_len | exact hfl_len' | exact hqp_len' | exact hqn_len'
        | exact hhp_len' | exact hps_len')
  exact hK h' vs' m'
    ⟨⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
      hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
      hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
      hs.frame.first_reducible⟩,
     ⟨hl0'.1.max_vars_lt, hl0'.1.arena_cap_lt, hl0'.1.wcap_lt, hl0'.1.cur_vars_le,
      hl0'.1.arena_len_le, hl0'.1.wlen_le, hl0'.1.trail_end_le, hl0'.1.propagated_le⟩,
     ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩,
     hl',
     coreWitnessInv_congr hw_tmp rfl rfl rfl rfl rfl rfl hw_tmp.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23,
     by unfold assignPostLvl0Mem AssignMem AssignDeactExtraMem at hm'
        fcarve [.values, .phases, .flags, .level, .reason, .trail, .trail_pos,
                .q_prev, .q_next, .q_stamp, .heap, .pos, .score]
        simp only [vs', ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩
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
  have _ := hs.mem
  refine wp_call_of_spec _ _ (hDef (hp, ()) m _ _ ?_)
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (elimVarArrs.filter (· ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag))) vs ⋆
      R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
     hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide), hs.lens .wsort (by decide)⟩,
    (elimVar_dense_watches hs).layout, by framecalc,
    fun wlen' wvec' wstk' wsort' m' hok' hlay' _ hpres hm' => ?_⟩
  let h' := (h.set_wlen wlen').set_wusable 0#64
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hcfg : h.CfgEq h' := rfl
  exact hK h' vs' m'
    ⟨⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
      hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
      hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
      hs.frame.first_reducible⟩,
     ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
      hs.bounds.arena_len_le, hok'.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩,
     ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩,
     arrLensOk_subset_congr_hdr hcfg (fun _ x => x)
       (arrLensOk_set (arrLensOk_set (arrLensOk_set hs.lens .watch_vec wvec' hok'.wvec_len)
         .watch_stk wstk' hok'.wstk_len) .wsort wsort' hok'.wsort_len),
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl
       hs.wit.arena (modeWatchesInv_of_defrag hs.wit.watches hlay' hpres) hs.wit.srch_ok,
     hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23,
     by fcarve [.watch_vec, .watch_stk, .wsort]
        simp only [vs', ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩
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
  have _ := hs.lens; have _ := hs.mem
  refine wp_call_of_spec _ _ (hCom (hp, r_off, r_end, ()) m _ _ ?_)
  refine ⟨h, F0, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ bveCommitArrs)) vs ⋆ R,
    hs.bounds, hscr_min, hs.cap.scratch_cap_lt, by arr_lens_sub,
    hs.wit, hs.nodup, hs.frame.cur_level_zero, hs.dense, hlo, hhi, hhi_ok, hres,
    by framecalc,
    fun r h' vs' m' hfr' hb' hl' hw' hnd' hscr' hmono hrdom huns hgu23' hm' => ?_⟩
  let vsU := ArrVals.ofFn fun a => if a ∈ bveCommitArrs then vs' a else vs a
  have hcfg := hfr'.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hcap' : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     by rw [hfr'.hdr.extend_len, hec]; exact hs.cap.extend_len_le,
     by rw [hfr'.hdr.tmp_len, hmv]; exact hs.cap.tmp_len_le⟩
  exact hK r h' vsU m'
    ⟨⟨hs.frame.cfg.trans hcfg, hfr'.hdr.cur_vars.trans hs.frame.cur_vars,
      hfr'.hdr.min_clr_len.trans hs.frame.min_clr_len,
      hfr'.hdr.delayed_len.trans hs.frame.delayed_len,
      hfr'.hdr.d_cur.trans hs.frame.d_cur, hfr'.hdr.d_val.trans hs.frame.d_val,
      hcap'.extend_len_le, hcap'.tmp_len_le, by rw [hfr'.fuel]; exact hs.frame.fuel_le,
      hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level_zero,
      hfr'.first_reducible.trans hs.frame.first_reducible⟩,
     hb', hcap', arrLensOk_ofFn_merge hcfg hs.lens hl',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     by change LitMarksClear _ vs.lit_mark; rw [hmv]; exact hs.lm,
     by change TmkZeroArr vs.tarjan_mark _; rw [hfr'.hdr.cur_vars]; exact hs.tmk, hnd',
     fun cr hcr => hmono cr (hs.refs_mono cr hcr),
     by rw [hfr'.dense_mode]; exact hs.dense, hgu23'.trans hs.gu23,
     by rw [← ArrSetAuto.arrSet_merge_ofFn hcfg (by decide) (by decide) (by decide)]; framecalc⟩
    hscr' hmono hfr'.hdr.cur_vars hsc hrdom huns

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
