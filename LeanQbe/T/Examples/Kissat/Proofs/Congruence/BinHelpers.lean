/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Binary-Extraction Helpers (`Proofs.Congruence.BinHelpers`)

Pure resolution helpers, `ArrSet` carve/merge wrappers, and `CongDenseCore` frame lemmas for
`kissat_congruence_extract_binaries`. Zero `Src.*`, zero `Proof.*`, zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap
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
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure Resolution, Clause-3 & Pair-Buffer Helpers -/

public theorem eb_resolve_pair {F : CNF Nat} {x y z : Nat}
    (h3 : F.EntailsClause (cnfClause [x, y, z]))
    (h2 : F.EntailsClause (cnfClause [z ^^^ 1, x]) ∨
          F.EntailsClause (cnfClause [z ^^^ 1, y])) :
    F.EntailsClause (cnfClause [x, y]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hs3 : clauseEvalVal α [x, y, z] = true :=
    (clauseEvalVal_iff α [x, y, z]).mpr (CNF.entails_clause_def.mp h3 α hα)
  have hmem3 : evalLitVal α x = true ∨ evalLitVal α y = true ∨ evalLitVal α z = true := by
    simpa [clauseEvalVal] using hs3
  rcases hmem3 with hx | hy | hz
  · exact ⟨x, by simp, hx⟩
  · exact ⟨y, by simp, hy⟩
  · have hzf : evalLitVal α (z ^^^ 1) = false := by
      change evalLitVal α (litNeg z) = false
      rw [evalLitVal_litNeg, hz]; rfl
    rcases h2 with hzx | hzy
    · have hsx : clauseEvalVal α [z ^^^ 1, x] = true :=
        (clauseEvalVal_iff α [z ^^^ 1, x]).mpr (CNF.entails_clause_def.mp hzx α hα)
      have hx : evalLitVal α x = true := by simpa [clauseEvalVal, hzf] using hsx
      exact ⟨x, by simp, hx⟩
    · have hsy : clauseEvalVal α [z ^^^ 1, y] = true :=
        (clauseEvalVal_iff α [z ^^^ 1, y]).mpr (CNF.entails_clause_def.mp hzy α hα)
      have hy : evalLitVal α y = true := by simpa [clauseEvalVal, hzf] using hsy
      exact ⟨y, by simp, hy⟩

public theorem eb_entails3_rot1 {F : CNF Nat} {x y z : Nat}
    (h3 : F.EntailsClause (cnfClause [x, y, z])) :
    F.EntailsClause (cnfClause [y, z, x]) :=
  cg_entails_perm_clause (fun _ hl => by
    simp at hl ⊢; rcases hl with rfl | rfl | rfl <;> simp) h3

public theorem eb_entails3_swap23 {F : CNF Nat} {x y z : Nat}
    (h3 : F.EntailsClause (cnfClause [x, y, z])) :
    F.EntailsClause (cnfClause [x, z, y]) :=
  cg_entails_perm_clause (fun _ hl => by
    simp at hl ⊢; rcases hl with rfl | rfl | rfl <;> simp) h3

public theorem eb_clause3_lits {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cr : Nat}
    (hc : CongDenseCore F0 F_cur h vs)
    (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hcr : cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : (vs.arena[cr]?.getD 0#32 &&& (524288#32 ||| 4194304#32)) = 0#32)
    (hsz3 : vs.arena[cr + 2]?.getD 0#32 = 3#32) :
    cr + 6 ≤ vs.arena.length ∧
    ∀ (hbd : cr + 6 ≤ vs.arena.length),
      let l0 := vs.arena[cr + 3]'(by omega)
      let l1 := vs.arena[cr + 4]'(by omega)
      let l2 := vs.arena[cr + 5]'(by omega)
      l0.toNat < 2 * h.cur_vars.toNat ∧
      l1.toNat < 2 * h.cur_vars.toNat ∧
      l2.toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat, l2.toNat]) := by
  have har_inv := hc.witness.arena
  have hwf := har_inv.refs_wf cr hcr
  have hsz_nat : arenaClauseSize vs.arena cr = 3 := by
    unfold arenaClauseSize; rw [hsz3]; rfl
  have hle_len := hc.bounds.arena_len_le
  have har_len := hlen .arena (by decide)
  change vs.arena.length = h.arena_cap.toNat at har_len
  have hbd : cr + 6 ≤ vs.arena.length := by omega
  refine ⟨hbd, fun hbd' => ?_⟩
  have hgarb : arenaClauseGarb vs.arena cr = false :=
    hck_garb_false_of_and hhdr
  have hlits : arenaClauseLits vs.arena cr =
      [(vs.arena[cr + 3]'(by omega)).toNat,
       (vs.arena[cr + 4]'(by omega)).toNat,
       (vs.arena[cr + 5]'(by omega)).toNat] := by
    unfold arenaClauseLits; rw [hsz_nat]
    apply List.ext_getElem
    · simp; omega
    · intro k hk _
      have hk3 : k < 3 := by
        simp only [List.length_map, List.length_take, List.length_drop] at hk; omega
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simp [List.getElem_drop]
  have hlt := har_inv.lits_lt cr hcr hgarb
  have hent := har_inv.entails cr hcr hgarb
  change (cnfOfClauses F_cur).EntailsClause
    (cnfClause (arenaClauseLits vs.arena cr)) at hent
  rw [hlits] at hent
  refine ⟨hlt _ ?_, hlt _ ?_, hlt _ ?_, hent⟩
  · change _ ∈ arenaClauseLits vs.arena cr; rw [hlits]; simp
  · change _ ∈ arenaClauseLits vs.arena cr; rw [hlits]; simp
  · change _ ∈ arenaClauseLits vs.arena cr; rw [hlits]; simp

public theorem eb_pairs_push {F_cur : List (List Nat)} {cv cap npairs : Nat}
    {scr : List (BitVec 32)} {la lb : BitVec 32}
    (hlen : scr.length = cap) (hfit : npairs + 2 ≤ cap) (heven : npairs % 2 = 0)
    (hla : la.toNat < 2 * cv) (hlb : lb.toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [la.toNat, lb.toNat]))
    (hold : ∀ j, 2 * j + 1 < npairs →
      (scr[2 * j]?.getD 0#32).toNat < 2 * cv ∧
      (scr[2 * j + 1]?.getD 0#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(scr[2 * j]?.getD 0#32).toNat, (scr[2 * j + 1]?.getD 0#32).toNat])) :
    let scr' := (scr.set npairs la).set (npairs + 1) lb
    ∀ j, 2 * j + 1 < npairs + 2 →
      (scr'[2 * j]?.getD 0#32).toNat < 2 * cv ∧
      (scr'[2 * j + 1]?.getD 0#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(scr'[2 * j]?.getD 0#32).toNat, (scr'[2 * j + 1]?.getD 0#32).toNat]) := by
  intro scr' j hj
  by_cases hcur : 2 * j = npairs
  · have hn0 : npairs < scr.length := by omega
    have hn1 : npairs + 1 < (scr.set npairs la).length := by simp [hlen]; omega
    have g0 : scr'[2 * j]?.getD 0#32 = la := by
      dsimp only [scr']; rw [hcur, List.getElem?_set_ne (by omega), List.getElem?_set_self hn0]
      rfl
    have g1 : scr'[2 * j + 1]?.getD 0#32 = lb := by
      dsimp only [scr']; rw [hcur, List.getElem?_set_self hn1]; rfl
    rw [g0, g1]; exact ⟨hla, hlb, hent⟩
  · have hj_old : 2 * j + 1 < npairs := by omega
    have g0 : scr'[2 * j]? = scr[2 * j]? := by
      dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have g1 : scr'[2 * j + 1]? = scr[2 * j + 1]? := by
      dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    rw [g0, g1]; exact hold j hj_old

/-! ## 2. `ArrSet` Carve/Merge & `CongDenseCore` Transport Helpers -/

public theorem eb_carve_countBins (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractBinsArrs vs =
      (ArrSet h congCountBinsArrs vs ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ congCountBinsArrs)) vs) :=
  ArrSet.carve (h := h) (as := congExtractBinsArrs) (vs := vs) congCountBinsArrs
    congCountBinsArrs_sub_extractBins congExtractBinsArrs_nodup congCountBinsArrs_nodup

public theorem eb_merge_ws1 (h : FullHdr) (vs : ArrVals) (ws1' : List (BitVec 32)) :
    (ArrSet h congCountBinsArrs (vs.set .work_stk1 ws1') ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ congCountBinsArrs)) vs) =
      ArrSet h congExtractBinsArrs (vs.set .work_stk1 ws1') := by
  have hrem := (ArrSet.set_of_not_mem (h := h)
    (as := congExtractBinsArrs.filter (· ∉ congCountBinsArrs))
    (vs := vs) (a := .work_stk1) (by decide) ws1').symm
  rw [hrem, ← eb_carve_countBins h (vs.set .work_stk1 ws1')]

public theorem eb_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractBinsArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ [.arena])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractBinsArrs) (vs := vs) [.arena]
    (by decide) congExtractBinsArrs_nodup (by decide)
  rw [h1]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; try fperm

public theorem eb_carve_watchBase (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractBinsArrs vs =
      (ArrSet h watchBaseArrs vs ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vs) :=
  ArrSet.carve (h := h) (as := congExtractBinsArrs) (vs := vs) watchBaseArrs
    (by decide) congExtractBinsArrs_nodup (by decide)

public theorem eb_carve_addBin (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractBinsArrs vs =
      (ArrSet h addBinArrs vs ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ addBinArrs)) vs) :=
  ArrSet.carve (h := h) (as := congExtractBinsArrs) (vs := vs) addBinArrs
    addBinArrs_sub_extractBins congExtractBinsArrs_nodup (by decide)

public theorem eb_carve_scr_arena_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractBinsArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractBinsArrs) (vs := vs)
    [.scratch_buf, .arena, .values] (by decide) congExtractBinsArrs_nodup (by decide)
  rw [h1]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; try fperm

public theorem eb_merge_scr (h : FullHdr) (vs : ArrVals) (scr' : List (BitVec 32)) :
    (array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values])) vs) =
      ArrSet h congExtractBinsArrs (vs.set .scratch_buf scr') := by
  have hrem := (ArrSet.set_of_not_mem (h := h)
    (as := congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values]))
    (vs := vs) (a := .scratch_buf) (by decide) scr').symm
  have hm := ArrSet.merge (h := h) (as := congExtractBinsArrs) (vs := vs.set .scratch_buf scr')
    [.scratch_buf, .arena, .values] (by decide) congExtractBinsArrs_nodup (by decide)
  change (array (t := i32) h.scratch_buf (vs.set .scratch_buf scr').scratch_buf ⋆
    array (t := i32) h.arena (vs.set .scratch_buf scr').arena ⋆
    array (t := i8) h.values (vs.set .scratch_buf scr').values ⋆
    ArrSet h (congExtractBinsArrs.filter (· ∉ [.scratch_buf, .arena, .values])) vs) = _
  rw [hrem, ← hm]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; try fperm

public theorem eb_core_with_ws1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ws1' : List (BitVec 32)}
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hws1 : ws1'.length = 2 * h.max_vars.toNat) :
    ArrLensOk h congExtractBinsArrs (vs.set .work_stk1 ws1') ∧
    CongDenseCore F0 F_cur h (vs.set .work_stk1 ws1') := by
  have hlen' : ArrLensOk h congExtractBinsArrs (vs.set .work_stk1 ws1') :=
    cg_arrLensOk_set hlen (by change ws1'.length = 2 * h.max_vars.toNat; exact hws1)
  have hc' : CongDenseCore F0 F_cur h (vs.set .work_stk1 ws1') :=
    cg_congDenseCore_congr hc rfl rfl rfl rfl rfl rfl hc.cur_level_zero rfl rfl
      hc.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hc'⟩

public theorem eb_core_with_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)}
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hscr : scr'.length = h.scratch_cap.toNat) :
    ArrLensOk h congExtractBinsArrs (vs.set .scratch_buf scr') ∧
    CongDenseCore F0 F_cur h (vs.set .scratch_buf scr') := by
  have hlen' : ArrLensOk h congExtractBinsArrs (vs.set .scratch_buf scr') :=
    cg_arrLensOk_set hlen (by change scr'.length = h.scratch_cap.toNat; exact hscr)
  have hc' : CongDenseCore F0 F_cur h (vs.set .scratch_buf scr') :=
    cg_congDenseCore_congr hc rfl rfl rfl rfl rfl rfl hc.cur_level_zero rfl rfl
      hc.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hlen', hc'⟩

public theorem eb_addBin_dense {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hpost : AddBinPost F0 F_cur h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl')
      vs vs' r) :
    let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
    h.CfgEq h' ∧ ArrLensOk h' congExtractBinsArrs vs' ∧ CongDenseCore F0 F_cur h' vs' ∧
    h'.cur_vars = h.cur_vars ∧ h'.fuel = h.fuel ∧ h'.arena_len = h.arena_len ∧
    h'.tmp_len = h.tmp_len ∧ h'.min_clr_len = h.min_clr_len ∧
    h'.extend_len = h.extend_len ∧ h'.delayed_len = h.delayed_len ∧ h'.d = h.d ∧
    vs'.arena = vs.arena ∧ vs'.frame_trail = vs.frame_trail ∧ vs'.work_stk1 = vs.work_stk1 ∧
    vs'.scratch_buf = vs.scratch_buf := by
  intro h'
  have hcfg : h.CfgEq h' := rfl
  have har : vs'.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hft : vs'.frame_trail = vs.frame_trail := hpost.unowned_eq .frame_trail (by decide)
  have hws1 : vs'.work_stk1 = vs.work_stk1 := hpost.unowned_eq .work_stk1 (by decide)
  have hscr : vs'.scratch_buf = vs.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hlen' : ArrLensOk h' congExtractBinsArrs vs' :=
    cg_arrLensOk_merge hcfg hlen hpost.ok.arr_lens hpost.unowned_eq
  have hte_le : h'.trail_end.toNat ≤ h'.cur_vars.toNat := hpost.ok.trail_end_le
  have hpr_le : h'.propagated.toNat ≤ h'.trail_end.toNat := hpost.ok.propagated_le
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := hc.bounds.max_vars_lt
      arena_cap_lt := hc.bounds.arena_cap_lt
      wcap_lt := hc.bounds.wcap_lt
      cur_vars_le := hc.bounds.cur_vars_le
      arena_len_le := hc.bounds.arena_len_le
      wlen_le := hpost.ok.wlen_le
      trail_end_le := hte_le
      propagated_le := hpr_le }
  have har_inv : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena := by
    change ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena
    rw [har]; exact hc.witness.arena
  have hwat_inv : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk :=
    cg_modeWatchesInv_of_watchBinExtend (h := h) (h' := h') rfl rfl rfl har
      hc.witness.watches hpost.ok.layout hpost.watch_ext
  have hcl0' : h'.cur_level = 0#64 := hc.cur_level_zero
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok.trail_ok hcl0' har_inv hwat_inv
      (by
        change arenaLargeSrchOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena
        rw [har]; exact hc.witness.srch_ok)
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
    change ArenaVarsNodup h.arena_len.toNat vs'.arena
    rw [har]; exact hc.nodup
  have hc' : CongDenseCore F0 F_cur h' vs' :=
    { bounds := hb'
      caps := cg_congCapBounds_of_cfgEq hc.caps hcfg
      witness := hw'
      nodup := hnd'
      first_red_ok := by
        change FirstReducibleOk h.arena_len.toNat h.first_reducible vs'.arena
        rw [har]; exact hc.first_red_ok
      cur_level_zero := hcl0'
      dense_nonzero := hc.dense_nonzero }
  exact ⟨hcfg, hlen', hc', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, har, hft, hws1, hscr⟩

public theorem eb_set_oom_ant_dense {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs) :
    let h' := (h.set_oom 1#64).set_ant_sz 1#64
    h.CfgEq h' ∧ ArrLensOk h' congExtractBinsArrs vs ∧ CongDenseCore F0 F_cur h' vs := by
  intro h'
  have hlen' : ArrLensOk h' congExtractBinsArrs vs :=
    cg_arrLensOk_merge (sub := []) (rfl : h.CfgEq h') hlen (fun _ ht => by simp at ht)
      (fun _ _ => rfl)
  have hc' : CongDenseCore F0 F_cur h' vs :=
    cg_congDenseCore_congr hc rfl rfl rfl rfl rfl rfl hc.cur_level_zero rfl rfl
      hc.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨rfl, hlen', hc'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
