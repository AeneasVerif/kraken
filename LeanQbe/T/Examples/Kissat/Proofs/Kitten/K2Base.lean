/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared K2 Invariant, Refutation, & Full-Contract Helpers (`Proofs.Kitten.K2Base`)

Pure `FullMem`-free helpers shared across the `5` K2 Kitten proofs (`kitten_init`,
`kitten_add_clause`, `kitten_analyze`, `kitten_solve`, `kitten_add_live_clause`):
1. `FullHdr` 140-word tail split (`fullHdrTailWords`, `fullHdr_eq_d_tail`).
2. Pure `KittenInv` preservation & refutation lemmas (`kittenInit_finish_inv`,
   `kittenAddClause_ge2_preserves`, `kittenSetStatus_preserves_inv`,
   `kittenSetIncons_preserves_inv`, `kitten_trailSynced_of_lvl0`,
   `kitten_mem_trailDecisions_iff`, `kitten_falsified_lvl0_entails`,
   `kitten_conflict_unsat_lvl0`, `kitten_trail_entails_assumps`,
   `kitten_conflict_unsat_assumps`, `kitten_falsified_assump_unsat`,
   `kittenLitsBounded_mono`, `kittenTailEq_of_watchStep`, `kitten_arena_take2`).
3. Full-strength `FullMem`-free pre/post bundles for `kitten_init`, `kitten_add_clause`,
   and `kitten_solve` (allowing `Proof.Kitten.ShimK2` to adapt directly to legacy `step13K6*`
   contracts while `Proofs.Kitten.*_wp` proves the untouched public `Spec.Kitten.*` contracts).

Zero `Proof.*` imports; zero `public section`; `<= 100` cols.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `FullHdr` 140-Word Tail Split (`0` `FullCfg`) -/

@[expose] public def fullHdrTailChunk0 (h : FullHdr) : List (BitVec 64) :=
  [ h.arena_cap, h.wcap, h.arena_len, h.wlen,
    h.values, h.mark, h.level, h.reason, h.trail,
    h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits,
    h.trail_end, h.propagated, h.cur_level, h.fuel, h.confl_ref,
    h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score,
    h.phases, h.min_stk, h.min_clr, h.heap_len, h.scinc,
    h.min_depth, h.min_clr_len, h.min_clr_full, h.rel_period, h.rel_limit,
    h.rel_wait, h.rel_u, h.rel_v, h.rel_trigger, h.conflicts,
    h.learned_lits ]

@[expose] public def fullHdrTailChunk1 (h : FullHdr) : List (BitVec 64) :=
  [ h.min_removed, h.trail_pos, h.q_prev, h.q_next,
    h.q_stamp, h.phases_target, h.phases_best, h.wsort, h.shrink_stk,
    h.red_refs, h.glue_used, h.red_cap, h.delayed_cap, h.delayed_len,
    h.wusable, h.arena_garbage, h.first_reducible, h.num_irred, h.num_redundant,
    h.num_binary, h.unflushed, h.probing, h.confl_type, h.confl_lit0,
    h.confl_lit1, h.stable, h.switched, h.mode_count, h.mode_confl_lim,
    h.mode_tick_lim, h.mode_saved_ticks, h.search_ticks, h.q_first, h.q_last,
    h.q_search_idx, h.q_search_stamp, h.q_cur_stamp, h.target_assigned, h.best_assigned,
    h.rephase_limit ]

@[expose] public def fullHdrTailChunk2 (h : FullHdr) : List (BitVec 64) :=
  [ h.rephased, h.reduce_limit, h.reductions, h.tier1,
    h.tier2, h.restarts, h.restart_limit, h.ema_fast_biased, h.ema_fast_exp,
    h.ema_slow_biased, h.ema_slow_exp, h.oom,
    h.max_vars, h.cur_vars, h.bva_cap, h.unassigned,
    h.flags, h.lit_mark, h.repr, h.sim_sig,
    h.frame_trail, h.frame_dec, h.work_stk1, h.work_stk2,
    h.tarjan_mark, h.tarjan_reach, h.walk_vals, h.walk_best,
    h.extend_stk, h.extend_cap, h.extend_len,
    h.scratch_buf, h.scratch_cap, h.last_learned,
    h.rng_state, h.chrono_levels, h.otfs_cnt, h.eager_sub_cnt,
    h.probe_limit, h.probings ]

@[expose] public def fullHdrTailChunk3 (h : FullHdr) : List (BitVec 64) :=
  [ h.elim_limit, h.eliminations,
    h.elim_bound, h.dense_mode, h.inconsistent, h.iterating,
    h.hbr_cnt, h.trans_cnt, h.viv_cnt, h.subst_cnt,
    h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt,
    h.bva_cnt, h.walk_cnt_stat, h.fwd_sub_cnt, h.fwd_str_cnt,
    h.ant_sz, h.res_sz ]

/-- The `140` `u64` words of `FullHdr` after the 32-byte `KissatDimacs` prefix `h.d`. -/
@[expose] public def fullHdrTailWords (h : FullHdr) : List (BitVec 64) :=
  fullHdrTailChunk0 h ++ fullHdrTailChunk1 h ++ fullHdrTailChunk2 h ++ fullHdrTailChunk3 h

public theorem fullHdrTailWords_length (h : FullHdr) : (fullHdrTailWords h).length = 140 := by
  simp [fullHdrTailWords, fullHdrTailChunk0, fullHdrTailChunk1, fullHdrTailChunk2,
    fullHdrTailChunk3]

public theorem fullHdrTailWords_glue_used (h : FullHdr) :
    (fullHdrTailWords h)[50]? = some h.glue_used := by
  unfold fullHdrTailWords
  have h0 : (fullHdrTailChunk0 h).length = 40 := rfl
  have h1 : (fullHdrTailChunk1 h).length = 40 := rfl
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), h0,
    List.getElem?_append_left (by omega)]
  rfl

public theorem fullHdrTailWords_scratch_buf (h : FullHdr) :
    (fullHdrTailWords h)[111]? = some h.scratch_buf := by
  unfold fullHdrTailWords
  have h0 : (fullHdrTailChunk0 h).length = 40 := rfl
  have h1 : (fullHdrTailChunk1 h).length = 40 := rfl
  have h2 : (fullHdrTailChunk2 h).length = 40 := rfl
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), h0,
    List.getElem?_append_right (by omega), h1,
    List.getElem?_append_left (by omega)]
  rfl

public theorem fullHdrTailWords_scratch_cap (h : FullHdr) :
    (fullHdrTailWords h)[112]? = some h.scratch_cap := by
  unfold fullHdrTailWords
  have h0 : (fullHdrTailChunk0 h).length = 40 := rfl
  have h1 : (fullHdrTailChunk1 h).length = 40 := rfl
  have h2 : (fullHdrTailChunk2 h).length = 40 := rfl
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), h0,
    List.getElem?_append_right (by omega), h1,
    List.getElem?_append_left (by omega)]
  rfl

public theorem fullHdr_toBytes_eq_d_tail (h : FullHdr) :
    FullHdr.toBytes h =
      KissatDimacs.toBytes h.d ++ bytesOf (t := i64) (fullHdrTailWords h) := by
  unfold FullHdr.toBytes KissatDimacs.toBytes fullHdrTailWords fullHdrTailChunk0
    fullHdrTailChunk1 fullHdrTailChunk2 fullHdrTailChunk3 bytesOf
  simp only [List.append_assoc]
  rfl

public theorem fullHdr_eq_d_tail (h : FullHdr) (hp : BitVec 64) :
    Eq (h.At hp) =
      (bytes hp (KissatDimacs.toBytes h.d) ⋆
        array (t := i64) (hp + 32#64) (fullHdrTailWords h)) := by
  have hfit_tail : 8 * (fullHdrTailWords h).length ≤ 2 ^ 64 := by
    rw [fullHdrTailWords_length]; decide
  have hlen_d : (KissatDimacs.toBytes h.d).length = 32 := KissatDimacs.toBytes_length h.d
  have hle32 : 32 ≤ (FullHdr.toBytes h).length := by rw [FullHdr.toBytes_length]; decide
  have hlen_tot : (FullHdr.toBytes h).length ≤ 2 ^ 64 := by rw [FullHdr.toBytes_length]; decide
  have hsplit := LeanQbe.T.FC.bytes_prefix hp (FullHdr.toBytes h) 32 hle32 hlen_tot
  conv at hsplit =>
    rhs
    rw [fullHdr_toBytes_eq_d_tail, List.take_left' hlen_d, List.drop_left' hlen_d,
      show (BitVec.ofNat 64 32 : BitVec 64) = 32#64 from rfl]
  have harr_eq : array (t := i64) (hp + 32#64) (fullHdrTailWords h) =
      bytes (hp + 32#64) (bytesOf (t := i64) (fullHdrTailWords h)) := by
    funext m; exact propext ⟨fun hm => (array_eq_bytesOf (t := i64) _ _ hfit_tail hm).symm,
      fun hm => hm ▸ array_bytes (t := i64) _ _ hfit_tail⟩
  rw [harr_eq]
  change bytes hp (FullHdr.toBytes h) = _
  exact hsplit

/-! ## 2. Pure `KittenInv`, Trail, Refutation, & Clause-Addition Lemmas -/

public theorem kittenHdr_mv32_eq {cap : Nat} (hge : kittenMinScr ≤ cap) :
    (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32 = (kittenLayoutOfCap cap).mv32 := by
  have hb := (kittenMaxVars_bounds hge).2.1
  unfold KittenLayout.mv32 kittenLayoutOfCap; dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem kittenSetStatus_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (st' : BitVec 32) :
    KittenInv L P { ks with status := st' } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem kittenSetIncons_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hunsat : ∀ β, ¬ P β) :
    KittenInv L P { ks with incons := 1#32 } :=
  kittenInv_cast hinv { hinv.shapes with } (h9 := Or.inr fun _ => hunsat)

public theorem kittenLitsBounded_mono {M1 M2 : Nat} {ks : KittenState} (hle : M1 ≤ M2)
    (h : KittenLitsBounded M1 ks) : KittenLitsBounded M2 ks :=
  ⟨fun cid hc l hl => Nat.lt_of_lt_of_le (h.1 cid hc l hl) (by omega),
   fun w hw => Nat.lt_of_lt_of_le (h.2 w hw) (by omega)⟩

public theorem kittenTailEq_of_watchStep {L : KittenLayout} {ks : KittenState}
    (cid l0 l1 : BitVec 32) (hl0 : l0.toNat < 2 * ks.nv.toNat)
    (hl1 : l1.toNat < 2 * ks.nv.toNat) :
    kittenTailEq L ks (kittenWatchStep ks cid l0 l1) := by
  refine ⟨rfl, rfl, fun v hnv _ => ?_⟩
  dsimp only [kittenWatchStep, kittenWatchStep0]
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩

public theorem kitten_arena_take2 {ar : List (BitVec 32)} {off n : Nat} {a b : BitVec 32}
    (hlen : ar.length = n) (hoff : off + 2 ≤ n) :
    ((((ar.set off a).set (off + 1) b).drop off).take 2).map BitVec.toNat =
      [a.toNat, b.toNat] := by
  have h1 : (((ar.set off a).set (off + 1) b).drop off).take 2 = [a, b] := by
    apply List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_set,
      List.length_cons, List.length_nil, hlen]; omega)
    intro k hk1 _
    have hk2 : k < 2 := by simp [List.length_take] at hk1; omega
    simp only [List.getElem_take, List.getElem_drop]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [Nat.add_zero]
      rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp [hlen]; omega)]; rfl
    · rw [List.getElem_set_self (by simp [hlen]; omega)]; rfl
  rw [h1]; rfl

public theorem kitten_trailSynced_of_lvl0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hl0 : ks.lvl = 0#32) :
    KittenTrailSynced ks := fun i hi => by
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; have := hinv.clauses.nv_le; omega
  have hl_lt := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi htrl_len)
  have hle := hinv.assign.trl_lvl_le ((ks.trl[i]?.getD 0#32).toNat / 2) (by omega)
  rw [hl0] at hle
  have ok := hinv.assign.lvl0_ok i hi (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle))
  exact ⟨ok.1, ok.2.1⟩

public theorem kitten_mem_trailDecisions_iff {ks : KittenState} {d : Nat}
    (hle : ks.trl_end.toNat ≤ ks.trl.length) :
    d ∈ kittenTrailDecisions ks ↔
      ∃ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat = d ∧
        0 < (ks.lvlArr[d / 2]?.getD 0#32).toNat ∧ ks.rsn[d / 2]?.getD 0#32 = 0xFFFFFFFF#32 := by
  unfold kittenTrailDecisions; rw [List.mem_filterMap]; constructor
  · rintro ⟨l, hl, hif⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hlt : i < ks.trl_end.toNat := by simp at hi; omega
    simp only [List.getElem_take] at hif; split at hif
    · rename_i hc; simp only [Option.some.injEq] at hif
      refine ⟨i, hlt, ?_, hif ▸ hc.1, hif ▸ hc.2⟩
      rw [List.getElem?_eq_getElem (by omega : i < ks.trl.length), Option.getD_some]; exact hif
    · simp at hif
  · rintro ⟨i, hi, hteq, hpos, hrs⟩
    have h1 : i < ks.trl.length := by omega
    refine ⟨ks.trl[i], List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; omega, by simp⟩, ?_⟩
    rw [List.getElem?_eq_getElem h1, Option.getD_some] at hteq; rw [hteq]; simp [hpos, hrs]

public theorem kitten_falsified_lvl0_entails {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hlvl0 : ks.lvl = 0#32) {l : Nat}
    (hl : l < 2 * ks.nv.toNat) (hfals : ks.vals[l]? = some 2#8) :
    (∃ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat = l ^^^ 1) ∧
      kittenSemEntails P [l ^^^ 1] := by
  obtain ⟨i, hi, hveq⟩ := (hinv.assign.vals_nz_iff_trl l hl).mp (by simp [hfals])
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; have := hinv.clauses.nv_le; omega
  have htl_lt := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi htrl_len)
  have hle := hinv.assign.trl_lvl_le ((ks.trl[i]?.getD 0#32).toNat / 2) (by omega)
  rw [hlvl0] at hle
  have hok := hinv.assign.lvl0_ok i hi (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle))
  rcases k1_lit_var_cases hveq with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, hfals] at hok; cases hok.1
  · exact ⟨⟨i, hi, h⟩, h ▸ hok.2.2⟩

public theorem kitten_conflict_unsat_lvl0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hlvl0 : ks.lvl = 0#32) {cid : Nat}
    (hcid : cid < ks.nc.toNat) (hfals : ∀ l ∈ kittenClauseLits ks cid, ks.vals[l]? = some 2#8) :
    ∀ β, ¬ P β := fun β hβ => by
  obtain ⟨l, hl, hs⟩ :=
    (clause_sat_cnfClause_iff β _).mp ((hinv.clauses.cl_wf cid hcid).2.2.2 β hβ)
  have hneg := (kitten_falsified_lvl0_entails hinv hlvl0
    ((hinv.clauses.cl_wf cid hcid).2.2.1 l hl) (hfals l hl)).2 β hβ
  exact absurd ((sat_cnfClause_singleton β l).mpr hs)
    ((sat_cnfClause_litNeg_iff β l).mp hneg)

public theorem kitten_trail_entails_assumps {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks)
    (hdec : ∀ d ∈ kittenTrailDecisions ks, d ∈ kittenAssumpLits ks)
    {β : Nat → Bool} (hP : P β) (hA : (unitsCnf (kittenAssumpLits ks)).Sat β) :
    ∀ i < ks.trl_end.toNat, (cnfClause [(ks.trl[i]?.getD 0#32).toNat]).Sat β := by
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; have := hinv.clauses.nv_le; omega
  intro i; induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi; let l := (ks.trl[i]?.getD 0#32).toNat
    rcases hinv.reasons i hi with hrsn | ⟨hr_lt, _, hoth⟩
    · by_cases hl0 : ks.lvlArr[l / 2]?.getD 0#32 = 0#32
      · exact (hinv.assign.lvl0_ok i hi hl0).2.2 β hP
      · have hpos : 0 < (ks.lvlArr[l / 2]?.getD 0#32).toNat :=
          Nat.pos_of_ne_zero fun hz => hl0 (BitVec.eq_of_toNat_eq hz)
        have hl_lt := hinv.assign.trl_lt l (kitten_mem_trailLits_of_lt hi htrl_len)
        have hrl : l / 2 < ks.rsn.length := by
          rw [hinv.shapes.rsn_len]; have := hinv.clauses.nv_le; omega
        have hrsn' : ks.rsn[l / 2]?.getD 0#32 = 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem hrl, Option.getD_some] at hrsn ⊢; exact hrsn
        exact (sat_unitsCnf_iff β (kittenAssumpLits ks)).mp hA l
          (hdec l ((kitten_mem_trailDecisions_iff htrl_len).mpr ⟨i, hi, rfl, hpos, hrsn'⟩))
    · obtain ⟨x, hx_mem, hxs⟩ := (clause_sat_cnfClause_iff β _).mp
        ((hinv.clauses.cl_wf _ hr_lt).2.2.2 β hP)
      by_cases hxl : x = l
      · rw [hxl] at hxs; exact (sat_cnfClause_singleton β l).mpr hxs
      · obtain ⟨j, hj_lt, hj_eq⟩ := hoth x hx_mem hxl
        have hjs := ih j hj_lt (Nat.lt_trans hj_lt hi); rw [hj_eq] at hjs
        exact absurd ((sat_cnfClause_singleton β x).mpr hxs)
          ((sat_cnfClause_litNeg_iff β x).mp hjs)

public theorem kitten_conflict_unsat_assumps {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hdec : ∀ d ∈ kittenTrailDecisions ks, d ∈ kittenAssumpLits ks)
    {cid : Nat} (hcid : cid < ks.nc.toNat)
    (hfals : ∀ l ∈ kittenClauseLits ks cid, ks.vals[l]? = some 2#8) :
    ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks)).Sat β := fun β hP hA => by
  obtain ⟨l, hl_mem, hls⟩ :=
    (clause_sat_cnfClause_iff β _).mp ((hinv.clauses.cl_wf cid hcid).2.2.2 β hP)
  obtain ⟨i, hi, hieq⟩ := kitten_falsified_to_trail hinv.assign hsync
    ((hinv.clauses.cl_wf cid hcid).2.2.1 l hl_mem) (hfals l hl_mem)
  have hts := kitten_trail_entails_assumps hinv hdec hP hA i hi; rw [hieq] at hts
  exact (sat_cnfClause_litNeg_iff β l).mp hts ((sat_cnfClause_singleton β l).mpr hls)

public theorem kitten_falsified_assump_unsat {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hdec : ∀ d ∈ kittenTrailDecisions ks, d ∈ kittenAssumpLits ks)
    {i : Nat} (hi : i < ks.nassump.toNat)
    (hfals : ks.vals[(ks.assump[i]?.getD 0#32).toNat]? = some 2#8) :
    ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks)).Sat β := fun β hP hA => by
  let a := (ks.assump[i]?.getD 0#32).toNat
  have hlen : ks.nassump.toNat ≤ ks.assump.length := by
    rw [hinv.shapes.assump_len]; exact hinv.clauses.nassump_le
  have ha_mem : a ∈ kittenAssumpLits ks := by
    unfold kittenAssumpLits; rw [List.mem_map]
    exact ⟨ks.assump[i]?.getD 0#32, List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; omega,
      by simp [List.getElem?_eq_getElem (by omega : i < ks.assump.length)]⟩, rfl⟩
  obtain ⟨j, hj, hjeq⟩ :=
    kitten_falsified_to_trail hinv.assign hsync (hinv.clauses.assump_ok i hi) hfals
  have hts := kitten_trail_entails_assumps hinv hdec hP hA j hj; rw [hjeq] at hts
  exact (sat_cnfClause_litNeg_iff β a).mp hts
    ((sat_unitsCnf_iff β (kittenAssumpLits ks)).mp hA a ha_mem)

public theorem kittenInit_finish_inv {E : KittenSub} (hE : E.Valid) {nv : BitVec 32}
    {st : KittenState} (hsh : st.ShapesOk E) (hnv_le : nv.toNat ≤ E.effV)
    (e_nv : st.nv = nv) (e_nc : st.nc = 0#32) (e_lvl : st.lvl = 0#32)
    (e_prop : st.prop = 0#32) (e_te : st.trl_end = 0#32) (e_un : st.unass = nv)
    (e_ac : st.acap = BitVec.ofNat 32 E.acap) (e_mv : st.max_v = E.mv32)
    (e_mo : st.max_orig = BitVec.ofNat 32 E.maxOrig) (e_mc : st.max_cl = E.mc32)
    (e_al : st.alen = 0#32) (e_in : st.incons = 0#32) (e_na : st.nassump = 0#32)
    (e_nk : st.nkl = 0#32) (e_nn : st.nana = 0#32)
    (hvars : ∀ v < nv.toNat, st.lvlArr[v]? = some 0#32 ∧ st.rsn[v]? = some 0xFFFFFFFF#32 ∧
      st.flags[v]? = some 0#32)
    (hlits : ∀ l < 2 * nv.toNat, st.vals[l]? = some 0#8 ∧ st.whead[l]? = some 0xFFFFFFFF#32) :
    (∀ P, KittenInv E.cap P st) ∧ KittenTrailSynced st := by
  refine ⟨fun P => kittenInv_of_sub hE hsh ?_ ?_ ?_ (fun i hi => by rw [e_te] at hi; simp at hi),
    fun i hi => by rw [e_te] at hi; simp at hi⟩
  · refine ⟨e_ac, e_mv, e_mo, e_mc, e_nv ▸ hnv_le, by simp [e_nc], by simp [e_al],
      by simp [e_na], by simp [e_nk], by simp [e_nn], fun _ hc => by simp [e_nc] at hc,
      fun _ _ _ hc => by simp [e_nc] at hc, fun hi => absurd e_in hi,
      fun _ hi => by simp [e_na] at hi, fun v hv => by
        rw [e_nv] at hv; rw [(hvars v hv).2.2, Option.getD_some]; decide⟩
  · refine ⟨List.replicate (2 * nv.toNat) [], by simp [e_nv], by simp [List.flatten_replicate_nil],
      fun l hl => by
        rw [e_nv] at hl; rw [(hlits l hl).2, Option.getD_some]; simp [hl, KittenWChain.nil],
      fun l hl w hw => by rw [e_nv] at hl; simp [hl] at hw⟩
  · refine ⟨by simp [e_te], by simp [e_prop, e_te], by simp [e_un, e_te, e_nv],
      fun l hl => by rw [e_nv] at hl; rw [(hlits l hl).1]; left; rfl,
      fun l hl => by
        rw [e_nv] at hl; have hnl : l ^^^ 1 < 2 * nv.toNat := by
          rcases k1_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [(hlits l hl).1, (hlits (l ^^^ 1) hnl).1]; simp,
      fun l hl => by rw [e_nv] at hl; rw [(hlits l hl).1]; simp [e_te],
      by unfold kittenTrailLits; simp [e_te], fun l hl => by
        unfold kittenTrailLits at hl; simp [e_te] at hl,
      fun v hv => by rw [e_nv] at hv; rw [(hvars v hv).1, e_lvl]; simp,
      fun v hv _ => by rw [e_nv] at hv; rw [(hvars v hv).1, (hvars v hv).2.1]; exact ⟨rfl, rfl⟩,
      fun _ _ _ hj => by simp [e_te] at hj, fun _ _ _ hi => by simp [e_te] at hi,
      fun _ hi => by simp [e_te] at hi⟩

public theorem kittenAddClause_ge2_preserves {E : KittenSub} (hE : E.Valid)
    {P : (Nat → Bool) → Prop} {ks : KittenState} {ar xs : List (BitVec 32)} {sz : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hsz2 : 2 ≤ sz.toNat) (hsz_max : sz.toNat < 2 ^ 28)
    (hsz_xs : sz.toNat ≤ xs.length) (hfit : ks.alen.toNat + sz.toNat ≤ E.acap)
    (har_len : ar.length = E.acap) (har_old : ∀ j < ks.alen.toNat, ar[j]? = ks.arena[j]?)
    (har_new : ∀ j < sz.toNat, ar[ks.alen.toNat + j]? = xs[j]?)
    (hxlits : ∀ j < sz.toNat, (xs[j]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hent : kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat)) :
    let stM : KittenState :=
      { ks with
        arena := ar
        alen := ks.alen + sz
        clOff := ks.clOff.set ks.nc.toNat ks.alen
        clSz := ks.clSz.set ks.nc.toNat sz
        nc := ks.nc + 1#32 }
    let ks' := kittenWatchStep stM ks.nc (xs[0]'(by omega)) (xs[1]'(by omega))
    KittenInv E.cap P ks' ∧ KittenTrailSynced ks' ∧ ks'.lvl = ks.lvl ∧ ks'.nv = ks.nv ∧
    ks'.nassump = ks.nassump ∧ ks'.assump = ks.assump ∧ ks'.trl_end = ks.trl_end ∧
    ks'.unass = ks.unass ∧ ks'.incons = ks.incons ∧
    (∀ M, (∀ j < sz.toNat, (xs[j]?.getD 0#32).toNat < 2 * M) →
      KittenLitsBounded M ks → KittenLitsBounded M ks') := by
  intro stM ks'
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv; have hcl := kittenInv_clauses_at hE hinv hmv
  have hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 := by bv_omega
  have hal1 : (ks.alen + sz).toNat = ks.alen.toNat + sz.toNat := by
    unfold dimacsBound at *; bv_omega
  have hshM : stM.ShapesOk E :=
    { hsh with
      clOff_len := by dsimp only [stM]; simp [hsh.clOff_len]
      clSz_len := by dsimp only [stM]; simp [hsh.clSz_len]
      arena_len := har_len }
  have hcl_old : ∀ c < ks.nc.toNat, kittenClauseOff stM c = kittenClauseOff ks c ∧
      kittenClauseSize stM c = kittenClauseSize ks c ∧
      kittenClauseLits stM c = kittenClauseLits ks c := fun c hc => by
    have hoff : kittenClauseOff stM c = kittenClauseOff ks c := by
      unfold kittenClauseOff; dsimp only [stM]; rw [List.getElem?_set_ne (by omega)]
    have hszc : kittenClauseSize stM c = kittenClauseSize ks c := by
      unfold kittenClauseSize; dsimp only [stM]; rw [List.getElem?_set_ne (by omega)]
    have hwf := hcl.cl_wf c hc
    refine ⟨hoff, hszc, by
      unfold kittenClauseLits; rw [hoff, hszc]; dsimp only [stM]; congr 1
      apply List.ext_getElem (by simp [List.length_take, List.length_drop, har_len, hsh.arena_len])
      intro k hk1 _
      have hk_sz : k < kittenClauseSize ks c := by simp [List.length_take] at hk1; omega
      have := hcl.alen_le; have := hsh.arena_len
      simp only [List.getElem_take, List.getElem_drop]
      have hg := har_old (kittenClauseOff ks c + k) (by have := hwf.2.1; omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
      exact Option.some.inj hg⟩
  have hnew_off : kittenClauseOff stM ks.nc.toNat = ks.alen.toNat := by
    unfold kittenClauseOff; dsimp only [stM]
    rw [List.getElem?_set_self (by rw [hsh.clOff_len]; exact hnc_lt), Option.getD_some]
  have hnew_sz : kittenClauseSize stM ks.nc.toNat = sz.toNat := by
    unfold kittenClauseSize; dsimp only [stM]
    rw [List.getElem?_set_self (by rw [hsh.clSz_len]; exact hnc_lt), Option.getD_some]
  have hnew_lits : kittenClauseLits stM ks.nc.toNat = (xs.take sz.toNat).map BitVec.toNat := by
    unfold kittenClauseLits; rw [hnew_off, hnew_sz]; dsimp only [stM]; congr 1
    apply List.ext_getElem (by simp [List.length_take, List.length_drop, har_len]; omega)
    intro k hk1 _; have hk_sz : k < sz.toNat := by simp [List.length_take] at hk1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have hg := har_new k hk_sz
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  have hclM : KittenClausesOk E P stM := by
    refine ⟨hcl.acap_eq, hcl.max_v_eq, hcl.max_orig_eq, hcl.max_cl_eq, hcl.nv_le,
      by dsimp only [stM]; rw [hnc1]; omega, by dsimp only [stM]; rw [hal1]; exact hfit,
      hcl.nassump_le, hcl.nkl_le, hcl.nana_le, fun cid hc => ?_, fun c1 c2 h12 h2 => ?_,
      hcl.incons_ok, hcl.assump_ok, hcl.flags_clean⟩
    · dsimp only [stM] at hc ⊢; rw [hnc1] at hc; rw [hal1]
      by_cases hcid : cid = ks.nc.toNat
      · subst hcid; rw [hnew_off, hnew_sz, hnew_lits]
        refine ⟨hsz2, Nat.le_refl _, fun l hl => ?_, hent⟩
        rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have hj_sz : j < sz.toNat := by simp [List.length_take] at hj; omega
        have hxj := hxlits j hj_sz; simp only [List.getElem_take]
        rwa [List.getElem?_eq_getElem (by omega : j < xs.length), Option.getD_some] at hxj
      · obtain ⟨ho, hs, hl⟩ := hcl_old cid (by omega); rw [ho, hs, hl]
        have hw := hcl.cl_wf cid (by omega); exact ⟨hw.1, by omega, hw.2.2.1, hw.2.2.2⟩
    · dsimp only [stM] at h2; rw [hnc1] at h2
      have ho1 := hcl_old c1 (by omega); rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = ks.nc.toNat
      · subst h2e; rw [hnew_off]; exact (hcl.cl_wf c1 (by omega)).2.1
      · rw [(hcl_old c2 (by omega)).1]; exact hcl.cl_mono c1 c2 h12 (by omega)
  have hwM : KittenWatchesOk stM := by
    obtain ⟨chains, hlen, hnd, hwc, hbnd⟩ := hinv.watches
    refine ⟨chains, hlen, hnd, hwc, fun l hl w hw => ?_⟩
    obtain ⟨_, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
    have ho := hcl_old (w / 2) (by omega); have hwf := hcl.cl_wf (w / 2) (by omega)
    have har_get : ∀ off < 2, stM.arena[kittenClauseOff ks (w / 2) + off]? =
        ks.arena[kittenClauseOff ks (w / 2) + off]? := fun off hoff =>
      har_old _ (by omega)
    refine ⟨by dsimp only [stM]; rw [hnc1]; omega, by rw [ho.2.1]; exact hw2,
      by rw [ho.1, har_get (w % 2) (Nat.mod_lt _ (by decide))]; exact hw3,
      hw4, by rw [ho.2.2]; exact hw5, by rw [ho.2.1]; exact hw6, fun h2 => by
        rw [ho.2.1] at h2; rw [ho.1, har_get (w % 2 ^^^ 1) (by
          rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h])]
        exact hw7 h2⟩
  have hl_lt : ∀ j (hj : j < 2), (xs[j]'(by omega)).toNat < 2 * stM.nv.toNat ∧
      (xs[j]'(by omega)).toNat ∈ kittenClauseLits stM ks.nc.toNat := fun j hj =>
    ⟨by
       have h0 := hxlits j (by omega)
       rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0; exact h0,
     by rw [hnew_lits, List.mem_map]; exact ⟨xs[j]'(by omega),
          List.mem_take_iff_getElem.mpr ⟨j, by omega, by simp⟩, rfl⟩⟩
  have hw' : KittenWatchesOk ks' :=
    kittenWatchStep_preserves_watches hE hshM hwM (by dsimp only [stM]; rw [hnc1]; omega)
      (by dsimp only [stM]; rw [hnc1]; omega) hcl.nv_le (hl_lt 0 (by decide)).1
      (hl_lt 1 (by decide)).1 (by rw [hnew_sz]; exact hsz2) (hl_lt 0 (by decide)).2
      (hl_lt 1 (by decide)).2
      (by rw [hnew_off]; have h0 := har_new 0 (by omega); rw [Nat.add_zero] at h0
          dsimp only [stM]; rw [h0, List.getElem?_eq_getElem (by omega), Option.getD_some])
      (by rw [hnew_off]; dsimp only [stM]
          rw [har_new 1 (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some])
      (fun chains hclen _ hwc => by
        obtain ⟨ch0, h0len, _, h0wc, h0bnd⟩ := hinv.watches
        have hcheq : chains = ch0 := List.ext_getElem (by rw [hclen, h0len]) fun x hx1 hx2 => by
          have hc1 := hwc x (by omega); have hc2 := h0wc x (by omega)
          rw [List.getElem?_eq_getElem hx1, Option.getD_some] at hc1
          rw [List.getElem?_eq_getElem hx2, Option.getD_some] at hc2
          exact k1_wchain_unique (by rw [hsh.wnext_len]; omega) hc1 hc2
        rw [hcheq]; constructor <;> intro hmem <;>
          (obtain ⟨ch, hch_m, hw_m⟩ := List.mem_flatten.mp hmem
           obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hch_m
           have := h0bnd x (by omega) _ (by simpa [List.getElem?_eq_getElem hx] using hw_m); omega))
  have hreM : KittenReasonOk stM := fun i hi => by
    rcases hinv.reasons i hi with hnone | ⟨hr_lt, hmem, hoth⟩
    · exact Or.inl hnone
    · right; rw [(hcl_old _ hr_lt).2.2]; dsimp only [stM]; rw [hnc1]
      exact ⟨by omega, hmem, hoth⟩
  have hlb' : ∀ M, (∀ j < sz.toNat, (xs[j]?.getD 0#32).toNat < 2 * M) →
      KittenLitsBounded M ks → KittenLitsBounded M ks' := fun M hxsM hM => by
    have hxs1 : 1 < xs.length := by omega
    have eK_nc : ks'.nc = ks.nc + 1#32 := rfl
    have eK_lits : ∀ c, kittenClauseLits ks' c = kittenClauseLits stM c := fun _ => rfl
    constructor
    · intro cid hcid l hl; rw [eK_nc, hnc1] at hcid; rw [eK_lits] at hl
      by_cases hc : cid = ks.nc.toNat
      · subst hc; rw [hnew_lits, List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have hj' : j < sz.toNat := by simp [List.length_take] at hj; omega
        have hx := hxsM j hj'; simp only [List.getElem_take]
        rwa [List.getElem?_eq_getElem (by omega : j < xs.length), Option.getD_some] at hx
      · rw [(hcl_old cid (by omega)).2.2] at hl; exact hM.1 cid (by omega) l hl
    · intro w hw; rw [eK_nc, hnc1] at hw
      have hw0 := k1_bv32_cid_w0 hnc_lt (by omega)
      have hw1 := k1_bv32_cid_w1 hnc_lt (by omega)
      let bf : BitVec 32 :=
        if (stM.clSz[ks.nc.toNat]?.getD 0#32).toNat = 2 then 0x80000000#32 else 0#32
      have hwb_eq : ks'.wblit = (ks.wblit.set (2 * ks.nc.toNat) ((xs[1]'(by omega)) ||| bf)).set
          (2 * ks.nc.toNat + 1) ((xs[0]'(by omega)) ||| bf) := by
        dsimp only [ks', kittenWatchStep, kittenWatchStep0, bf]; rw [hw0.1, hw1.1]
      have hbf_m : ∀ j (hj : j < 2),
          (((xs[j]'(by omega)) ||| bf) &&& 0x7FFFFFFF#32).toNat < 2 * M := fun j hj => by
        have hlt2 := hxlits j (by omega)
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlt2
        have hxM := hxsM j (by omega)
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hxM
        have hlt31 : (xs[j]'(by omega)).toNat < 2 ^ 31 := by have := hcl.nv_le; omega
        dsimp only [bf]; split
        · rw [(k1_bv32_or_bin_mask hlt31).1]; exact hxM
        · rw [BitVec.or_zero, (k1_bv32_lt31_and_mask hlt31).1]; exact hxM
      rw [hwb_eq]
      by_cases h1 : w = 2 * ks.nc.toNat + 1
      · subst h1
        rw [List.getElem?_set_self (by simp [hsh.wblit_len]; omega), Option.getD_some]
        exact hbf_m 0 (by decide)
      · rw [List.getElem?_set_ne (Ne.symm h1)]
        by_cases h0 : w = 2 * ks.nc.toNat
        · subst h0
          rw [List.getElem?_set_self (by rw [hsh.wblit_len]; omega), Option.getD_some]
          exact hbf_m 1 (by decide)
        · rw [List.getElem?_set_ne (Ne.symm h0)]; exact hM.2 w (by omega)
  exact ⟨kittenInv_of_sub hE (kittenWatchStep_preserves_shapes hshM _ _ _)
    (kittenWatchStep_clausesOk hclM _ _ _) hw'
    (kittenWatchStep_assignOk (kittenBaseAssignOk_cast hinv.assign) _ _ _)
    (kittenWatchStep_reasonOk hreM _ _ _),
    kittenWatchStep_trailSynced (kittenTrailSynced_cast hsync) _ _ _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlb'⟩

/-! ## 3. Full-Strength `FullMem`-Free Pre/Post Bundles for `init`, `add_clause`, `solve` -/

/-- Full-strength `FullMem`-free postcondition bundle for `kitten_init(hp, nv)`. -/
public structure KittenInitFullPost (h : FullHdr) (nv : BitVec 32)
    (gu scr gu' scr' : List (BitVec 32)) : Prop where
  gu_len : gu'.length = 64
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  gu_other : ∀ i < 64, i ≠ 33 → gu'[i]? = gu[i]?
  hw_eq_max : nv.toNat =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v.toNat →
    gu'[33]? = some 0#32
  hw_lt_max : nv.toNat <
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v.toNat →
    gu'[33]? = some 0xFFFFFFFF#32 ∨ nv.toNat ≤ (gu'[33]?.getD 0#32).toNat
  hwmClean : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  inv : ∀ P, KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = nv
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc = 0#32
  lvl_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl = 0#32
  prop_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').prop = 0#32
  te_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').trl_end = 0#32
  unass_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').unass = nv
  incons_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').incons = 0#32
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32
  status_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').status = 0#32
  open_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').openCnt = 0#32
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq = 0#32

/-- Full-strength `FullMem`-free precondition bundle for `kitten_add_clause(hp, lits_ptr, sz)`. -/
public structure KittenAddClauseFullPre (P : (Nat → Bool) → Prop) (cap : BitVec 64)
    (pScr pGu : BitVec 64) (hdrTail : List (BitVec 64))
    (gu scr xs : List (BitVec 32)) (sz : BitVec 32) : Prop where
  hdr_len : hdrTail.length = 140
  hdr_gu : hdrTail[50]? = some pGu
  hdr_scr : hdrTail[111]? = some pScr
  hdr_cap : hdrTail[112]? = some cap
  scr_ge : kittenMinScr ≤ cap.toNat
  scr_lt : cap.toNat < dimacsBound
  gu_len : gu.length = 64
  scr_len : scr.length = cap.toNat
  inv : KittenInv (kittenLayoutOfCap cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr)
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr)
  lvl_zero : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).lvl = 0#32
  sz_le : sz.toNat ≤ xs.length
  sz_lt : sz.toNat < 2 ^ 28
  xs_lt : ∀ i < sz.toNat,
    (xs[i]?.getD 0#32).toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).nv.toNat
  entails : kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat)
  hwmClean : KittenHwmClean (kittenLayoutOfCap cap.toNat) (gu[33]?.getD 0#32)
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr)

/-- Full-strength `FullMem`-free postcondition bundle for `kitten_add_clause(hp, lits_ptr, sz)`. -/
public structure KittenAddClauseFullPost (P : (Nat → Bool) → Prop) (cap : BitVec 64)
    (gu scr xs gu' scr' : List (BitVec 32)) (sz : BitVec 32) (ok : Bool) : Prop where
  gu_len : gu'.length = 64
  scr_len : scr'.length = cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap cap.toNat).k6Base, scr'[i]? = scr[i]?
  gu_other : ∀ i < 64, i ≠ 33 → gu'[i]? = gu[i]?
  hwmClean : KittenHwmClean (kittenLayoutOfCap cap.toNat) (gu'[33]?.getD 0#32)
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr')
  inv : KittenInv (kittenLayoutOfCap cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr')
  lvl_zero : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').lvl = 0#32
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).nv
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr)
  false_eq : ok = false →
    kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr' =
      kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr
  ge2_pres : 2 ≤ sz.toNat →
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').trl_end =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).trl_end ∧
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').prop =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).prop ∧
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').unass =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).unass ∧
    (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr').incons =
      (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).incons
  lits_bounded : ∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
    KittenLitsBounded M (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr) →
    (∀ l ∈ kittenTrailLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr), l < 2 * M) →
    KittenLitsBounded M (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr') ∧
    (∀ l ∈ kittenTrailLits (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr'), l < 2 * M)
  hwm_mono :
    (gu[33]? = some 0xFFFFFFFF#32 ∧ gu'[33]? = some 0xFFFFFFFF#32) ∨
    (gu[33]? ≠ some 0xFFFFFFFF#32 ∧ gu'[33]? ≠ some 0xFFFFFFFF#32 ∧
      (gu[33]?.getD 0#32).toNat ≤ (gu'[33]?.getD 0#32).toNat ∧
      (gu'[33]?.getD 0#32).toNat ≤
        (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).max_v.toNat ∧
      ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ (gu'[33]?.getD 0#32).toNat)

/-- Full-strength `FullMem`-free precondition bundle for `kitten_solve(hp, tick_lim)`. -/
public structure KittenSolveFullPre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scr_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)

/-- Full-strength `FullMem`-free postcondition bundle for `kitten_solve(hp, tick_lim)`. -/
public structure KittenSolveFullPost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) (r fuel' : BitVec 64) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  fuel_le : fuel'.toNat ≤ h.fuel.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  tail_eq : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq
  res_dom : r = 0#64 ∨ r = 10#64 ∨ r = 20#64
  incons_det :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvl = 0#32 ∧
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 →
    r = 20#64
  unsat_ok : r = 20#64 → ∀ β, P β →
    ¬ (unitsCnf (kittenAssumpLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))).Sat β

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
