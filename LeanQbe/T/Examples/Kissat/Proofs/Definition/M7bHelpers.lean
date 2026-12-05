/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_fallback
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith

/-!
# Shared FrameCalc Helpers & Framed Specs for DM7b (`Proofs.Definition.M7bHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.

Provides:
1. Header byte-view ↔ `array64 (hp + 32) m7bHdrWords` split/fuel lemmas for
   `defKittenSolveFallbackSpec`.
2. `array (t := i32)` split/append lemmas at `k6Base = 1096` (`4384` bytes).
3. Abstract `DefEntryOps`, `DefUnitFrameOps`, `DefUnitPostOps`, `DefGatesPostOps`, and framed
   contracts (`defCertifyUnitSpecWith`, `findDefinitionFallbackSpecWith`,
   `findGatesFallbackSpecWith`) plus `m7bGatesCallFrame` / `defFromGatesFrame` adapters.
4. `K6ScanInv`, `TmkScanInv`, `DefUnitExt` length/cfg preservation, and pure `BitVec`/`List`
   lemmas for `kissat_find_definition_fallback` and `kissat_find_gates_fallback`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Header Tail View (`FullHdr.At hp` ↔ `h.d.At hp ⋆ array64 (hp + 32)`) -/

private def m7bHdrChunkA (h : FullHdr) : List (BitVec 64) :=
  [ h.arena_cap, h.wcap, h.arena_len, h.wlen, h.values, h.mark, h.level, h.reason, h.trail,
    h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits, h.trail_end, h.propagated,
    h.cur_level, h.fuel, h.confl_ref, h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score, h.phases,
    h.min_stk, h.min_clr, h.heap_len, h.scinc, h.min_depth, h.min_clr_len, h.min_clr_full,
    h.rel_period, h.rel_limit, h.rel_wait ]

private def m7bHdrChunkB (h : FullHdr) : List (BitVec 64) :=
  [ h.rel_u, h.rel_v, h.rel_trigger, h.conflicts, h.learned_lits, h.min_removed, h.trail_pos,
    h.q_prev, h.q_next, h.q_stamp, h.phases_target, h.phases_best, h.wsort, h.shrink_stk,
    h.red_refs, h.glue_used, h.red_cap, h.delayed_cap, h.delayed_len, h.wusable, h.arena_garbage,
    h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
    h.confl_type, h.confl_lit0, h.confl_lit1, h.stable, h.switched, h.mode_count,
    h.mode_confl_lim, h.mode_tick_lim ]

private def m7bHdrChunkC (h : FullHdr) : List (BitVec 64) :=
  [ h.mode_saved_ticks, h.search_ticks, h.q_first, h.q_last, h.q_search_idx, h.q_search_stamp,
    h.q_cur_stamp, h.target_assigned, h.best_assigned, h.rephase_limit, h.rephased,
    h.reduce_limit, h.reductions, h.tier1, h.tier2, h.restarts, h.restart_limit,
    h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.oom, h.max_vars,
    h.cur_vars, h.bva_cap, h.unassigned, h.flags, h.lit_mark, h.repr, h.sim_sig, h.frame_trail,
    h.frame_dec, h.work_stk1, h.work_stk2, h.tarjan_mark ]

private def m7bHdrChunkD (h : FullHdr) : List (BitVec 64) :=
  [ h.tarjan_reach, h.walk_vals, h.walk_best, h.extend_stk, h.extend_cap, h.extend_len,
    h.scratch_buf, h.scratch_cap, h.last_learned, h.rng_state, h.chrono_levels, h.otfs_cnt,
    h.eager_sub_cnt, h.probe_limit, h.probings, h.elim_limit, h.eliminations, h.elim_bound,
    h.dense_mode, h.inconsistent, h.iterating, h.hbr_cnt, h.trans_cnt, h.viv_cnt, h.subst_cnt,
    h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt, h.bva_cnt, h.walk_cnt_stat, h.fwd_sub_cnt,
    h.fwd_str_cnt, h.ant_sz, h.res_sz ]

public def m7bHdrWords (h : FullHdr) : List (BitVec 64) :=
  m7bHdrChunkA h ++ (m7bHdrChunkB h ++ (m7bHdrChunkC h ++ m7bHdrChunkD h))

public theorem m7bHdrWords_len (h : FullHdr) : (m7bHdrWords h).length = hdrTailLen := by
  simp only [m7bHdrWords, m7bHdrChunkA, m7bHdrChunkB, m7bHdrChunkC, m7bHdrChunkD,
    List.length_append, List.length_cons, List.length_nil, hdrTailLen]

public theorem m7bHdrWords_fuel (h : FullHdr) :
    (m7bHdrWords h)[hdrFuelIdx]?.getD 0#64 = h.fuel := by
  rfl

public theorem m7bHdrWords_set_fuel (h : FullHdr) (fuel' : BitVec 64) :
    m7bHdrWords (h.set_fuel fuel') = (m7bHdrWords h).set hdrFuelIdx fuel' := by
  cases h
  rfl

private theorem fullHdr_toBytes_m7bHdrWords (h : FullHdr) :
    FullHdr.toBytes h = h.d.toBytes ++ bytesOf (t := i64) (m7bHdrWords h) := by
  unfold FullHdr.toBytes KissatDimacs.toBytes m7bHdrWords m7bHdrChunkA m7bHdrChunkB
    m7bHdrChunkC m7bHdrChunkD bytesOf toBits Ty.bytes Ty.size i64
  simp only [List.append_assoc]; rfl

public theorem m7bHdrAt_eq_dimacs_array64 (hp : BitVec 64) (h : FullHdr) :
    Eq (h.At hp) = (Eq (h.d.At hp) ⋆ array64 (hp + 32) (m7bHdrWords h)) := by
  have hfit : 8 * (m7bHdrWords h).length ≤ 2 ^ 64 := by rw [m7bHdrWords_len]; decide
  have hlen_d := KissatDimacs.toBytes_length h.d
  have hsplit := FC.bytes_prefix hp (FullHdr.toBytes h) 32
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; decide)
  rw [fullHdr_toBytes_m7bHdrWords, List.take_left' hlen_d, List.drop_left' hlen_d,
    show (BitVec.ofNat 64 32 : BitVec 64) = 32 from rfl] at hsplit
  rw [show Eq (h.At hp) = bytes hp (FullHdr.toBytes h) from rfl, fullHdr_toBytes_m7bHdrWords,
    hsplit, show bytes hp h.d.toBytes = Eq (h.d.At hp) from rfl, array64_eq_array]
  congr 1; funext m; apply propext; constructor
  · intro hm; have hb := array_bytes (t := i64) (hp + 32) (m7bHdrWords h) hfit
    change (bytesOf (t := i64) (m7bHdrWords h)).At (hp + 32) = m at hm; rwa [hm] at hb
  · intro hm; exact (array_eq_bytesOf (t := i64) (hp + 32) _ hfit hm).symm

public theorem m7bHdrAt_set_fuel (hp : BitVec 64) (h : FullHdr) (fuel' : BitVec 64) :
    Eq ((h.set_fuel fuel').At hp) =
      (Eq (h.d.At hp) ⋆ array64 (hp + 32) ((m7bHdrWords h).set hdrFuelIdx fuel')) := by
  rw [m7bHdrAt_eq_dimacs_array64, m7bHdrWords_set_fuel]
  have hd : (h.set_fuel fuel').d = h.d := by cases h; rfl
  rw [hd]

/-! ## 2. `scratch_buf` Split / Merge at `k6Base = 1096` -/

private theorem array_i32_isArray : IsArray 4 (cell (t := i32)) (array (t := i32)) :=
  FC.array_isArray i32 4 rfl

public theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array_i32_isArray.append, List.length_take_of_le hk]

public theorem array_i32_append (a : BitVec 64) (pre suf : List (BitVec 32)) :
    array (t := i32) a (pre ++ suf) =
      (array (t := i32) a pre ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * pre.length)) suf) :=
  array_i32_isArray.append a pre suf

public theorem array_i32_k6_split (a : BitVec 64) (scr : List (BitVec 32))
    (hk : k6Base ≤ scr.length) :
    array (t := i32) a scr =
      (array (t := i32) a (scr.take k6Base) ⋆
        array (t := i32) (a + 4384#64) (scr.drop k6Base)) := by
  simpa [k6Base] using array_i32_split_at a scr k6Base hk

public theorem array_i32_k6_join (a : BitVec 64) (pre slab : List (BitVec 32))
    (hpre : pre.length = k6Base) :
    (array (t := i32) a pre ⋆ array (t := i32) (a + 4384#64) slab) =
      array (t := i32) a (pre ++ slab) := by
  rw [array_i32_append, hpre]; rfl

public theorem list_set_lt_append {α : Type _} {pre suf : List α} {k : Nat} (v : α)
    (hk : k < pre.length) :
    (pre.set k v) ++ suf = (pre ++ suf).set k v := by
  rw [List.set_append_left _ _ hk]

public theorem list_take_set_ge {α : Type _} {xs : List α} {n k : Nat} (v : α)
    (hk : n ≤ k) :
    (xs.set k v).take n = xs.take n := by
  apply List.ext_getElem?; grind [List.getElem?_take_of_lt, List.getElem?_set_ne]

public theorem list_drop_set_ge {α : Type _} {xs : List α} {n k : Nat} (v : α)
    (hn : n ≤ k) :
    (xs.set k v).drop n = (xs.drop n).set (k - n) v := by
  apply List.ext_getElem?; grind [List.getElem?_set_ne, List.getElem?_set_self]

public theorem list_getElem?_append_lt {α : Type _} {pre suf : List α} {i : Nat}
    (hi : i < pre.length) :
    (pre ++ suf)[i]? = pre[i]? :=
  List.getElem?_append_left hi

public theorem list_getElem?_append_ge {α : Type _} {pre suf : List α} {i : Nat}
    (hi : pre.length ≤ i) :
    (pre ++ suf)[i]? = suf[i - pre.length]? :=
  List.getElem?_append_right hi

/-! ## 3. Abstract Entry, Frame & Post Operations + Framed Contracts -/

/-- Operations required on an abstract occurrence-entry invariant `Entry`. -/
public structure DefEntryOps
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop) : Prop where
  to_def : ∀ {F h vs lit w}, Entry F h vs lit w → DefEntryOk F vs.arena h.cur_vars.toNat lit w
  pres_core : ∀ {F h h' vs vs' lit w},
    h'.cur_vars = h.cur_vars → h'.arena_len = h.arena_len → vs'.arena = vs.arena →
    Entry F h vs lit w → Entry F h' vs' lit w

public theorem defEntryOk_ops :
    DefEntryOps (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w) :=
  ⟨id, fun hcv _ har he => by rw [hcv, har]; exact he⟩

/-- Operations required on an abstract frame `F` for `kissat_find_definition_fallback` and
`kissat_find_gates_fallback` (`workScr` updates). -/
public structure DefUnitFrameOps
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) : Prop where
  pres_workScr : ∀ {hp h vs fuel' tmp' wsort' tmk' gu' scr' m},
    fuel'.toNat ≤ h.fuel.toNat →
    tmp'.length = h.max_vars.toNat →
    wsort'.length = 2 * h.max_vars.toNat →
    tmk'.length = 2 * h.max_vars.toNat →
    gu'.length = 64 →
    scr'.length = h.scratch_cap.toNat →
    gu'[23]? = vs.glue_used[23]? →
    F hp h vs m →
    F hp (h.set_fuel fuel')
      { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                glue_used := gu', scratch_buf := scr' } m

public theorem defUnitEmpFrame_ops :
    DefUnitFrameOps (fun _ _ _ => emp) :=
  ⟨fun _ _ _ _ _ _ _ hm => hm⟩

/-- Operations required on an abstract post-state relation `Post` for
`kissat_find_definition_fallback`. -/
public structure DefUnitPostOps
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop) : Prop where
  refl : ∀ F st, Post F st st
  trans : ∀ {F st1 st2 st3}, Post F st1 st2 → Post F st2 st3 → Post F st1 st3
  of_workScr : ∀ {F h vs fuel' tmp' wsort' tmk' gu' scr'},
    fuel'.toNat ≤ h.fuel.toNat →
    tmp'.length = h.max_vars.toNat →
    wsort'.length = 2 * h.max_vars.toNat →
    tmk'.length = 2 * h.max_vars.toNat →
    gu'.length = 64 →
    scr'.length = h.scratch_cap.toNat →
    (hgu23 : gu'[23]? = vs.glue_used[23]? := by rfl) →
    Post F (h, vs)
      (h.set_fuel fuel',
       { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                 glue_used := gu', scratch_buf := scr' })
  fuel_le : ∀ {F st1 st2}, Post F st1 st2 → st2.1.fuel.toNat ≤ st1.1.fuel.toNat

/-- Operations required on an abstract post-state relation `Post` for
`kissat_find_gates_fallback`. -/
public structure DefGatesPostOps
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop) : Prop where
  to_unit : DefUnitPostOps Post
  of_litMarkScr : ∀ {F h vs lm' scr'},
    lm'.length = 2 * h.max_vars.toNat →
    LitMarkClear lm' →
    scr'.length = h.scratch_cap.toNat →
    Post F (h, vs) (h, { vs with lit_mark := lm', scratch_buf := scr' })
  of_scr : ∀ {F h vs scr'},
    DefArrLensOk h defGatesArrs vs →
    scr'.length = h.scratch_cap.toNat →
    Post F (h, vs) (h, { vs with scratch_buf := scr' })

public theorem defUnitStep_fuel_le {F : List (List Nat)} {allowLm : Bool}
    {st1 st2 : FullHdr × ArrVals} (h : DefUnitStep F allowLm st1 st2) :
    st2.1.fuel.toNat ≤ st1.1.fuel.toNat := by
  cases h with
  | assignL0 => exact Nat.le_refl _
  | setInconsistent => exact Nat.le_refl _
  | workScr fuel' _ _ _ _ _ hf => exact hf
  | litMarkScr => exact Nat.le_refl _

public theorem defUnitExt_fuel_le {F : List (List Nat)} {allowLm : Bool}
    {st1 st2 : FullHdr × ArrVals} (h : DefUnitExt F allowLm st1 st2) :
    st2.1.fuel.toNat ≤ st1.1.fuel.toNat := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (defUnitStep_fuel_le hs) ih

public theorem defUnitStep_cfgEq {F : List (List Nat)} {allowLm : Bool}
    {st1 st2 : FullHdr × ArrVals} (h : DefUnitStep F allowLm st1 st2) :
    st1.1.CfgEq st2.1 := by
  cases h <;> rfl

public theorem defUnitExt_cfgEq {F : List (List Nat)} {allowLm : Bool}
    {st1 st2 : FullHdr × ArrVals} (h : DefUnitExt F allowLm st1 st2) :
    st1.1.CfgEq st2.1 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (defUnitStep_cfgEq hs)

public theorem defUnitStep_preserves_lens {F : List (List Nat)} {allowLm : Bool}
    {st1 st2 : FullHdr × ArrVals} {as : List ArrayFieldTag}
    (_hallow : allowLm = false → as ⊆ defUnitArrs)
    (hl : DefArrLensOk st1.1 as st1.2)
    (hs : DefUnitStep F allowLm st1 st2) :
    DefArrLensOk st2.1 as st2.2 := by
  rcases st1 with ⟨h, vs⟩
  have hcfg : h.CfgEq st2.1 := defUnitStep_cfgEq hs
  intro a ha
  have hlen := hl a ha
  rw [defArrLen_congr_hdr hcfg]
  cases hs with
  | assignL0 lit fl qp qn qs hp ps sc ph _ _ _ _ _ _ _ _ _ _ hfl hqp hqn hqs hhp hps hsc hph =>
    cases a <;> first
      | exact hlen
      | (change ((vs.values.set _ _).set _ _).length = _; simp only [List.length_set]; exact hlen)
      | (change fl.length = _; exact hfl)
      | (change (vs.level.set _ _).length = _; simp only [List.length_set]; exact hlen)
      | (change (vs.reason.set _ _).length = _; simp only [List.length_set]; exact hlen)
      | (change (vs.trail.set _ _).length = _; simp only [List.length_set]; exact hlen)
      | (change (vs.trail_pos.set _ _).length = _; simp only [List.length_set]; exact hlen)
      | (change qp.length = _; exact hqp)
      | (change qn.length = _; exact hqn)
      | (change qs.length = _; exact hqs)
      | (change hp.length = _; exact hhp)
      | (change ps.length = _; exact hps)
      | (change sc.length = _; exact hsc)
      | (change ph.length = _; exact hph)
  | setInconsistent => exact hlen
  | workScr fuel' tmp' wsort' tmk' gu' scr' _ htmp hws htmk hgu hscr _ =>
    cases a <;> first
      | exact hlen
      | (change tmp'.length = _; exact htmp)
      | (change wsort'.length = _; exact hws)
      | (change tmk'.length = _; exact htmk)
      | (change gu'.length = _; exact hgu)
      | (change scr'.length = _; exact hscr)
  | litMarkScr lm' scr' hall hlm _ hscr =>
    cases a <;> first
      | exact hlen
      | (change lm'.length = _; exact hlm)
      | (change scr'.length = _; exact hscr)

public theorem defUnitExt_preserves_lens {F : List (List Nat)} {allowLm : Bool}
    {st1 st2 : FullHdr × ArrVals} {as : List ArrayFieldTag}
    (hallow : allowLm = false → as ⊆ defUnitArrs)
    (hl : DefArrLensOk st1.1 as st1.2)
    (hext : DefUnitExt F allowLm st1 st2) :
    DefArrLensOk st2.1 as st2.2 := by
  induction hext with
  | refl => exact hl
  | tail _ hs ih => exact defUnitStep_preserves_lens hallow ih hs

public theorem defUnitExt_postOps (allowLm : Bool) :
    DefUnitPostOps (fun F st1 st2 => DefUnitExt F allowLm st1 st2) :=
  ⟨fun _ st => DefUnitExt.refl st, defUnitExt_trans,
   fun hfuel htmp hws htmk hgu hscr hgu23 =>
     defUnitExt_single (DefUnitStep.workScr _ _ _ _ _ _ hfuel htmp hws htmk hgu hscr hgu23),
   defUnitExt_fuel_le⟩

public theorem defGatesExt_postOps :
    DefGatesPostOps (fun F st1 st2 => DefUnitExt F true st1 st2) :=
  ⟨defUnitExt_postOps true,
   fun hlm_len hlm_clr hscr =>
     defUnitExt_single (DefUnitStep.litMarkScr _ _ rfl hlm_len hlm_clr hscr),
   fun {F h vs scr'} hl hscr => by
     have h1 : (h.set_fuel h.fuel, { vs with scratch_buf := scr' }) =
         (h, { vs with scratch_buf := scr' }) := by
       cases h; rfl
     rw [← h1]
     exact defUnitExt_single
       (DefUnitStep.workScr h.fuel vs.tmp_lits vs.wsort vs.tarjan_mark vs.glue_used scr'
         (Nat.le_refl _) (hl .tmp_lits (by decide)) (hl .wsort (by decide))
         (hl .tarjan_mark (by decide)) (hl .glue_used (by decide)) hscr rfl)⟩

/-- Framed contract for `kissat_def_certify_unit` (`defUnitArrs`). -/
@[expose] public def defCertifyUnitSpecWith
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (hp, _v, unit, side_off, side_cnt, side_mask, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m7DefMinCap ≤ h.scratch_cap.toNat ∧
      unit.toNat < 2 * h.cur_vars.toNat ∧
      side_cnt.toNat ≤ m8NegOff ∧ side_off.toNat + side_cnt.toNat ≤ m8PosMask ∧
      (side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
        side_mask = 4002#32 ∨ side_mask = 4066#32) ∧
      ((side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff) ∧
      (∀ i < side_cnt.toNat,
        Entry F_cur h vs unit.toNat (vs.scratch_buf[side_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Post F_cur (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        h.CfgEq h' → DefArrLensOk h' defUnitArrs vs' →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed contract for `kissat_find_definition_fallback` (`defUnitArrs`). -/
@[expose] public def findDefinitionFallbackSpecWith
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m7MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m7NegOff ∧ nn.toNat ≤ m7NegOff ∧
      (∀ i < np.toNat,
        Entry F_cur h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        Entry F_cur h vs (2 * v.toNat + 1) (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Post F_cur (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs.scratch_buf[m7NegOff + j]?) →
        (1059 < h.scratch_cap.toNat → vs'.scratch_buf[1059]? = vs.scratch_buf[1059]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q () m'

/-- Framed contract for `kissat_find_gates_fallback` (`defGatesArrs`). -/
@[expose] public def findGatesFallbackSpecWith
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGatesArrs vs ∧
      DefValsOk F_cur h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      m7MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m7NegOff ∧ nn.toNat ≤ m7NegOff ∧
      (∀ i < np.toNat,
        Entry F_cur h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        Entry F_cur h vs (2 * v.toNat + 1) (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Post F_cur (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs.scratch_buf[m7NegOff + j]?) →
        (1059 < h.scratch_cap.toNat → vs'.scratch_buf[1059]? = vs.scratch_buf[1059]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q () m'

public theorem defCertifyUnitSpecWith_le_spec :
    (defCertifyUnitSpecWith
      (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w)
      (fun F st1 st2 => DefUnitExt F false st1 st2)
      (fun _ _ _ => emp)).Le defCertifyUnitSpec := by
  rintro ⟨hp, v, unit, side_off, side_cnt, side_mask, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hunit, hsc, hsum, hm1, hm2, hent, hm, hQ⟩
  refine ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hunit, hsc, hsum, hm1, hm2, hent,
    by simpa only [sep_emp] using hm, ?_⟩
  intro ok h' vs' m' hext htmk' hscr hm'
  exact hQ ok h' vs' m' hext htmk' hscr (defUnitExt_cfgEq hext)
    (defUnitExt_preserves_lens (fun _ => List.Subset.refl _) hl hext)
    (by simpa only [sep_emp] using hm')

public theorem findDefinitionFallbackSpec_le_framed :
    findDefinitionFallbackSpec.Le
      (findDefinitionFallbackSpecWith
        (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w)
        (fun F st1 st2 => DefUnitExt F false st1 st2)
        (fun _ _ _ => emp)) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg,
    by simpa only [sep_emp] using hm, ?_⟩
  intro h' vs' m' hext htmk' hsp hsn h1059 hm'
  exact hQ h' vs' m' hext htmk' hsp hsn h1059 (by simpa only [sep_emp] using hm')

public theorem findDefinitionFallbackSpecWith_le_spec :
    (findDefinitionFallbackSpecWith
      (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w)
      (fun F st1 st2 => DefUnitExt F false st1 st2)
      (fun _ _ _ => emp)).Le findDefinitionFallbackSpec := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg,
    by simpa only [sep_emp] using hm, ?_⟩
  intro h' vs' m' hext htmk' hsp hsn h1059 hm'
  exact hQ h' vs' m' hext htmk' hsp hsn h1059 (by simpa only [sep_emp] using hm')

public theorem findGatesFallbackSpec_le_framed :
    findGatesFallbackSpec.Le
      (findGatesFallbackSpecWith
        (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w)
        (fun F st1 st2 => DefUnitExt F true st1 st2)
        defGatesEmpFrame) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hl, hv, hlm, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, F_cur, vs, R, hb, hl, hv, hlm, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg,
    by simpa only [defGatesEmpFrame, sep_emp] using hm, ?_⟩
  intro h' vs' m' hext htmk' hsp hsn h1059 hm'
  exact hQ h' vs' m' hext htmk' hsp hsn h1059
    (by simpa only [defGatesEmpFrame, sep_emp] using hm')

/-- Extra-frame wrapper adding the `10` non-`defGateCallArrs` arrays of `defGatesArrs` when
`kissat_find_gates_fallback` calls a `Deps` gate extractor. -/
@[expose] public def m7bGatesCallFrame (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun hp h vs => ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs ⋆ F hp h vs

/-- Extra-frame wrapper adding `.lit_mark` when `kissat_find_gates_fallback` calls
`kissat_find_definition_fallback`. -/
@[expose] public def defFromGatesFrame (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun hp h vs => arrAtom h .lit_mark vs ⋆ F hp h vs

public theorem defFromGatesFrame_ops {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F) : DefUnitFrameOps (defFromGatesFrame F) := by
  refine ⟨fun {hp h vs fuel' tmp' wsort' tmk' gu' scr' m} hf ht hw htm hgu hs hgu23 hm => ?_⟩
  unfold defFromGatesFrame at hm ⊢
  have hcfg : h.CfgEq (h.set_fuel fuel') := rfl
  rw [arrAtom_congr_hdr hcfg .lit_mark, arrAtom_congr_vals (by rfl)]
  exact sep_mono_r (fun _ => hF.pres_workScr hf ht hw htm hgu hs hgu23) hm

public theorem defFromGates_to_gates {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ defFromGatesFrame F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h vs ⋆ R) m := by
  have h1 : ArrSet h defGatesArrs vs = (arrAtom h .lit_mark vs ⋆ ArrSet h defUnitArrs vs) := rfl
  rw [h1]
  unfold defFromGatesFrame at hm
  framecalc

public theorem gates_to_defFromGates {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ defFromGatesFrame F hp h vs ⋆ R) m := by
  have h1 : ArrSet h defGatesArrs vs = (arrAtom h .lit_mark vs ⋆ ArrSet h defUnitArrs vs) := rfl
  rw [h1] at hm
  unfold defFromGatesFrame
  framecalc

public theorem defGatesArrs_carve_gateCall (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesArrs vs =
      (ArrSet h defGateCallArrs vs ⋆ ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs) :=
  ArrSet.carve defGateCallArrs defGateCallArrs_sub_gates defGatesArrs_nodup defGateCallArrs_nodup

public theorem gatesCall_remerge {h : FullHdr} {vs : ArrVals} {lm' : List (BitVec 8)}
    {scr' : List (BitVec 32)} :
    let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
    (ArrSet h defGateCallArrs vs' ⋆ ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs) =
      ArrSet h defGatesArrs vs' := by
  intro vs'
  have heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs), vs' a = vs a := by
    intro a ha
    have hna : a ∉ defGateCallArrs := by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    cases a <;> first | exact absurd (by decide) hna | rfl
  rw [← ArrSet.congr_vals (h := h) heq,
    ArrSet.merge defGateCallArrs defGateCallArrs_sub_gates defGatesArrs_nodup defGateCallArrs_nodup]

public theorem gatesCall_remerge_scr {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)} :
    let vs' := { vs with scratch_buf := scr' }
    (ArrSet h defGateCallArrs vs' ⋆ ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs) =
      ArrSet h defGatesArrs vs' := by
  intro vs'
  have heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs), vs' a = vs a := by
    intro a ha
    have hna : a ∉ defGateCallArrs := by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    cases a <;> first | exact absurd (by decide) hna | rfl
  rw [← ArrSet.congr_vals (h := h) heq,
    ArrSet.merge defGateCallArrs defGateCallArrs_sub_gates defGatesArrs_nodup defGateCallArrs_nodup]

public theorem findEquivGateM7SpecWith_le_emp :
    (findEquivGateM7SpecWith (m7bGatesCallFrame defGatesEmpFrame)).Le
      (findEquivGateM7SpecWith defGatesEmpFrame) := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hl, hlm, hcap, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, vs, ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs ⋆ R,
    hb, hl, hlm, hcap, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · simpa only [m7bGatesCallFrame, defGatesEmpFrame, sep_emp, sep_assoc] using hm
  · intro ok lm' scr' m'
    dsimp only
    intro hlm_len hlm_clr hscr hm'
    apply hQ ok lm' scr' m' hlm_len hlm_clr hscr
    have heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs),
        ({ vs with lit_mark := lm', scratch_buf := scr' } : ArrVals) a = vs a := by
      intro a ha
      have hna : a ∉ defGateCallArrs := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd (by decide) hna | rfl
    rw [m7bGatesCallFrame, defGatesEmpFrame, ArrSet.congr_vals heq]
    simp only [defGatesEmpFrame, sep_emp, sep_assoc] at hm' ⊢
    exact hm'

public theorem findAndGateM7SpecWith_le_emp :
    (findAndGateM7SpecWith (m7bGatesCallFrame defGatesEmpFrame)).Le
      (findAndGateM7SpecWith defGatesEmpFrame) := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hl, hlm, hcap, hlit, hln, hon, hpos, hneg, hm, hQ⟩
  refine ⟨h, vs, ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs ⋆ R,
    hb, hl, hlm, hcap, hlit, hln, hon, hpos, hneg, ?_, ?_⟩
  · simpa only [m7bGatesCallFrame, defGatesEmpFrame, sep_emp, sep_assoc] using hm
  · intro ok lm' scr' m'
    dsimp only
    intro hlm_len hlm_clr hscr hm'
    apply hQ ok lm' scr' m' hlm_len hlm_clr hscr
    have heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs),
        ({ vs with lit_mark := lm', scratch_buf := scr' } : ArrVals) a = vs a := by
      intro a ha
      have hna : a ∉ defGateCallArrs := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd (by decide) hna | rfl
    rw [m7bGatesCallFrame, defGatesEmpFrame, ArrSet.congr_vals heq]
    simp only [defGatesEmpFrame, sep_emp, sep_assoc] at hm' ⊢
    exact hm'

public theorem findIteGateM7SpecWith_le_emp :
    (findIteGateM7SpecWith (m7bGatesCallFrame defGatesEmpFrame)).Le
      (findIteGateM7SpecWith defGatesEmpFrame) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hl, hlm, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, vs, ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs ⋆ R,
    hb, hl, hlm, hcap, hv, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · simpa only [m7bGatesCallFrame, defGatesEmpFrame, sep_emp, sep_assoc] using hm
  · intro ok scr' m'
    dsimp only
    intro hscr h1059 hm'
    apply hQ ok scr' m' hscr h1059
    have heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs),
        ({ vs with scratch_buf := scr' } : ArrVals) a = vs a := by
      intro a ha
      have hna : a ∉ defGateCallArrs := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd (by decide) hna | rfl
    rw [m7bGatesCallFrame, defGatesEmpFrame, ArrSet.congr_vals heq]
    simp only [defGatesEmpFrame, sep_emp, sep_assoc] at hm' ⊢
    exact hm'

public theorem findXorGateM7SpecWith_le_emp :
    (findXorGateM7SpecWith (m7bGatesCallFrame defGatesEmpFrame)).Le
      (findXorGateM7SpecWith defGatesEmpFrame) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hl, hlm, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, vs, ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs ⋆ R,
    hb, hl, hlm, hcap, hv, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · simpa only [m7bGatesCallFrame, defGatesEmpFrame, sep_emp, sep_assoc] using hm
  · intro ok lm' scr' m'
    dsimp only
    intro hlm_len hlm_clr hscr hm'
    apply hQ ok lm' scr' m' hlm_len hlm_clr hscr
    have heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs),
        ({ vs with lit_mark := lm', scratch_buf := scr' } : ArrVals) a = vs a := by
      intro a ha
      have hna : a ∉ defGateCallArrs := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd (by decide) hna | rfl
    rw [m7bGatesCallFrame, defGatesEmpFrame, ArrSet.congr_vals heq]
    simp only [defGatesEmpFrame, sep_emp, sep_assoc] at hm' ⊢
    exact hm'

/-- Framed `defGateCallArrs` contract for `kissat_find_and_gate_fallback` parameterized by `Entry`
and `F`. -/
@[expose] public def findAndGateM7CallSpecWith
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, lit, lit_n, opp_n, ()) m Q _ =>
    let lit_off : Nat := if (lit &&& 1#32) ≠ 0#32 then gatesM7.half else 0
    let opp_off : Nat := if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM7.half
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      gatesM7.capMin ≤ h.scratch_cap.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      lit_n.toNat ≤ gatesM7.half ∧ opp_n.toNat ≤ gatesM7.half ∧
      (∀ i < lit_n.toNat,
        Entry F_cur h vs lit.toNat (vs.scratch_buf[lit_off + i]?.getD 0#32)) ∧
      (∀ j < opp_n.toNat,
        Entry F_cur h vs (lit.toNat ^^^ 1) (vs.scratch_buf[opp_off + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' gatesM7.winLo gatesM7.winHi →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defGateCallArrs` contract for `kissat_find_if_then_else_gate_fallback` parameterized
by `Entry` and `F`. -/
@[expose] public def findIteGateM7CallSpecWith
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      gatesM7Ite.capMin ≤ h.scratch_cap.toNat ∧ v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ gatesM7Ite.half ∧ nn.toNat ≤ gatesM7Ite.half ∧
      (∀ i < np.toNat,
        Entry F_cur h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        Entry F_cur h vs (2 * v.toNat + 1) (vs.scratch_buf[gatesM7Ite.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr' }
        ScrFrame vs.scratch_buf scr' gatesM7Ite.winLo gatesM7Ite.winHi →
        (gatesM7Ite.winHi = 1066 → scr'[1059]? = vs.scratch_buf[1059]?) →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defGateCallArrs` contract for `kissat_find_xor_gate` parameterized by `Entry` & `F`. -/
@[expose] public def findXorGateM7CallSpecWith
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      m7MinCap ≤ h.scratch_cap.toNat ∧ v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ m7NegOff ∧ nn.toNat ≤ m7NegOff ∧
      (∀ i < np.toNat,
        Entry F_cur h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        Entry F_cur h vs (2 * v.toNat + 1) (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' m7PosMask k6Base →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem adapt_and_m7_canon {Γ : Env}
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop} (hE : DefEntryOps Entry)
    (hAnd : Γ.Has "kissat_find_and_gate_fallback" (findAndGateM7SpecWith defGatesEmpFrame)) :
    Γ.Has "kissat_find_and_gate_fallback"
      (findAndGateM7CallSpecWith Entry (m7bGatesCallFrame defGatesEmpFrame)) := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, _, vs, R, hb, hl, hlm, hcap, hlit, hln, hon, hpos, hneg, hm, hQ⟩
  exact hAnd (hp, lit, lit_n, opp_n, ()) m Q X
    (findAndGateM7SpecWith_le_emp (hp, lit, lit_n, opp_n, ()) m Q X
      ⟨h, vs, R, hb, hl, hlm, hcap, hlit, hln, hon,
        fun i hi => (hE.to_def (hpos i hi)).1, fun j hj => (hE.to_def (hneg j hj)).1, hm, hQ⟩)

public theorem adapt_ite_m7_canon {Γ : Env}
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop} (hE : DefEntryOps Entry)
    (hIte : Γ.Has "kissat_find_if_then_else_gate_fallback"
      (findIteGateM7SpecWith defGatesEmpFrame)) :
    Γ.Has "kissat_find_if_then_else_gate_fallback"
      (findIteGateM7CallSpecWith Entry (m7bGatesCallFrame defGatesEmpFrame)) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, _, vs, R, hb, hl, hlm, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  exact hIte (hp, v, np, nn, ()) m Q X
    (findIteGateM7SpecWith_le_emp (hp, v, np, nn, ()) m Q X
      ⟨h, vs, R, hb, hl, hlm, hcap, hv, hnp, hnn,
        fun i hi => (hE.to_def (hpos i hi)).1, fun j hj => (hE.to_def (hneg j hj)).1, hm, hQ⟩)

public theorem adapt_xor_m7_canon {Γ : Env}
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop} (hE : DefEntryOps Entry)
    (hXor : Γ.Has "kissat_find_xor_gate" (findXorGateM7SpecWith defGatesEmpFrame)) :
    Γ.Has "kissat_find_xor_gate"
      (findXorGateM7CallSpecWith Entry (m7bGatesCallFrame defGatesEmpFrame)) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, _, vs, R, hb, hl, hlm, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  exact hXor (hp, v, np, nn, ()) m Q X
    (findXorGateM7SpecWith_le_emp (hp, v, np, nn, ()) m Q X
      ⟨h, vs, R, hb, hl, hlm, hcap, hv, hnp, hnn,
        fun i hi => (hE.to_def (hpos i hi)).1, fun j hj => (hE.to_def (hneg j hj)).1, hm, hQ⟩)

private theorem defUnitExt_false_lm_eq {F_cur : List (List Nat)} {st1 st2 : FullHdr × ArrVals}
    (hx : DefUnitExt F_cur false st1 st2) : st2.2.lit_mark = st1.2.lit_mark := by
  induction hx with
  | refl => rfl
  | tail _ hs ih =>
    cases hs with
    | assignL0 | setInconsistent | workScr => exact ih
    | litMarkScr _ _ hallow => exact Bool.noConfusion hallow

private theorem m7b_defUnitExt_mono_lm {F_cur : List (List Nat)} {st1 st2 : FullHdr × ArrVals}
    (hx : DefUnitExt F_cur false st1 st2) : DefUnitExt F_cur true st1 st2 := by
  induction hx with
  | refl => exact DefUnitExt.refl _
  | tail _ hs ih => exact DefUnitExt.tail ih (defUnitStep_mono_lm hs)

public theorem findDefFromGates_le_spec :
    (findDefinitionFallbackSpecWith
      (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w)
      (fun F st1 st2 => DefUnitExt F true st1 st2)
      (defFromGatesFrame defGatesEmpFrame)).Le findDefinitionFallbackSpec := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hl, hv, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine ⟨h, F_cur, vs, arrAtom h .lit_mark vs ⋆ R,
    hb, hl, hv, htmk, hcap, hv_lt, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · simpa only [defFromGatesFrame, defGatesEmpFrame, sep_emp, sep_assoc] using hm
  · intro h' vs' m' hext htmk' hsp hsn h1059 hm'
    have hext' := m7b_defUnitExt_mono_lm hext
    have hcfg : h.CfgEq h' := defUnitExt_cfgEq hext
    have hlm_val : vs'.lit_mark = vs.lit_mark := defUnitExt_false_lm_eq hext
    have hatom : arrAtom h' .lit_mark vs' = arrAtom h .lit_mark vs := by
      rw [arrAtom_congr_hdr hcfg.symm .lit_mark]
      exact arrAtom_congr_vals (a := .lit_mark) hlm_val
    apply hQ h' vs' m' hext' htmk' hsp hsn h1059
    rw [defFromGatesFrame, defGatesEmpFrame, hatom]
    simpa only [sep_emp, sep_assoc] using hm'

/-! ## 4. `K6ScanInv`, `TmkScanInv`, and Pure `BitVec` / `List` Lemmas -/

/-- Structural invariant on `scratch_buf` during `kissat_find_definition_fallback`'s
clause-extraction scan (`side = 0, 1`). -/
@[expose] public def K6ScanInv (scr : List (BitVec 32)) (cap nc alen nunits acap : Nat) : Prop :=
  scr.length = cap ∧ m7DefMinCap ≤ cap ∧ cap < dimacsBound ∧
  acap = cap - 4008 ∧ nc ≤ 128 ∧ nunits ≤ nc ∧ alen ≤ acap ∧
  ∀ cid < nc,
    let off := (scr[k6Base + k6ClOff + cid]?.getD 0#32).toNat
    let cm := scr[k6Base + k6ClMeta + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    off + sz ≤ acap ∧ (cm &&& 0x40000000#32) = 0#32

/-- Structural invariant on `tarjan_mark` and `wsort` (`exp`) during the scan. -/
@[expose] public def TmkScanInv (tmk exp : List (BitVec 32)) (mv cv nv : Nat) : Prop :=
  nv ≤ 64 ∧ nv ≤ 2 * cv ∧ tmk.length = 2 * mv ∧ exp.length = 2 * mv ∧
  (∀ ci < nv, (exp[ci]?.getD 0#32).toNat < cv) ∧
  (∀ v < cv, tmk[v]?.getD 0#32 ≠ 0#32 →
    ∃ ci < nv, exp[ci]? = some (BitVec.ofNat 32 v))

public theorem k6ScanInv_init {scr : List (BitVec 32)} {cap : Nat}
    (hlen : scr.length = cap) (hmin : m7DefMinCap ≤ cap) (hlt : cap < dimacsBound) :
    K6ScanInv scr cap 0 0 0 (cap - 4008) :=
  ⟨hlen, hmin, hlt, rfl, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _,
   fun _ h => absurd h (Nat.not_lt_zero _)⟩

public theorem k6ScanInv_set_arena {scr : List (BitVec 32)} {cap nc alen nunits acap idx : Nat}
    (h : K6ScanInv scr cap nc alen nunits acap) (hidx : 4008 ≤ idx) (v : BitVec 32) :
    K6ScanInv (scr.set idx v) cap nc alen nunits acap := by
  have := h.2.2.2.2.1; grind [K6ScanInv, k6Base, k6ClOff, k6ClMeta]

public theorem k6ScanInv_push_clause {scr : List (BitVec 32)}
    {cap nc alen nunits acap csz : Nat} {eid : BitVec 32}
    (h : K6ScanInv scr cap nc alen nunits acap)
    (hnc : nc < 128) (hcsz_pos : 1 ≤ csz) (hcsz_le : csz ≤ 100)
    (halen : alen + csz ≤ acap) :
    let scr1 := scr.set (k6Base + k6ClOff + nc) (BitVec.ofNat 32 alen)
    let scr2 := scr1.set (k6Base + k6ClMeta + nc) (BitVec.ofNat 32 csz)
    let scr3 := scr2.set (k6Base + k6ClAux + nc) eid
    K6ScanInv scr3 cap (nc + 1) (alen + csz) nunits acap ∧
    K6ScanInv (scr3.set (k6Base + 2656 + nunits) (BitVec.ofNat 32 nc))
      cap (nc + 1) (alen + csz) (nunits + 1) acap := by
  intro scr1 scr2 scr3
  have _ := hcsz_pos
  rcases h with ⟨hscr, hmin, hcap, hacap, _, hnu, hal, hcl⟩
  have hd : dimacsBound = 2 ^ 28 := rfl; have hm : m7DefMinCap = 8192 := rfl
  have h3 : K6ScanInv scr3 cap (nc + 1) (alen + csz) nunits acap := by
    refine ⟨by simp [scr3, scr2, scr1, hscr], hmin, hcap, hacap, by omega, by omega, halen,
      fun cid hcid => ?_⟩
    by_cases heq : cid = nc
    · grind [k6Base, k6ClOff, k6ClMeta, k6ClAux, List.getElem?_set_ne, List.getElem?_set_self]
    · have := hcl cid (by omega)
      grind [k6Base, k6ClOff, k6ClMeta, k6ClAux, List.getElem?_set_ne]
  exact ⟨h3, ⟨by rw [List.length_set]; exact h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
    h3.2.2.2.2.1, by omega, h3.2.2.2.2.2.2.1, fun cid hcid => by
      have := h3.2.2.2.2.2.2.2 cid hcid; grind [k6Base, k6ClOff, k6ClMeta, List.getElem?_set_ne]⟩⟩

public theorem k6ScanInv_set_hdr_small {scr : List (BitVec 32)}
    {cap nc alen nunits acap idx : Nat}
    (h : K6ScanInv scr cap nc alen nunits acap) (hidx : k6Base ≤ idx) (hlt : idx < k6Base + 1888)
    (v : BitVec 32) :
    K6ScanInv (scr.set idx v) cap nc alen nunits acap := by
  have _ := hidx; have := h.2.2.2.2.1; grind [K6ScanInv, k6Base, k6ClOff, k6ClMeta]

public theorem k6BufOk_of_scanInv {scr : List (BitVec 32)} {cap nc alen nunits acap : Nat}
    (h : K6ScanInv scr cap nc alen nunits acap)
    (hnc : scr[k6Base + khNc]? = some (BitVec.ofNat 32 nc))
    (hal : scr[k6Base + khAlen]? = some (BitVec.ofNat 32 alen))
    (hac : scr[k6Base + khAcap]? = some (BitVec.ofNat 32 acap)) :
    K6BufOk (scr.drop k6Base) := by
  rcases h with ⟨hscr, hmin, hcap, hacap, hnc_le, hnu, hal_le, hcl⟩
  have hd : dimacsBound = 2 ^ 28 := rfl; have hm : m7DefMinCap = 8192 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun cid hcid => ?_⟩ <;>
    try grind [k6Base, khNc, khAlen, khAcap, List.length_drop]
  have := hcl cid (by grind [khNc])
  grind [k6Base, k6ClOff, k6ClMeta, khNc, khAcap]

public theorem tmkScanInv_init {tmk exp : List (BitVec 32)} {mv cv : Nat}
    (ht : tmk.length = 2 * mv) (he : exp.length = 2 * mv)
    (hz : TmkZeroArr tmk cv) :
    TmkScanInv tmk exp mv cv 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, ht, he, fun _ h => absurd h (Nat.not_lt_zero _),
   fun v hv hne => absurd (hz v hv) hne⟩

public theorem tmkScanInv_reg {tmk exp : List (BitVec 32)} {mv cv nv : Nat} {lv : BitVec 32}
    (h : TmkScanInv tmk exp mv cv nv) (hcv : cv ≤ mv)
    (hnv64 : nv < 64) (hnv2cv : nv < 2 * cv) (hlv : lv.toNat < cv) :
    let exp' := exp.set nv lv
    let tmk' := tmk.set lv.toNat (BitVec.ofNat 32 (nv + 1))
    TmkScanInv tmk' exp' mv cv (nv + 1) := by
  intro exp' tmk'
  rcases h with ⟨_, _, ht, he, hf, hb⟩
  refine ⟨by omega, by omega, by simp [tmk', ht], by simp [exp', he], fun ci hci => ?_,
    fun v hv hne => ?_⟩
  · by_cases heq : ci = nv <;> grind [List.getElem?_set_self, List.getElem?_set_ne]
  · by_cases heq : v = lv.toNat
    · exact ⟨nv, by omega, by grind [List.getElem?_set_self]⟩
    · obtain ⟨ci, hci, hget⟩ := hb v hv (by grind [List.getElem?_set_ne])
      exact ⟨ci, by omega, by grind [List.getElem?_set_ne]⟩

public theorem scr_mark_widx_lt_k6Base {mbase eid : BitVec 32}
    (hm : mbase = 1024#32 ∨ mbase = 1040#32) :
    let idx := eid &&& 0x3FF#32
    let widx := mbase + (idx >>> 5)
    1024 ≤ widx.toNat ∧ widx.toNat < k6Base := by
  grind [k6Base]

end LeanQbe.T.Examples.Kissat.Proofs.Definition
