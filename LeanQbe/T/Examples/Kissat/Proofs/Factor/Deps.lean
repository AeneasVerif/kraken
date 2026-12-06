/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_clause_lines
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_count_literal_degree
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_match_large
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_has_factor_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_unwatch_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_fill_u64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_fresh_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.BvaHelpers
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# XFree Witnesses & Framed `ArrSet` Callee Contracts for `Proofs.Factor` (`Proofs.Factor.Deps`)

Re-exports `15` `*_xfree` witnesses and provides `ArrSet`-framed callee adapters for all `11`
external callees (`Arena.{arena_next,allocate_clause}`, `Watch.{defrag_vectors,push_watch,
factor_unwatch_large,factor_flush_large}`, `Limits.{fill_u64,ext_get64,ext_set64,
mark_added_literal}`, `Internal.init_fresh_variable`) plus `ArrSet` subset carve/uncarve helpers
(`0` `public section`, `set_option framecalc.check true`, `0` `FullMem`, `0` `Src.*` / `Proof.*`
imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. `XFree` Witnesses (`15` Functions) -/

public theorem factorStepsCapSpec_xfree : Spec.XFree factorStepsCapSpec := by xfree
public theorem factorClauseLinesSpec_xfree : Spec.XFree factorClauseLinesSpec := by xfree
public theorem factorHeapUpSpec_xfree : Spec.XFree factorHeapUpSpec := by xfree
public theorem factorHeapDownSpec_xfree : Spec.XFree factorHeapDownSpec := by xfree
public theorem factorCountLitDegSpec_xfree : Spec.XFree factorCountLitDegSpec := by xfree
public theorem factorConnectClausesSpec_xfree : Spec.XFree factorConnectClausesSpec := by xfree
public theorem factorMatchLargeSpec_xfree : Spec.XFree factorMatchLargeSpec := by xfree
public theorem factorScanCandidatesSpec_xfree : Spec.XFree factorScanCandidatesSpec := by xfree
public theorem factorPickCandidateSpec_xfree : Spec.XFree factorPickCandidateSpec := by xfree
public theorem factorFilterRowSpec_xfree : Spec.XFree factorFilterRowSpec := by xfree
public theorem factorCommitSpec_xfree : Spec.XFree factorCommitSpec := by xfree
public theorem factorTryLiteralSpec_xfree : Spec.XFree factorTryLiteralSpec := by xfree
public theorem factorUpdateLiteralSpec_xfree : Spec.XFree factorUpdateLiteralSpec := by xfree
public theorem factorSpec_xfree : Spec.XFree factorSpec := by xfree
public theorem hasFactorCandidatesSpec_xfree : Spec.XFree hasFactorCandidatesSpec := by xfree

/-! ## 2. Generic `ArrSet` Carve/Uncarve & Frame Helpers -/

public theorem arrSet_carve_sep {h : FullHdr} {sub parent : List ArrayFieldTag} {vs : ArrVals}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ parent) (hnd_p : parent.Nodup) (hnd_s : sub.Nodup)
    (hm : (P ⋆ ArrSet h parent vs ⋆ R) m) :
    (P ⋆ ArrSet h sub vs ⋆ (ArrSet h (parent.filter fun x => decide ¬x ∈ sub) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd_p hnd_s] at hm
  framecalc

public theorem arrSet_uncarve_sep {h h' : FullHdr} {sub parent : List ArrayFieldTag}
    {vs vs' : ArrVals} {P R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ parent) (hnd_p : parent.Nodup) (hnd_s : sub.Nodup)
    (hcfg : h.CfgEq h') (hout : ∀ a ∈ parent, a ∉ sub → vs'.get a = vs.get a)
    (hm' : (P ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (parent.filter fun x => decide ¬x ∈ sub) vs ⋆ R)) m') :
    (P ⋆ ArrSet h' parent vs' ⋆ R) m' := by
  have hkeep : ArrSet h (parent.filter fun x => decide ¬x ∈ sub) vs =
      ArrSet h' (parent.filter fun x => decide ¬x ∈ sub) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (hout a ha.1 ha.2).symm
  have hmerge := ArrSet.merge (h := h') (vs := vs') sub hsub hnd_p hnd_s
  rw [hkeep] at hm'
  have hm'' : (P ⋆ (ArrSet h' sub vs' ⋆
      ArrSet h' (parent.filter fun x => decide ¬x ∈ sub) vs') ⋆ R) m' := by
    framecalc
  rwa [hmerge] at hm''

/-! ## 3. Framed `Limits.kissat_fill_u64` Wrapper for `i32` Arrays -/

@[expose] public def fillU64I32Spec : Spec [i64, i64, i64] [] :=
  fun (dst, n, val, ()) m Q _ =>
    ∃ (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      xs.length % 2 = 0 ∧
      n.toNat ≤ xs.length / 2 ∧
      n.toNat + 4 < 2 ^ 64 ∧
      (array (t := i32) dst xs ⋆ R) m ∧
      ∀ (xs' : List (BitVec 32)) (m' : Mem 64),
        xs'.length = xs.length →
        (∀ i < n.toNat,
          xs'[2 * i]? = some (u64ToU32Lo val) ∧ xs'[2 * i + 1]? = some (u64ToU32Hi val)) →
        (∀ j, 2 * n.toNat ≤ j → j < xs.length → xs'[j]? = xs[j]?) →
        (array (t := i32) dst xs' ⋆ R) m' →
        Q () m'

public theorem fillU64I32_of_spec {Γ : Env}
    (h : Γ.Has "kissat_fill_u64" Limits.fillU64Spec) :
    Γ.Has "kissat_fill_u64" fillU64I32Spec := by
  rintro ⟨dst, n, val, ⟨⟩⟩ m Q X ⟨xs, R, heven, hn, hbd, hm, hQ⟩
  have hpk_len : (packU32ToU64 xs).length = xs.length / 2 := packU32ToU64_length xs
  have hm64 : (array64 dst (packU32ToU64 xs) ⋆ R) m := by
    rwa [← array_i32_eq_array64_pack dst xs heven]
  refine h (dst, n, val, ()) m Q X
    ⟨packU32ToU64 xs, R, by omega, hbd, hm64, fun m' hm' => ?_⟩
  let ys' := List.replicate n.toNat val ++ (packU32ToU64 xs).drop n.toNat
  let xs' := unpackU64ToU32 ys'
  have hys_len : ys'.length = xs.length / 2 := by
    simp [ys', hpk_len]; omega
  have hxs'_len : xs'.length = xs.length := by
    simp only [xs', unpackU64ToU32_length, hys_len]; omega
  have hm32' : (array (t := i32) dst xs' ⋆ R) m' := by
    simpa only [xs', ys', array64_eq_array_i32_unpack] using hm'
  refine hQ xs' m' hxs'_len ?_ ?_ hm32'
  · intro i hi
    have hi_ys : i < ys'.length := by omega
    have he := unpackU64ToU32_getElem_even ys' i hi_ys
    have ho := unpackU64ToU32_getElem_odd ys' i hi_ys
    have he_rep : ys'[i] = val := by
      simp only [ys']
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    rw [he_rep] at he ho
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some he
    · rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some ho
  · intro j hj1 hj2
    have hq_lt : j / 2 < ys'.length := by omega
    have hq_pk : j / 2 < (packU32ToU64 xs).length := by omega
    have hys_eq : ys'[j / 2] = (packU32ToU64 xs)[j / 2] := by
      simp only [ys']
      rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      simp [show n.toNat + (j / 2 - n.toNat) = j / 2 by omega]
    have hx_eq : unpackU64ToU32 (packU32ToU64 xs) = xs := unpackU64ToU32_packU32ToU64 xs heven
    have hup_len : (unpackU64ToU32 (packU32ToU64 xs)).length = xs.length := by
      rw [hx_eq]
    rw [List.getElem?_eq_getElem (by omega)]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · have hj_eq : 2 * (j / 2) = j := by omega
      have h1_el := unpackU64ToU32_getElem_even ys' (j / 2) hq_lt
      have h2_el := unpackU64ToU32_getElem_even (packU32ToU64 xs) (j / 2) hq_pk
      have hleft : xs'[2 * (j / 2)] = (unpackU64ToU32 (packU32ToU64 xs))[2 * (j / 2)] := by
        calc xs'[2 * (j / 2)] = u64ToU32Lo ys'[j / 2] := h1_el
          _ = u64ToU32Lo (packU32ToU64 xs)[j / 2] := by rw [hys_eq]
          _ = (unpackU64ToU32 (packU32ToU64 xs))[2 * (j / 2)] := h2_el.symm
      have hrhs : (unpackU64ToU32 (packU32ToU64 xs))[2 * (j / 2)]? = xs[j]? := by
        rw [hj_eq, hx_eq]
      rw [← hrhs, List.getElem?_eq_getElem (by omega)]
      congr 1
      have hxs'_j : xs'[j] = xs'[2 * (j / 2)] := by simp only [hj_eq]
      rw [hxs'_j, hleft]
    · have hj_eq : 2 * (j / 2) + 1 = j := by omega
      have h1_el := unpackU64ToU32_getElem_odd ys' (j / 2) hq_lt
      have h2_el := unpackU64ToU32_getElem_odd (packU32ToU64 xs) (j / 2) hq_pk
      have hleft : xs'[2 * (j / 2) + 1] =
          (unpackU64ToU32 (packU32ToU64 xs))[2 * (j / 2) + 1] := by
        calc xs'[2 * (j / 2) + 1] = u64ToU32Hi ys'[j / 2] := h1_el
          _ = u64ToU32Hi (packU32ToU64 xs)[j / 2] := by rw [hys_eq]
          _ = (unpackU64ToU32 (packU32ToU64 xs))[2 * (j / 2) + 1] := h2_el.symm
      have hrhs : (unpackU64ToU32 (packU32ToU64 xs))[2 * (j / 2) + 1]? = xs[j]? := by
        rw [hj_eq, hx_eq]
      rw [← hrhs, List.getElem?_eq_getElem (by omega)]
      congr 1
      have hxs'_j : xs'[j] = xs'[2 * (j / 2) + 1] := by simp only [hj_eq]
      rw [hxs'_j, hleft]

public theorem u64ToU32Lo_zero : u64ToU32Lo 0#64 = 0#32 := by decide
public theorem u64ToU32Hi_zero : u64ToU32Hi 0#64 = 0#32 := by decide
public theorem u64ToU32Lo_allOnes : u64ToU32Lo 0xffffffffffffffff#64 = 0xffffffff#32 := by decide
public theorem u64ToU32Hi_allOnes : u64ToU32Hi 0xffffffffffffffff#64 = 0xffffffff#32 := by decide

/-! ## 4. Framed `Arena.{arena_next,allocate_clause}` Wrappers -/

@[expose] public def arenaNextArrSpec (arrs : List ArrayFieldTag) : Spec [i64, i32] [i32] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      .arena ∈ arrs ∧ arrs.Nodup ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h arrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()) m

public theorem arenaNextArr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_arena_next" arenaNextSpec) :
    Γ.Has "kissat_arena_next" (arenaNextArrSpec arrs) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hmem, hnd, hcap, hle, hlen, hm, hQ⟩
  have har_len : vs.arena.length = hdr.arena_cap.toNat := hlen .arena hmem
  have hcap62 : hdr.arena_cap.toNat < 2 ^ 62 := by
    have : dimacsBound < 2 ^ 30 := by decide
    omega
  have hm' := arrSet_carve_sep (sub := [.arena]) (parent := arrs)
    (by simp [hmem]) hnd (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom] at hm'
  exact h (hp, cref, ()) m Q X ⟨hdr, vs.arena, _, ⟨hle, har_len, hcap62⟩,
    by framecalc using hm', hQ⟩

@[expose] public def allocClauseCommitSpec : Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, sz, glue, red, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorCommitArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m ∧
      let a := h.arena_len.toNat
      if h.arena_cap.toNat - a < 3 + sz.toNat then
        Q (0xffffffff#64, ()) m
      else
        ∀ m',
          let h' := h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)
          let ar' := ((vs.arena.set a (arenaHdrWord glue red)).set (a + 1) 2#32).set (a + 2) sz
          let vs' := vs.set .arena ar'
          (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' →
          Q (h.arena_len, ()) m'

public theorem allocClauseCommit_of_spec {Γ : Env}
    (h : Γ.Has "kissat_allocate_clause" allocClauseSpec) :
    Γ.Has "kissat_allocate_clause" allocClauseCommitSpec := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hb, hlen, hm, hQ⟩
  have hsub : [.arena] ⊆ factorCommitArrs := by decide
  have hnd1 : ([.arena] : List ArrayFieldTag).Nodup := by decide
  have hcap62 : hdr.arena_cap.toNat < 2 ^ 62 := by
    have := hb.arena_cap_lt
    have : dimacsBound < 2 ^ 30 := by decide
    omega
  have har_len : vs.arena.length = hdr.arena_cap.toNat := hlen .arena (by decide)
  have hm1 := arrSet_carve_sep hsub factorCommitArrs_nodup hnd1 hm
  simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom] at hm1
  refine h (hp, sz, glue, red, ()) m Q X
    ⟨hdr, vs.arena, _, ⟨hb.arena_len_le, har_len, hcap62⟩, by framecalc using hm1, ?_⟩
  dsimp only at hQ ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ; exact hQ
  · rename_i hc; simp only [hc, ↓reduceIte] at hQ
    intro m' hm'
    have hcfg : hdr.CfgEq (hdr.set_arena_len (hdr.arena_len + 3#64 + sz.setWidth 64)) := by
      cases hdr; simp [FullHdr.CfgEq, FullHdr.set_arena_len]
    have hm1' : (Eq ((hdr.set_arena_len (hdr.arena_len + 3#64 + sz.setWidth 64)).At hp) ⋆
        ArrSet (hdr.set_arena_len (hdr.arena_len + 3#64 + sz.setWidth 64)) [.arena]
          (vs.set .arena
            (((vs.arena.set hdr.arena_len.toNat (arenaHdrWord glue red)).set
              (hdr.arena_len.toNat + 1) 2#32).set (hdr.arena_len.toNat + 2) sz)) ⋆
        (ArrSet hdr (factorCommitArrs.filter fun x => decide ¬x ∈ [.arena]) vs ⋆ R)) m' := by
      simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, ArrVals.set, FullHdr.set_arena_len]
      framecalc
    exact hQ m' (arrSet_uncarve_sep hsub factorCommitArrs_nodup hnd1 hcfg
      (fun a _ hnotin => by
        have : a ≠ .arena := fun heq => hnotin (by simp [heq])
        exact ArrVals.get_set_ne vs this _) hm1')

/-! ## 5. Framed `Internal.kissat_init_fresh_variable` -/

@[expose] public def factorInitFreshArrs : List ArrayFieldTag :=
  [ .values, .mark, .phases, .phases_target, .phases_best, .walk_best
  , .flags, .level, .reason, .watch_vec, .q_prev, .q_next, .q_stamp
  , .heap, .pos, .glue_used, .score ]

public theorem factorInitFreshArrs_sub : factorInitFreshArrs ⊆ factorCommitArrs := by decide
public theorem factorInitFreshArrs_nodup : factorInitFreshArrs.Nodup := by decide

@[expose] public def initFreshVarCommitSpec : Spec [i64, i32] [] :=
  fun (hp, fv, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      fv.toNat < h.cur_vars.toNat ∧
      ArrLensOk h factorCommitArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m ∧
      ∀ (unass' hl' qf' ql' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := (((h.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql'
        ArrLensOk h' factorCommitArrs vs' →
        (∀ a ∈ factorCommitArrs, a ∉ factorInitFreshArrs → vs'.get a = vs.get a) →
        vs'.values[2 * fv.toNat]?.getD 1#8 = 0#8 →
        vs'.values[2 * fv.toNat + 1]?.getD 1#8 = 0#8 →
        (∀ l < vs.values.length, l / 2 ≠ fv.toNat → vs'.values[l]? = vs.values[l]?) →
        vs'.mark[fv.toNat]?.getD 1#8 = 0#8 →
        (∀ v < vs.mark.length, v ≠ fv.toNat → vs'.mark[v]? = vs.mark[v]?) →
        vs'.level[fv.toNat]?.getD 1#32 = 0#32 →
        (∀ v < vs.level.length, v ≠ fv.toNat → vs'.level[v]? = vs.level[v]?) →
        vs'.reason[fv.toNat]?.getD 0#32 = 0xffffffff#32 →
        (∀ v < vs.reason.length, v ≠ fv.toNat → vs'.reason[v]? = vs.reason[v]?) →
        (∀ k < 4, vs'.watch_vec[4 * fv.toNat + k]?.getD 1#32 = 0#32) →
        (∀ i < vs.watch_vec.length, i / 4 ≠ fv.toNat → vs'.watch_vec[i]? = vs.watch_vec[i]?) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' →
        Q () m'

public theorem initFreshVarCommit_of_spec {Γ : Env}
    (h : Γ.Has "kissat_init_fresh_variable" kissatInitFreshVariableSpec) :
    Γ.Has "kissat_init_fresh_variable" initFreshVarCommitSpec := by
  rintro ⟨hp, fv, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hb, hfv, hlen, hm, hQ⟩
  have hcv32 : hdr.cur_vars.toNat < 2 ^ 32 := by
    have := hb.cur_vars_le; have := factorHdrBounds_max_vars_lt32 hb; omega
  have hm1 := arrSet_carve_sep factorInitFreshArrs_sub factorCommitArrs_nodup
    factorInitFreshArrs_nodup hm
  have hif_set_eq : ArrSet hdr factorInitFreshArrs vs =
      (array (t := i8) hdr.values vs.values ⋆ array (t := i8) hdr.mark vs.mark ⋆
       array (t := i8) hdr.phases vs.phases ⋆ array (t := i8) hdr.phases_target vs.phases_target ⋆
       array (t := i8) hdr.phases_best vs.phases_best ⋆ array (t := i8) hdr.walk_best vs.walk_best ⋆
       array (t := i32) hdr.flags vs.flags ⋆ array (t := i32) hdr.level vs.level ⋆
       array (t := i32) hdr.reason vs.reason ⋆ array (t := i32) hdr.watch_vec vs.watch_vec ⋆
       array (t := i32) hdr.q_prev vs.q_prev ⋆ array (t := i32) hdr.q_next vs.q_next ⋆
       array (t := i32) hdr.q_stamp vs.q_stamp ⋆ array (t := i32) hdr.heap vs.heap ⋆
       array (t := i32) hdr.pos vs.pos ⋆ array (t := i32) hdr.glue_used vs.glue_used ⋆
       array64 hdr.score vs.score) := by
    simp only [factorInitFreshArrs, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, sep_assoc]
  rw [hif_set_eq] at hm1
  have hl_vals : 2 * hdr.cur_vars.toNat ≤ vs.values.length := by
    have h1 : vs.values.length = 2 * hdr.max_vars.toNat := hlen .values (by decide)
    have := hb.cur_vars_le; omega
  have hl_wvec : 4 * hdr.cur_vars.toNat ≤ vs.watch_vec.length := by
    have h1 : vs.watch_vec.length = 4 * hdr.max_vars.toNat := hlen .watch_vec (by decide)
    have := hb.cur_vars_le; omega
  have hl_mrk : hdr.cur_vars.toNat ≤ vs.mark.length := by
    have h1 : vs.mark.length = hdr.max_vars.toNat := hlen .mark (by decide)
    have := hb.cur_vars_le; omega
  have hl_ph : hdr.cur_vars.toNat ≤ vs.phases.length := by
    have h1 : vs.phases.length = hdr.max_vars.toNat := hlen .phases (by decide)
    have := hb.cur_vars_le; omega
  have hl_ptgt : hdr.cur_vars.toNat ≤ vs.phases_target.length := by
    have h1 : vs.phases_target.length = hdr.max_vars.toNat := hlen .phases_target (by decide)
    have := hb.cur_vars_le; omega
  have hl_pbst : hdr.cur_vars.toNat ≤ vs.phases_best.length := by
    have h1 : vs.phases_best.length = hdr.max_vars.toNat := hlen .phases_best (by decide)
    have := hb.cur_vars_le; omega
  have hl_wbst : hdr.cur_vars.toNat ≤ vs.walk_best.length := by
    have h1 : vs.walk_best.length = hdr.max_vars.toNat := hlen .walk_best (by decide)
    have := hb.cur_vars_le; omega
  have hl_fl : hdr.cur_vars.toNat ≤ vs.flags.length := by
    have h1 : vs.flags.length = hdr.max_vars.toNat := hlen .flags (by decide)
    have := hb.cur_vars_le; omega
  have hl_lvl : hdr.cur_vars.toNat ≤ vs.level.length := by
    have h1 : vs.level.length = hdr.max_vars.toNat := hlen .level (by decide)
    have := hb.cur_vars_le; omega
  have hl_rsn : hdr.cur_vars.toNat ≤ vs.reason.length := by
    have h1 : vs.reason.length = hdr.max_vars.toNat := hlen .reason (by decide)
    have := hb.cur_vars_le; omega
  have hl_qp : hdr.cur_vars.toNat ≤ vs.q_prev.length := by
    have h1 : vs.q_prev.length = hdr.max_vars.toNat := hlen .q_prev (by decide)
    have := hb.cur_vars_le; omega
  have hl_qn : hdr.cur_vars.toNat ≤ vs.q_next.length := by
    have h1 : vs.q_next.length = hdr.max_vars.toNat := hlen .q_next (by decide)
    have := hb.cur_vars_le; omega
  have hl_qs : hdr.cur_vars.toNat ≤ vs.q_stamp.length := by
    have h1 : vs.q_stamp.length = hdr.max_vars.toNat := hlen .q_stamp (by decide)
    have := hb.cur_vars_le; omega
  have hl_hp : hdr.cur_vars.toNat ≤ vs.heap.length := by
    have h1 : vs.heap.length = hdr.max_vars.toNat := hlen .heap (by decide)
    have := hb.cur_vars_le; omega
  have hl_ps : hdr.cur_vars.toNat ≤ vs.pos.length := by
    have h1 : vs.pos.length = hdr.max_vars.toNat := hlen .pos (by decide)
    have := hb.cur_vars_le; omega
  have hl_gu : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hl_sc : hdr.cur_vars.toNat ≤ vs.score.length := by
    have h1 : vs.score.length = hdr.max_vars.toNat := hlen .score (by decide)
    have := hb.cur_vars_le; omega
  refine h (hp, fv, ()) m Q X ⟨hdr, vs.values, vs.mark, vs.phases, vs.phases_target,
    vs.phases_best, vs.walk_best, vs.flags, vs.level, vs.reason, vs.watch_vec,
    vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.glue_used, vs.score, _,
    hcv32, hfv, hl_vals, hl_wvec, hl_mrk, hl_ph, hl_ptgt, hl_pbst, hl_wbst, hl_fl,
    hl_lvl, hl_rsn, hl_qp, hl_qn, hl_qs, hl_hp, hl_ps, hl_gu, hl_sc,
    by unfold initFreshVarMem; framecalc using hm1, ?_⟩
  intro ua' hl' qf' ql' vals' mrk' ph' ptgt' pbst' wbst' fl' lvl' rsn' wvec'
    qp' qn' qs' hp' ps' gu' sc' m'
  dsimp only
  intro l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 hgu23 l17
    hv0 hv1 hvold hm0 hmold hl0 hlold hr0 hrold hw0 hwold hm'
  let hdr' := (((hdr.set_unassigned ua').set_heap_len hl').set_q_first qf').set_q_last ql'
  have hcfg : hdr.CfgEq hdr' := by
    cases hdr
    simp [hdr', FullHdr.CfgEq, FullHdr.set_unassigned, FullHdr.set_heap_len,
      FullHdr.set_q_first, FullHdr.set_q_last]
  let vs' : ArrVals :=
    { vs with
      values := vals', mark := mrk', phases := ph', phases_target := ptgt',
      phases_best := pbst', walk_best := wbst', flags := fl', level := lvl',
      reason := rsn', watch_vec := wvec', q_prev := qp', q_next := qn',
      q_stamp := qs', heap := hp', pos := ps', glue_used := gu', score := sc' }
  have hlen' : ArrLensOk hdr' factorCommitArrs vs' := by
    intro a ha
    have hold := hlen a ha
    have hexp : expectedArrLen hdr' a = expectedArrLen hdr a := by
      cases a <;> cases hdr <;> rfl
    rw [hexp]
    cases a <;> first
      | exact hold
      | exact l1.trans hold | exact l2.trans hold | exact l3.trans hold | exact l4.trans hold
      | exact l5.trans hold | exact l6.trans hold | exact l7.trans hold | exact l8.trans hold
      | exact l9.trans hold | exact l10.trans hold | exact l11.trans hold | exact l12.trans hold
      | exact l13.trans hold | exact l14.trans hold | exact l15.trans hold | exact l16
      | exact l17.trans hold
  have hm1' : (Eq (hdr'.At hp) ⋆ ArrSet hdr' factorInitFreshArrs vs' ⋆
      (ArrSet hdr (factorCommitArrs.filter fun x => decide ¬x ∈ factorInitFreshArrs) vs ⋆
        R)) m' := by
    simp only [initFreshVarMem] at hm'
    have hif_set_eq' : ArrSet hdr' factorInitFreshArrs vs' =
        (array (t := i8) hdr'.values vs'.values ⋆ array (t := i8) hdr'.mark vs'.mark ⋆
         array (t := i8) hdr'.phases vs'.phases ⋆
         array (t := i8) hdr'.phases_target vs'.phases_target ⋆
         array (t := i8) hdr'.phases_best vs'.phases_best ⋆
         array (t := i8) hdr'.walk_best vs'.walk_best ⋆
         array (t := i32) hdr'.flags vs'.flags ⋆ array (t := i32) hdr'.level vs'.level ⋆
         array (t := i32) hdr'.reason vs'.reason ⋆ array (t := i32) hdr'.watch_vec vs'.watch_vec ⋆
         array (t := i32) hdr'.q_prev vs'.q_prev ⋆ array (t := i32) hdr'.q_next vs'.q_next ⋆
         array (t := i32) hdr'.q_stamp vs'.q_stamp ⋆ array (t := i32) hdr'.heap vs'.heap ⋆
         array (t := i32) hdr'.pos vs'.pos ⋆ array (t := i32) hdr'.glue_used vs'.glue_used ⋆
         array64 hdr'.score vs'.score) := by
      simp only [factorInitFreshArrs, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, sep_assoc]
    rw [hif_set_eq']
    have hpt : hdr'.values = hdr.values ∧ hdr'.mark = hdr.mark ∧ hdr'.phases = hdr.phases ∧
        hdr'.phases_target = hdr.phases_target ∧ hdr'.phases_best = hdr.phases_best ∧
        hdr'.walk_best = hdr.walk_best ∧ hdr'.flags = hdr.flags ∧ hdr'.level = hdr.level ∧
        hdr'.reason = hdr.reason ∧ hdr'.watch_vec = hdr.watch_vec ∧ hdr'.q_prev = hdr.q_prev ∧
        hdr'.q_next = hdr.q_next ∧ hdr'.q_stamp = hdr.q_stamp ∧ hdr'.heap = hdr.heap ∧
        hdr'.pos = hdr.pos ∧ hdr'.glue_used = hdr.glue_used ∧ hdr'.score = hdr.score := by
      cases hdr
      simp [hdr', FullHdr.set_unassigned, FullHdr.set_heap_len,
        FullHdr.set_q_first, FullHdr.set_q_last]
    rw [hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1,
      hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.1,
      hpt.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.1,
      hpt.2.2.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    dsimp only [vs']
    framecalc using hm'
  exact hQ ua' hl' qf' ql' vs' m' hlen'
    (fun a _ hnotin => by
      rcases a <;> first | rfl | exact absurd (by decide : _ ∈ factorInitFreshArrs) hnotin)
    hv0 hv1 hvold hm0 hmold hl0 hlold hr0 hrold hw0 hwold hgu23
    (arrSet_uncarve_sep factorInitFreshArrs_sub factorCommitArrs_nodup
      factorInitFreshArrs_nodup hcfg
      (fun a _ hnotin => by
        rcases a <;> first | rfl | exact absurd (by decide : _ ∈ factorInitFreshArrs) hnotin)
      hm1')

/-! ## 5b. Framed `Limits.{ext_get64,ext_set64,mark_added_literal}` Wrappers -/

@[expose] public def factorMarkLitArrs : List ArrayFieldTag :=
  [.flags, .glue_used]

public theorem factorMarkLitArrs_sub : factorMarkLitArrs ⊆ factorCommitArrs := by decide
public theorem factorMarkLitArrs_nodup : factorMarkLitArrs.Nodup := by decide

@[expose] public def extGet64ArrSpec (arrs : List ArrayFieldTag) : Spec [i64, i64] [i64] :=
  fun (hp, idx, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      .glue_used ∈ arrs ∧ arrs.Nodup ∧
      ArrLensOk h arrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      Q (if idx.toNat < 63 then extGet64Val vs.glue_used idx.toNat else 0#64, ()) m

public theorem extGet64Arr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_ext_get64" extGet64Spec) :
    Γ.Has "kissat_ext_get64" (extGet64ArrSpec arrs) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hmem, hnd, hlen, hm, hQ⟩
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used hmem
  have hm1 := arrSet_carve_sep (sub := [.glue_used]) (parent := arrs)
    (by simp [hmem]) hnd (by decide) hm
  simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom] at hm1
  exact h (hp, idx, ()) m Q X ⟨hdr, vs.glue_used, _, hgu_len, by framecalc using hm1, hQ⟩

@[expose] public def extSet64ArrSpec (arrs : List ArrayFieldTag) : Spec [i64, i64, i64] [] :=
  fun (hp, idx, val, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      .glue_used ∈ arrs ∧ arrs.Nodup ∧
      ArrLensOk h arrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val else vs.glue_used
        let vs' := vs.set .glue_used gu'
        (Eq (h.At hp) ⋆ ArrSet h arrs vs' ⋆ R) m' → Q () m'

public theorem extSet64Arr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_ext_set64" extSet64Spec) :
    Γ.Has "kissat_ext_set64" (extSet64ArrSpec arrs) := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hmem, hnd, hlen, hm, hQ⟩
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used hmem
  have hsub : [.glue_used] ⊆ arrs := by simp [hmem]
  have hnd1 : ([.glue_used] : List ArrayFieldTag).Nodup := by decide
  have hm1 := arrSet_carve_sep hsub hnd hnd1 hm
  simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom] at hm1
  refine h (hp, idx, val, ()) m Q X ⟨hdr, vs.glue_used, _, hgu_len, by framecalc using hm1, ?_⟩
  intro m'; dsimp only; intro hm'
  let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val else vs.glue_used
  let vs' := vs.set .glue_used gu'
  have hcfg : hdr.CfgEq hdr := by cases hdr; simp [FullHdr.CfgEq]
  have hm1' : (Eq (hdr.At hp) ⋆ ArrSet hdr [.glue_used] vs' ⋆
      (ArrSet hdr (arrs.filter fun x => decide ¬x ∈ [.glue_used]) vs ⋆ R)) m' := by
    simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, ArrVals.set, vs', gu']
    framecalc
  exact hQ m' (arrSet_uncarve_sep hsub hnd hnd1 hcfg
    (fun a _ hnotin => by
      have : a ≠ .glue_used := fun heq => hnotin (by simp [heq])
      exact ArrVals.get_set_ne vs this _) hm1')

@[expose] public def markAddedLiteralCommitSpec : Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      FactorHdrBounds h ∧
      ArrLensOk h factorCommitArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := vs.flags[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then
            extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
          let vs' := (vs.set .flags fl').set .glue_used gu'
          (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs' ⋆ R) m' →
          Q () m'

public theorem markAddedLiteralCommit_of_spec {Γ : Env}
    (h : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    Γ.Has "kissat_mark_added_literal" markAddedLiteralCommitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hb, hlen, hm, hQ⟩
  have hcv32 : hdr.cur_vars.toNat < 2 ^ 32 := by
    have := hb.cur_vars_le; have := factorHdrBounds_max_vars_lt32 hb; omega
  have hfl_len : hdr.cur_vars.toNat ≤ vs.flags.length := by
    have h1 : vs.flags.length = hdr.max_vars.toNat := hlen .flags (by decide)
    have := hb.cur_vars_le; omega
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hm1 := arrSet_carve_sep factorMarkLitArrs_sub factorCommitArrs_nodup
    factorMarkLitArrs_nodup hm
  have hset_eq : ArrSet hdr factorMarkLitArrs vs =
      (array (t := i32) hdr.flags vs.flags ⋆ array (t := i32) hdr.glue_used vs.glue_used) := by
    simp only [factorMarkLitArrs, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom]
  rw [hset_eq] at hm1
  refine h (hp, lit, ()) m Q X ⟨hdr, vs.flags, vs.glue_used, _, hcv32, hfl_len, hgu_len,
    by framecalc using hm1, ?_⟩
  dsimp only at hQ ⊢
  split
  · rename_i hge; simp only [hge, ↓reduceIte] at hQ; exact hQ
  · rename_i hge; simp only [hge, ↓reduceIte] at hQ
    intro m' hm'
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then
      extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
    let vs' := (vs.set .flags fl').set .glue_used gu'
    have hcfg : hdr.CfgEq hdr := by cases hdr; simp [FullHdr.CfgEq]
    have hm1' : (Eq (hdr.At hp) ⋆ ArrSet hdr factorMarkLitArrs vs' ⋆
        (ArrSet hdr (factorCommitArrs.filter fun x => decide ¬x ∈ factorMarkLitArrs) vs ⋆ R))
        m' := by
      simp only [factorMarkLitArrs, ArrSet.cons, ArrSet.nil, sep_emp, arrAtom, ArrVals.set,
        vs', fl', gu', fbit, fv, v]
      framecalc
    exact hQ m' (arrSet_uncarve_sep factorMarkLitArrs_sub factorCommitArrs_nodup
      factorMarkLitArrs_nodup hcfg
      (fun a _ hnotin => by
        rcases a <;> first | rfl | exact absurd (by decide : _ ∈ factorMarkLitArrs) hnotin)
      hm1')

/-! ## 6. `ArrSet`-Lifted `Spec.Watch` Callee Specs -/

@[expose] public def defragVectorsArrSpec (arrs : List ArrayFieldTag) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      watchPushArrs ⊆ arrs ∧ arrs.Nodup ∧
      WatchHdrBounds h ∧
      ArrLensOk h arrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' arrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' →
        Q () m'

public theorem defragVectorsArr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    Γ.Has "kissat_defrag_vectors" (defragVectorsArrSpec arrs) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hsub, hnd, hb, hlen, hlay, hm, hQ⟩
  have hm1 := arrSet_carve_sep hsub hnd (by decide) hm
  refine h (hp, ()) m Q X ⟨hdr, vs, _, hb, wt_arrLensOk_mono hsub hlen, hlay,
    by framecalc using hm1, ?_⟩
  intro wvec' wstk' wsort' wlen' m' h'_s vs'_s hb' hlen' hlay' hge hkeep hm'
  let h' := defragHdr hdr wlen'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : hdr.CfgEq h' := wt_defragHdr_cfgEq hdr wlen'
  have hlen_all' : ArrLensOk h' arrs vs' := by
    intro a ha
    by_cases hw : a ∈ watchPushArrs
    · exact hlen' a hw
    · have hsame : vs'.get a = vs.get a := by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchPushArrs) hw
      rw [hsame, hlen a ha]
      cases a <;> cases hdr <;> rfl
  exact hQ wvec' wstk' wsort' wlen' m' hb' hlen_all' hlay' hge hkeep
    (arrSet_uncarve_sep hsub hnd (by decide) hcfg
      (fun a _ hnotin => by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchPushArrs) hnotin)
      hm')

@[expose] public def pushWatchArrSpec (arrs : List ArrayFieldTag) :
    Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      watchPushArrs ⊆ arrs ∧ arrs.Nodup ∧
      WatchHdrBounds h ∧
      ArrLensOk h arrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xffffffff#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xffffffff#32 ∧ w1 ≠ 0xffffffff#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
        (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' arrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (ok = true →
          lit.toNat < 2 * h.cur_vars.toNat ∧
          (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
          watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
          (∀ k < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
          (cnt.toNat = 2 →
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ wsort' = vs.wsort) ∨
            wu' = 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchArr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_push_watch" pushWatchSpec) :
    Γ.Has "kissat_push_watch" (pushWatchArrSpec arrs) := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨hdr, vs, R, hsub, hnd, hb, hlen, hlay, hc1, hc2, hm, hQ⟩
  have hm1 := arrSet_carve_sep hsub hnd (by decide) hm
  refine h (hp, lit, w0, w1, cnt, ()) m Q X ⟨hdr, vs, _, hb, wt_arrLensOk_mono hsub hlen,
    hlay, hc1, hc2, by framecalc using hm1, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m' h'_s vs'_s hb' hlen' hlay' hother htrue hfalse hm'
  let h' := pushWatchHdr hdr wlen' wu'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : hdr.CfgEq h' := wt_pushWatchHdr_cfgEq hdr wlen' wu'
  have hlen_all' : ArrLensOk h' arrs vs' := by
    intro a ha
    by_cases hw : a ∈ watchPushArrs
    · exact hlen' a hw
    · have hsame : vs'.get a = vs.get a := by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchPushArrs) hw
      rw [hsame, hlen a ha]
      cases a <;> cases hdr <;> rfl
  exact hQ ok wvec' wstk' wsort' wlen' wu' m' hb' hlen_all' hlay' hother htrue hfalse
    (arrSet_uncarve_sep hsub hnd (by decide) hcfg
      (fun a _ hnotin => by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchPushArrs) hnotin)
      hm')

@[expose] public def factorUnwatchLargeArrSpec (arrs : List ArrayFieldTag) :
    Spec [i64, i32, i32] [] :=
  fun (hp, lit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      watchBaseArrs ⊆ arrs ∧ arrs.Nodup ∧
      WatchHdrBounds h ∧
      ArrLensOk h arrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' arrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (lit.toNat < 2 * h.cur_vars.toNat →
          watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
          watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
          ∀ k < watchSize wvec' lit.toNat, ∃ j < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + j]?) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          FactorWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' →
        Q () m'

public theorem factorUnwatchLargeArr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec) :
    Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec arrs) := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hsub, hnd, hb, hlen, hlay, hm, hQ⟩
  have hm1 := arrSet_carve_sep hsub hnd (by decide) hm
  refine h (hp, lit, cref, ()) m Q X ⟨hdr, vs, _, hb, wt_arrLensOk_mono hsub hlen,
    hlay, by framecalc using hm1, ?_⟩
  intro wvec' wstk' wu' m' h'_s vs'_s hlen' hlay' hother hself hfw hm'
  let h' := hdr.set_wusable wu'
  let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
  have hcfg : hdr.CfgEq h' := by cases hdr; simp [h', FullHdr.CfgEq, FullHdr.set_wusable]
  have hlen_all' : ArrLensOk h' arrs vs' := by
    intro a ha
    by_cases hw : a ∈ watchBaseArrs
    · exact hlen' a hw
    · have hsame : vs'.get a = vs.get a := by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchBaseArrs) hw
      rw [hsame, hlen a ha]
      cases a <;> cases hdr <;> rfl
  exact hQ wvec' wstk' wu' m' hlen_all' hlay' hother hself hfw
    (arrSet_uncarve_sep hsub hnd (by decide) hcfg
      (fun a _ hnotin => by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchBaseArrs) hnotin)
      hm')

@[expose] public def factorFlushLargeArrSpec (arrs : List ArrayFieldTag) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      watchPushArrs ⊆ arrs ∧ arrs.Nodup ∧
      WatchHdrBounds h ∧
      ArrLensOk h arrs vs ∧
      BinFlushWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h arrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := factorFlushHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' arrs vs' →
        (∀ (alen : Nat) (ar : List (BitVec 32)),
          DenseWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk' ∧
          FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' arrs vs' ⋆ R) m' →
        Q () m'

private theorem binFlushSliceOk_bin_mem {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit off sz k0 : Nat} {w0 : BitVec 32}
    (hs : BinFlushSliceOk F_cur cv wstk lit off sz) (hk0 : k0 < sz)
    (hw0 : wstk[off + k0]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
  induction hs generalizing k0 with
  | empty => omega
  | @bin p rem w1 hp _ _ hlt hent _ ih =>
    cases k0 with
    | zero =>
      simp only [Nat.add_zero] at hw0
      have heq := Option.some.inj (hw0.symm.trans hp)
      subst heq; exact ⟨hlt, hent⟩
    | succ k =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
  | @nonbin p rem w1 hp hnb _ ih =>
    cases k0 with
    | zero =>
      simp only [Nat.add_zero] at hw0
      have heq := Option.some.inj (hw0.symm.trans hp)
      subst heq; exact absurd hnb hbin
    | succ k =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)

private theorem factor_slices_of_forall {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {off rem : Nat},
      (∀ k < rem, ∃ w0, wstk[off + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      DenseWatchSliceOk F_cur cv alen ar wstk lit off rem ∧
      FactorWatchSliceOk F_cur cv alen ar wstk lit off rem
  | _, 0, _ => ⟨.empty, .empty⟩
  | off, rem + 1, h => by
    obtain ⟨w0, hp, hbin, hne, hlt, hent⟩ := h 0 (Nat.zero_lt_succ _)
    have hrec : DenseWatchSliceOk F_cur cv alen ar wstk lit (off + 1) rem ∧
        FactorWatchSliceOk F_cur cv alen ar wstk lit (off + 1) rem :=
      factor_slices_of_forall (off := off + 1) (rem := rem) fun k hk => by
        have := h (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ⟨.bin (by simpa using hp) hbin hne hlt hent hrec.1,
      .bin (by simpa using hp) hbin hne hlt hent hrec.2⟩

public theorem factorFlushLargeArr_of_spec {Γ : Env} (arrs : List ArrayFieldTag)
    (h : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec) :
    Γ.Has "kissat_factor_flush_large" (factorFlushLargeArrSpec arrs) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F_cur, vs, R, hsub, hnd, hb, hlen, hbf, hm, hQ⟩
  have hm1 := arrSet_carve_sep hsub hnd (by decide) hm
  refine h (hp, ()) m Q X ⟨hdr, vs, _, hb, wt_arrLensOk_mono hsub hlen,
    hbf.layout, by framecalc using hm1, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' m' h'_s vs'_s hb' hlen' hlay' hfilt' hm'
  let h' := factorFlushHdr hdr wlen' wu'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : hdr.CfgEq h' := wt_factorFlushHdr_cfgEq hdr wlen' wu'
  have hlen_all' : ArrLensOk h' arrs vs' := by
    intro a ha
    by_cases hw : a ∈ watchPushArrs
    · exact hlen' a hw
    · have hsame : vs'.get a = vs.get a := by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchPushArrs) hw
      rw [hsame, hlen a ha]
      cases a <;> cases hdr <;> rfl
  have hinv : ∀ (alen : Nat) (ar : List (BitVec 32)),
      DenseWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk' ∧
      FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk' := by
    intro alen ar
    have hpair : ∀ l < 2 * h'.cur_vars.toNat,
        DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' l
          (watchOff wvec' l) (watchSize wvec' l) ∧
        FactorWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' l
          (watchOff wvec' l) (watchSize wvec' l) := by
      intro l hl
      refine factor_slices_of_forall fun k hk => ?_
      obtain ⟨w0, hw0, hbin, hne, k0, hk0, hw0_orig⟩ := hfilt' l hl k hk
      obtain ⟨hlt, hent⟩ := binFlushSliceOk_bin_mem (hbf.slices l hl) hk0 hw0_orig hbin
      exact ⟨w0, hw0, hbin, hne, hlt, hent⟩
    exact ⟨⟨hlay', fun l hl => (hpair l hl).1⟩, ⟨hlay', fun l hl => (hpair l hl).2⟩⟩
  exact hQ wvec' wstk' wsort' wlen' wu' m' hb' hlen_all' hinv
    (arrSet_uncarve_sep hsub hnd (by decide) hcfg
      (fun a _ hnotin => by
        cases a <;> first | rfl | exact absurd (by decide : _ ∈ watchPushArrs) hnotin)
      hm')

end LeanQbe.T.Examples.Kissat.Proofs.Factor
