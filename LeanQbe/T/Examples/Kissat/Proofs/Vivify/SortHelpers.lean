/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Sort & Re-Watch Helpers for `kissat_vivify_sort_{schedule,sift}`
(`Proofs.Vivify.SortHelpers`)

Provides:
1. Pure BitVec, Knuth-gap, `array (t := i32)` split/join, and `red_refs` membership helpers.
2. Arena literal-permutation, `ArenaVarsNodup`, and `WatchesInv` / `ModeWatchesInv`
   preservation lemmas (for `mode = 10` re-sorting and `push_watch` re-watching).
3. Shared `tarjan_reach` guarded-lookup WP lemma (`viv_tarjan_guard_wp`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure BitVec, Knuth-Gap & `array (t := i32)` Split Helpers -/

public theorem viv_bv64_ushr1_toNat (x : BitVec 64) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  grind (instances := 0)

public theorem viv_bv64_shl1_toNat {x : BitVec 64} (hx : x.toNat < 2 * dimacsBound) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  unfold dimacsBound at hx; grind (instances := 0)

public theorem viv_knuth_gap_step {gap bn3 : BitVec 64}
    (hbn3 : bn3.toNat < dimacsBound) (hlt : gap.toNat < bn3.toNat) :
    (gap * 3#64 + 1#64).toNat = gap.toNat * 3 + 1 := by
  unfold dimacsBound at hbn3; grind (instances := 0)

public theorem viv_knuth_gap_le_bn {gap bn : BitVec 64}
    (hbn : bn.toNat < 2 * dimacsBound) (hlt : gap.toNat < (bn / 3#64).toNat) :
    (gap * 3#64 + 1#64).toNat ≤ bn.toNat := by
  unfold dimacsBound at hbn
  have hdiv : (bn / 3#64).toNat = bn.toNat / 3 := by grind (instances := 0)
  have hlt2 : gap.toNat < bn.toNat / 3 := by rwa [← hdiv]
  have hbn3 : (bn / 3#64).toNat < dimacsBound := by unfold dimacsBound; omega
  have hst := viv_knuth_gap_step hbn3 hlt
  omega

public theorem viv_knuth_gap_div3 {gap : BitVec 64} (hpos : 0 < gap.toNat) :
    (gap / 3#64).toNat < gap.toNat := by
  have hdiv : (gap / 3#64).toNat = gap.toNat / 3 := by grind (instances := 0)
  omega

public theorem viv_array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have h := (array_isArray i32 4 rfl).append a (xs.take k) (xs.drop k)
  rwa [List.take_append_drop, List.length_take_of_le hk] at h

public theorem viv_array_i32_join (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (array (t := i32) a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * xs.length)) ys) =
      array (t := i32) a (xs ++ ys) :=
  ((array_isArray i32 4 rfl).append a xs ys).symm

/-! ## 2. `red_refs` Membership & Arena Bounds Helpers -/

public theorem viv_rr_get_mem {refs : List Nat} {rr : List (BitVec 32)} {bn k : Nat}
    (hk : k < bn) (hkl : k < rr.length) (hmem : ∀ j < bn, (rr[j]?.getD 0#32).toNat ∈ refs) :
    (rr[k]'hkl).toNat ∈ refs := by
  have h := hmem k hk
  rwa [List.getElem?_eq_getElem hkl, Option.getD_some] at h

public theorem viv_rr_set_mem {refs : List Nat} {rr : List (BitVec 32)} {bn idx : Nat}
    {v : BitVec 32} (hrr : ∀ j < bn, (rr[j]?.getD 0#32).toNat ∈ refs)
    (hidx : idx < rr.length) (hv : v.toNat ∈ refs) :
    ∀ j < bn, ((rr.set idx v)[j]?.getD 0#32).toNat ∈ refs := by
  intro j hj
  by_cases hji : j = idx
  · subst hji; rw [List.getElem?_set_self hidx, Option.getD_some]; exact hv
  · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hrr j hj

public theorem viv_rr_swap_mem {refs : List Nat} {rr : List (BitVec 32)} {bn i j : Nat}
    (hi : i < bn) (hj : j < bn) (hil : i < rr.length) (hjl : j < rr.length)
    (hmem : ∀ k < bn, (rr[k]?.getD 0#32).toNat ∈ refs) :
    let rr' := (rr.set i (rr[j]'hjl)).set j (rr[i]'hil)
    ∀ k < bn, (rr'[k]?.getD 0#32).toNat ∈ refs := by
  exact viv_rr_set_mem
    (viv_rr_set_mem hmem hil (viv_rr_get_mem hj hjl hmem))
    (by simp [hjl]) (viv_rr_get_mem hi hil hmem)

public theorem viv_sort_cref_bounds {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {cr : BitVec 32}
    (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length) (hal_bd : al < 2 * dimacsBound)
    (href : cr.toNat ∈ arenaClauseRefs ar al) :
    cr.toNat + 3 ≤ al ∧
    cr.toNat + 3 + (ar[cr.toNat + 2]'(by
      have := (ha.refs_wf cr.toNat href).1; omega)).toNat ≤ al ∧
    cr.toNat < ar.length ∧
    cr.toNat + 2 < ar.length ∧
    cr.toNat < 0x80000000 ∧
    cr ≠ 0xFFFFFFFF#32 := by
  have hwf := ha.refs_wf cr.toNat href
  have hal_32 : cr.toNat + 3 ≤ al := hwf.1
  have har2 : cr.toNat + 2 < ar.length := by omega
  have hsz : (ar[cr.toNat + 2]'har2).toNat = arenaClauseSize ar cr.toNat := by
    unfold arenaClauseSize
    rw [List.getElem?_eq_getElem har2, Option.getD_some]
  unfold dimacsBound at hal_bd
  refine ⟨hal_32, by rw [hsz]; exact Nat.le_trans hwf.2.2.1 hwf.2.2.2.1,
    by omega, har2, by omega, fun h => by
    rw [h] at hal_32; simp at hal_32; omega⟩

/-! ## 3. Arena Literal Permutation & `WatchesInv` Helpers -/

public theorem viv_copy_perm {ar0 ar1 tmp0 tmp1 : List (BitVec 32)} {cref sz : Nat}
    (har0 : cref + 3 + sz ≤ ar0.length) (har1 : ar1.length = ar0.length)
    (htmp0 : sz ≤ tmp0.length) (htmp1 : sz ≤ tmp1.length)
    (hcp0 : ∀ j < sz, tmp0[j]? = ar0[cref + 3 + j]?)
    (hperm : (tmp1.take sz).Perm (tmp0.take sz))
    (hcp1 : ∀ j < sz, ar1[cref + 3 + j]? = tmp1[j]?) :
    (arenaClauseLits ar1 cref).Perm (arenaClauseLits ar0 cref) ∨
      ((ar1.drop (cref + 3)).take sz).Perm ((ar0.drop (cref + 3)).take sz) := by
  right
  have heq0 : tmp0.take sz = (ar0.drop (cref + 3)).take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    have hg := hcp0 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  have heq1 : (ar1.drop (cref + 3)).take sz = tmp1.take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop, List.getElem_take]
    have hg := hcp1 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  rw [heq1, ← heq0]; exact hperm

public theorem viv_slice_perm_toNat {ar0 ar1 : List (BitVec 32)} {cref sz : Nat}
    (hsz0 : arenaClauseSize ar0 cref = sz) (hsz1 : arenaClauseSize ar1 cref = sz)
    (hperm : ((ar1.drop (cref + 3)).take sz).Perm ((ar0.drop (cref + 3)).take sz)) :
    (arenaClauseLits ar1 cref).Perm (arenaClauseLits ar0 cref) := by
  unfold arenaClauseLits
  rw [hsz0, hsz1]
  exact hperm.map BitVec.toNat

public theorem viv_sort_modifyClauseBody {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' : List (BitVec 32)} (hal : al ≤ ar.length) (har_len : ar'.length = ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    {p : Nat} (hp : p ∈ arenaClauseRefs ar al)
    (hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]?)
    (h2 : ar'[p + 2]? = ar[p + 2]?)
    (hperm : ((ar'.drop (p + 3)).take (arenaClauseSize ar p)).Perm
      ((ar.drop (p + 3)).take (arenaClauseSize ar p))) :
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    ArenaPermEq al ar ar' := by
  have hsz' : arenaClauseSize ar' p = arenaClauseSize ar p := by
    unfold arenaClauseSize; rw [h2]
  have hlits_perm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p) :=
    viv_slice_perm_toNat rfl hsz' hperm
  have ⟨ha', hpe⟩ := modifyClauseBody_preserves_arena hal har_len ha hp hout h2 hlits_perm
  exact ⟨ha', fun r hr hng => by
    rw [hpe.1] at hr
    obtain ⟨_, hg, hpr⟩ := hpe.2 r hr
    rw [hg] at hng
    exact (hpr.map (· / 2)).nodup_iff.mpr (hnd r hr hng), hpe⟩

public theorem viv_watchesInv_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : Dense.PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32)
    (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' := by
  obtain ⟨_, _, _, _, hlay', hoth, honT, honF⟩ := hpost
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hpre⟩ := honF rfl hl
      rw [hsz]
      exact watchSliceOk_relocate hpre (hw.slices lit.toNat hl)
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
      rw [hsz]
      exact watchSliceOk_append_large hpre (hw.slices lit.toNat hl) hw0' (hw1' rfl)
        hw0_flag hcref_lt hcref_mem
  · obtain ⟨hsz, hpre⟩ := hoth l hl hll
    rw [hsz]
    exact watchSliceOk_relocate hpre (hw.slices l hl)

public theorem viv_bv32_pw_mask_bit31 (x : BitVec 32) :
    ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
  grind (instances := 0)

public theorem viv_bv32_pw_mask_ne_ff (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  grind (instances := 0)

public theorem viv_bv32_pw_mask_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

public theorem viv_l0_ne_l1_of_nodup {F_cur : List (List Nat)} {cv al cr : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hnd : ArenaVarsNodup al ar) (hcr : cr ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr = false) :
    (ar[cr + 3]?.getD 0#32).toNat ≠ (ar[cr + 4]?.getD 0#32).toNat := by
  have hwf := ha.refs_wf cr hcr
  have hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length := by omega
  have hsz : 3 ≤ arenaClauseSize ar cr := hwf.2.1
  have hl := hnd cr hcr hng
  unfold arenaClauseLits at hl
  rw [List.map_map] at hl
  have hlen : 2 ≤ ((ar.drop (cr + 3)).take (arenaClauseSize ar cr)).length := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; omega
  have hne_div : (((ar.drop (cr + 3)).take (arenaClauseSize ar cr))[0]'(by omega)).toNat / 2 ≠
      (((ar.drop (cr + 3)).take (arenaClauseSize ar cr))[1]'(by omega)).toNat / 2 := by
    have hp := List.pairwise_iff_getElem.mp hl 0 1 (by rw [List.length_map]; omega)
      (by rw [List.length_map]; omega) (by omega)
    simpa only [List.getElem_map, Function.comp_apply] using hp
  have h0_eq : ((ar.drop (cr + 3)).take (arenaClauseSize ar cr))[0]'(by omega) =
      ar[cr + 3]'(by omega) := by
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
  have h1_eq : ((ar.drop (cr + 3)).take (arenaClauseSize ar cr))[1]'(by omega) =
      ar[cr + 4]'(by omega) := by
    simp only [List.getElem_take, List.getElem_drop]
  have h3 : (ar[cr + 3]?.getD 0#32).toNat = (ar[cr + 3]'(by omega)).toNat := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h4 : (ar[cr + 4]?.getD 0#32).toNat = (ar[cr + 4]'(by omega)).toNat := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [h0_eq, h1_eq] at hne_div
  rw [h3, h4]; intro h; exact hne_div (by omega)

public theorem viv_denseWatch_push_ok {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32}
    (hwat : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar
        h.oom h.cur_vars.toNat l (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : Dense.PushWatchPost h wvec wstk lit w0 cref 2#32 true wlen' wvec' wstk' wsort')
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hnot_in : ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec lit.toNat)
      (watchSize wvec lit.toNat), pr.2.toNat ≠ cref.toNat)
    (hslot : ((ar[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (ar[cref.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (ar[cref.toNat + 4]?.getD 0#32).toNat = lit.toNat) :
    ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar
        h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)) := by
  obtain ⟨_, _, _, _, _, hoth, honT, _⟩ := hpost
  intro l hl
  by_cases hll : l = lit.toNat
  · subst hll
    obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
    have hpre_eq :
        arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat) (watchSize wvec lit.toNat) =
        arenaWatchLargePairs wstk (watchOff wvec lit.toNat) (watchSize wvec lit.toNat) :=
      Dense.arenaWatchLargePairs_congr_slice fun j hj => hpre j hj
    have happ : arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat) =
        arenaWatchLargePairs wstk (watchOff wvec lit.toNat) (watchSize wvec lit.toNat) ++
          [(w0, cref)] := by
      rw [hsz, ← hpre_eq]
      exact Dense.arenaWatchLargePairs_append_pair
        (watchSliceOk_relocate hpre (hw.slices lit.toNat hl)) hw0' (hw1' rfl) hw0_flag
    rw [happ]
    have hprev := hwat lit.toNat hl
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hprev.1, by simp, ?_⟩
      rintro x hx y hy heq
      simp only [List.mem_singleton] at hy
      simp only [List.mem_map] at hx
      obtain ⟨pr, hpr_mem, hpr_eq⟩ := hx
      exact hnot_in pr hpr_mem (hpr_eq.trans (heq.trans hy))
    · intro pr hmem
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hprev.2 pr hmem
      · exact ⟨hw0_lt, hcref_mem, fun _ => hslot⟩
  · obtain ⟨hsz, hpre⟩ := hoth l hl hll
    have heq : arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := by
      rw [hsz]; exact Dense.arenaWatchLargePairs_congr_slice fun j hj => hpre j hj
    rw [heq]; exact hwat l hl

public theorem viv_denseWatch_push_false {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32}
    (hwat : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar
        h.oom h.cur_vars.toNat l (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hpost : Dense.PushWatchPost h wvec wstk lit w0 cref 2#32 false wlen' wvec' wstk' wsort') :
    ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar
        1#64 h.cur_vars.toNat l
        (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)) := by
  obtain ⟨_, _, _, _, _, hoth, _, honF⟩ := hpost
  intro l hl
  have heq : arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
      arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := by
    by_cases hll : l = lit.toNat
    · subst hll; obtain ⟨hsz, hpre⟩ := honF rfl hl
      rw [hsz]; exact Dense.arenaWatchLargePairs_congr_slice fun j hj => hpre j hj
    · obtain ⟨hsz, hpre⟩ := hoth l hl hll
      rw [hsz]; exact Dense.arenaWatchLargePairs_congr_slice fun j hj => hpre j hj
  rw [heq]
  have hprev := hwat l hl
  exact ⟨hprev.1, fun pr hmem => ⟨(hprev.2 pr hmem).1, (hprev.2 pr hmem).2.1,
    fun hc => absurd hc (by decide)⟩⟩

public theorem viv_bv64_shl1_add1 {x : BitVec 64} (hx : x.toNat < 2 * dimacsBound) :
    (x <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  unfold dimacsBound at hx; grind (instances := 0)

public theorem viv_rr_append_mem {refs : List Nat} {rrLo rrHi : List (BitVec 32)} {bn : Nat}
    (hlo_len : rrLo.length = bn)
    (hmem : ∀ k < bn, (rrLo[k]?.getD 0#32).toNat ∈ refs) :
    ∀ k < bn, ((rrLo ++ rrHi)[k]?.getD 0#32).toNat ∈ refs := by
  intro k hk
  have h := hmem k hk
  rwa [List.getElem?_append_left (by omega)]

public theorem viv_rr_take_mem {refs : List Nat} {rr : List (BitVec 32)} {bn : Nat}
    (hmem : ∀ k < bn, (rr[k]?.getD 0#32).toNat ∈ refs) :
    ∀ k < bn, ((rr.take bn)[k]?.getD 0#32).toNat ∈ refs := by
  intro k hk
  rw [List.getElem?_take_of_lt hk]
  exact hmem k hk

public theorem viv_swap_lits_modifyClauseBody {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    {p pos best : Nat} (hp : p ∈ arenaClauseRefs ar al)
    (hpos : pos < arenaClauseSize ar p) (hbest : best < arenaClauseSize ar p)
    (hbd : p + 3 + arenaClauseSize ar p ≤ ar.length) :
    let pa := p + 3 + pos; let pb := p + 3 + best
    let ar' := (ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    ArenaPermEq al ar ar' := by
  intro pa pb ar'
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := by
    intro i hi
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h2 : ar'[p + 2]? = ar[p + 2]? := by
    dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hperm := swapClauseLits_perm (ar := ar) (p := p) (sz := arenaClauseSize ar p)
    hpos hbest hbd
  have hsz' : arenaClauseSize ar' p = arenaClauseSize ar p := by
    unfold arenaClauseSize; rw [h2]
  have hlits_perm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p) := by
    unfold arenaClauseLits; rw [hsz']; exact hperm
  have ⟨ha', hpe⟩ := modifyClauseBody_preserves_arena hal hlen' ha hp hout h2 hlits_perm
  exact ⟨ha', fun r hr hng => by
    rw [hpe.1] at hr
    obtain ⟨_, hg, hpr⟩ := hpe.2 r hr
    rw [hg] at hng
    exact (hpr.map (· / 2)).nodup_iff.mpr (hnd r hr hng), hpe⟩

public theorem viv_set_search_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    {p : Nat} (hp : p ∈ arenaClauseRefs ar al) (v : BitVec 32) :
    let ar' := ar.set (p + 1) v
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧ ArenaPermEq al ar ar' := by
  intro ar'
  have hwf := ha.refs_wf p hp
  have hperm : ((ar'.drop (p + 3)).take (arenaClauseSize ar p)).Perm
      ((ar.drop (p + 3)).take (arenaClauseSize ar p)) := by
    refine List.Perm.of_eq (List.ext_getElem? fun i => ?_)
    by_cases hi : i < arenaClauseSize ar p
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
        List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
    · rw [List.getElem?_take, List.getElem?_take, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact viv_sort_modifyClauseBody hal (by simp [ar']) ha hnd hp
    (fun i hi => by dsimp only [ar']; rw [List.getElem?_set_ne (by omega)])
    (by dsimp only [ar']; rw [List.getElem?_set_ne (by omega)]) hperm

/-! ## 4. Shared `tarjan_reach` Guarded-Lookup WP Lemma -/

/-- Guarded count lookup `((u64)lit < nlits) ? cnt[lit] : 0u` used across both
`kissat_vivify_sort_schedule` and `kissat_vivify_sort_sift`. -/
public theorem viv_tarjan_guard_wp {Γ : Env} {Q : Post []} {X : XPost}
    {cntPtr nlits : BitVec 64} {cnt : List (BitVec 32)} {cv : Nat}
    {R : Mem 64 → Prop} {mi : Mem 64} (x : BitVec 32)
    (hnlits : nlits = BitVec.ofNat 64 cv <<< (1 : Nat))
    (hcnt : 2 * cv ≤ cnt.length)
    (J : Cont [i32]) (hJ : ∀ v : BitVec 32, J (v, ()) mi)
    (hm : (array (t := i32) cntPtr cnt ⋆ R) mi) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool (by decide),
            args := (.var p.1, .var nlits, ()) } fun p =>
        Expr.jnz (.var p.1)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (.var p.1, .imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (.var cntPtr, .var p.1, ()) } fun p =>
            Expr.load i32 (.var p.1) fun ld => Expr.jump J (.var ld, ()))
          (Expr.jump J (.imm 0, ()))) mi := by
  subst hnlits
  sym => fsteps_nogrp

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
