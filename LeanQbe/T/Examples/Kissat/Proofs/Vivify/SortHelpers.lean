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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

/-!
# Shared Sort & Re-Watch Helpers for `kissat_vivify_sort_{schedule,sift}`
(`Proofs.Vivify.SortHelpers`)

Provides:
1. Pure BitVec, Knuth-gap, `array (t := i32)` split/join, and `red_refs` membership helpers.
2. Arena literal-permutation, `ArenaVarsNodup`, and `WatchesInv` / `ModeWatchesInv`
   preservation lemmas (for `mode = 10` re-sorting and `push_watch` re-watching).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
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
    (x >>> (1 : Nat)).toNat = x.toNat / 2 :=
  Common.bv64_ushr1_nat_toNat x

private theorem viv_knuth_gap_step {gap bn3 : BitVec 64}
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
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) :=
  Lib.SortKit.array_i32_split_at a xs k hk

public theorem viv_array_i32_join (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (array (t := i32) a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * xs.length)) ys) =
      array (t := i32) a (xs ++ ys) :=
  Lib.SortKit.array_i32_join a xs ys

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

private theorem viv_slice_perm_toNat {ar0 ar1 : List (BitVec 32)} {cref sz : Nat}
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

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
