/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_collect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Clause Collection Helpers (`Proofs.Walk.CollectHelpers`)

Shared memory predicates, BitVec/Nat arithmetic lemmas, and Loop 2 proof for
`kissat_walk_collect_clauses`. `framecalc.check = true`, `0` `public section`,
`0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Walk
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- Unfolded separation predicate for `walkCollectArrs` with mutable `arena` & `scratch_buf`. -/
public abbrev CollectMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (ag ni : BitVec 64) (ar scr : List (BitVec 32))
    (m : Mem 64) : Prop :=
  (Eq (((h.set_arena_garbage ag).set_num_irred ni).At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆
    array (t := i32) h.arena ar ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

/-- Arena preservation summary maintained across `kissat_walk_collect_clauses` Loop 2. -/
public structure CollectArenaPres (cv alen : Nat) (ar0 ar : List (BitVec 32)) : Prop where
  len_eq : ar.length = ar0.length
  refs_eq : arenaClauseRefs ar alen = arenaClauseRefs ar0 alen
  perm : ArenaRefsGarbPerm alen ar0 ar
  clauses : ∀ F_cur, ArenaClausesInv F_cur cv alen ar0 → ArenaClausesInv F_cur cv alen ar
  nodup : ArenaVarsNodup alen ar0 → ArenaVarsNodup alen ar
  srch : arenaLargeSrchOk (arenaClauseRefs ar0 alen) ar0 →
    arenaLargeSrchOk (arenaClauseRefs ar alen) ar
  watches : ∀ F_cur wlen wvec wstk,
    WatchesInv F_cur cv alen wlen ar0 wvec wstk →
    WatchesInv F_cur cv alen wlen ar wvec wstk

public theorem collectArenaPres_refl {cv alen : Nat} {ar : List (BitVec 32)} :
    CollectArenaPres cv alen ar ar :=
  ⟨rfl, rfl, arenaRefsGarbPerm_refl, fun _ h => h, fun h => h, fun h => h, fun _ _ _ _ h => h⟩

public theorem collectArenaPres_trans {cv alen : Nat} {a b c : List (BitVec 32)}
    (h12 : CollectArenaPres cv alen a b) (h23 : CollectArenaPres cv alen b c) :
    CollectArenaPres cv alen a c :=
  ⟨h23.len_eq.trans h12.len_eq, h23.refs_eq.trans h12.refs_eq,
    arenaRefsGarbPerm_trans h12.perm h23.perm,
    fun F h => h23.clauses F (h12.clauses F h),
    fun h => h23.nodup (h12.nodup h),
    fun h => h23.srch (h12.srch h),
    fun F wl wv ws h => h23.watches F wl wv ws (h12.watches F wl wv ws h)⟩

private theorem arenaScanRefs_next_uncond {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, alen - pos ≤ fuel →
      r ∈ arenaScanRefs ar alen pos fuel →
      arenaNextOff ar alen r + 3 ≤ alen →
      arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel
  | 0, _, _, _, hr, _ => by simp only [arenaScanRefs, List.not_mem_nil] at hr
  | fuel + 1, pos, r, hfl, hr, hmore => by
    unfold arenaScanRefs at hr ⊢; split at hr
    · rename_i hle
      simp only [hle, ↓reduceIte, List.mem_cons] at hr ⊢
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases hr with rfl | hrest
      · right
        cases fuel with
        | zero => omega
        | succ f' =>
          unfold arenaScanRefs
          simp only [hmore, ↓reduceIte, List.mem_cons, true_or]
      · exact Or.inr (arenaScanRefs_next_uncond (by omega) hrest hmore)
    · simp only [List.not_mem_nil] at hr

private theorem arenaNextOff_lt_size_le {ar : List (BitVec 32)} {alen r : Nat}
    (h3 : r + 3 ≤ alen) (hlt : arenaNextOff ar alen r < alen) :
    r + 3 + arenaClauseSize ar r ≤ arenaNextOff ar alen r := by
  have hnot1 : ¬ (r + 3 > alen) := by omega
  unfold arenaNextOff at hlt ⊢
  simp only [hnot1, ↓reduceIte] at hlt ⊢
  split at hlt
  · omega
  · rename_i hnot2
    simp only [hnot2, ↓reduceIte]
    split
    · exact (arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := r + 3 + (ar[r + 2]?.getD 0#32).toNat)
        (fuel := alen - (r + 3 + (ar[r + 2]?.getD 0#32).toNat)) (by omega)).1
    · exact Nat.le_refl _

private theorem watchSliceOk_refs_mono {F : List (List Nat)} {cv al : Nat}
    {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al)
    (h : WatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F cv al ar' wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hw0 hfl hne hlt hent _ ih => exact .bin hw0 hfl hne hlt hent ih
  | large hw0 hw1 hfl hlt hcr _ ih => exact .large hw0 hw1 hfl hlt (hrefs _ hcr) ih

private theorem collect_mark_garb_pres {cv alen cref : Nat} {ar : List (BitVec 32)}
    (hal_le : alen ≤ ar.length) (hcr_ref : cref ∈ arenaClauseRefs ar alen)
    (hcr_bd : cref + 3 ≤ alen) (hcr_end : cref + 3 + arenaClauseSize ar cref ≤ alen) :
    let ar' := ar.set cref ((ar[cref]?.getD 0#32) ||| 0x00080000#32)
    CollectArenaPres cv alen ar ar' := by
  intro ar'
  have har_lt : cref < ar.length := by omega
  have hget_c : ar[cref]? = some (arenaHdr ar cref) := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem har_lt, Option.getD_some]
  have ha_c : ar'[cref]? = some (arenaHdr ar cref ||| 0x00080000#32) :=
    List.getElem?_set_self har_lt
  have hbits := bv32_or_garb_bits (arenaHdr ar cref)
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr
    rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hrb := (arenaScanRefs_mem_bounds hr).2
      have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r) hrb
      exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
        (List.getElem?_set_ne (by omega)) (fun k _ hk => List.getElem?_set_ne (by omega))
    · subst hrc
      have hnot2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) := by
        change ¬ (r + 3 + arenaClauseSize ar r > alen); omega
      have h2eq : ar'[r + 2]? = ar[r + 2]? := List.getElem?_set_ne (by omega)
      unfold arenaNextOff
      simp only [show ¬ (r + 3 > alen) from by omega, ↓reduceIte, h2eq, hnot2,
        ha_c, Option.getD_some, hbits.2.2]
      rw [show ar[r]?.getD 0#32 = arenaHdr ar r from rfl]
      split
      · exact arenaSkipShrk_congr (ar1 := ar) (ar2 := ar') fun k hk _ =>
          List.getElem?_set_ne (by omega)
      · rfl
    · have hnc := arenaScanRefs_disjoint hcr_ref hr hgt
      have hcb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := cref) hcr_bd
      exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
        (List.getElem?_set_ne (by omega)) (fun k hk _ => List.getElem?_set_ne (by omega))
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen := arenaClauseRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr; unfold arenaClauseSize; dsimp only [ar']
    rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r)
        (arenaScanRefs_mem_bounds hr).2
      rw [List.getElem?_set_ne (by omega)]
    · subst hrc; rw [List.getElem?_set_ne (by omega)]
    · rw [List.getElem?_set_ne (by omega)]
  have hlits_eq : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr
    have hbd_r : r + 3 + arenaClauseSize ar r ≤ alen →
        r + 3 + arenaClauseSize ar r ≤ ar.length := fun h => by omega
    rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hlt_al : arenaNextOff ar alen r < alen := by omega
      have hle := arenaNextOff_lt_size_le (arenaScanRefs_mem_bounds hr).2 hlt_al
      refine arenaClauseLits_eq_of_hold (hbd_r (by omega))
        (by rw [List.length_set, hsz_eq r hr]; exact hbd_r (by omega)) (hsz_eq r hr) ?_
      intro j hj; exact List.getElem?_set_ne (by omega)
    · subst hrc
      refine arenaClauseLits_eq_of_hold (hbd_r hcr_end)
        (by rw [List.length_set, hsz_eq _ hr]; exact hbd_r hcr_end) (hsz_eq _ hr) ?_
      intro j hj; exact List.getElem?_set_ne (by omega)
    · unfold arenaClauseLits
      rw [hsz_eq r hr]
      have hlen' : ar'.length = ar.length := List.length_set
      have hdrop : (ar'.drop (r + 3)).take (arenaClauseSize ar r) =
          (ar.drop (r + 3)).take (arenaClauseSize ar r) := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, hlen']
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop, ar', List.getElem_set]
          split
          · omega
          · rfl
      rw [hdrop]
  have hperm : ArenaRefsGarbPerm alen ar ar' := by
    refine ⟨hrefs, fun r hr => ⟨hsz_eq r hr, fun hg => ?_, by rw [hlits_eq r hr]⟩⟩
    by_cases hrc : r = cref
    · subst hrc; unfold arenaClauseGarb arenaHdr
      rw [ha_c, Option.getD_some, bne_iff_ne]; exact hbits.1
    · unfold arenaClauseGarb arenaHdr at hg ⊢
      dsimp only [ar']; rwa [List.getElem?_set_ne (Ne.symm hrc)]
  have hclauses : ∀ F_cur, ArenaClausesInv F_cur cv alen ar → ArenaClausesInv F_cur cv alen ar' :=
    fun F_cur ha => by
      have hmg := arenaClausesInv_markGarb hal_le ha hcr_ref
      rw [show arenaHdr ar cref = ar[cref]?.getD 0#32 from rfl] at hmg
      exact hmg.2.1
  have hnd : ArenaVarsNodup alen ar → ArenaVarsNodup alen ar' := fun hnd0 r hr hng => by
    rw [hrefs] at hr
    have hmeta := hperm.2 r hr
    have hng0 : arenaClauseGarb ar r = false := by
      cases hg : arenaClauseGarb ar r
      · rfl
      · have h1 := hmeta.2.1 hg; rw [hng] at h1; cases h1
    rw [hlits_eq r hr]
    exact hnd0 r hr hng0
  have hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar →
      arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := fun hs r hr hng => by
    rw [hrefs] at hr
    rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r)
        (arenaScanRefs_mem_bounds hr).2
      have e0 : ar'[r]? = ar[r]? := List.getElem?_set_ne (by omega)
      have e1 : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne (by omega)
      have e2 : ar'[r + 2]? = ar[r + 2]? := List.getElem?_set_ne (by omega)
      rw [e0] at hng; rw [e1, e2]; exact hs r hr hng
    · subst hrc; rw [ha_c, Option.getD_some] at hng
      exact absurd (bne_iff_ne.mpr hbits.1) (by rw [hng]; decide)
    · have e0 : ar'[r]? = ar[r]? := List.getElem?_set_ne (by omega)
      have e1 : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne (by omega)
      have e2 : ar'[r + 2]? = ar[r + 2]? := List.getElem?_set_ne (by omega)
      rw [e0] at hng; rw [e1, e2]; exact hs r hr hng
  have hwat : ∀ F_cur wlen wvec wstk,
      WatchesInv F_cur cv alen wlen ar wvec wstk →
      WatchesInv F_cur cv alen wlen ar' wvec wstk := fun F_cur wlen wvec wstk hw =>
    ⟨hw.layout, fun l hl =>
      watchSliceOk_refs_mono (fun r hr => hrefs ▸ hr) (hw.slices l hl)⟩
  exact ⟨List.length_set, hrefs, hperm, hclauses, hnd, hsrch, hwat⟩

/-- Capacity invariant maintained across `kissat_walk_collect_clauses` loops. -/
public abbrev CollectFit (h : FullHdr) (ncl tot : BitVec 64) (full : Bool) : Prop :=
  full = false →
    ncl.toNat ≤ h.scratch_cap.toNat ∧
    tot.toNat ≤ h.scratch_cap.toNat ∧
    2200 + 5 * ncl.toNat + tot.toNat ≤ h.scratch_cap.toNat

private theorem collect_bv64_shl1_nat (x : BitVec 64) :
    (x <<< (1 : Nat)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.pow_one]
  rw [Nat.mul_comm]

private theorem collect_bv64_shl1_bv (x : BitVec 64) :
    (x <<< (1 : BitVec 64)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (x <<< (1 : BitVec 64).toNat).toNat = _
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.pow_one, Nat.mul_comm]

private theorem collect_bin_bounds {ncl tot scap : Nat}
    (hsc : scap < 2 ^ 28) (hn : ncl ≤ scap) (ht : tot ≤ scap)
    (hc1 : ¬ scap < (ncl + 1) % 2 ^ 64)
    (hc2 : ¬ scap < (tot + 2) % 2 ^ 64)
    (hc3 : ¬ scap < (2200 + 5 * ((ncl + 1) % 2 ^ 64) + tot + 2) % 2 ^ 64) :
    ncl + 1 ≤ scap ∧ tot + 2 ≤ scap ∧ 2200 + 2 * ncl + 1 < scap ∧
      2200 + 5 * (ncl + 1) + (tot + 2) ≤ scap := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc1 hc2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc3
  omega

private theorem collect_arena_bounds {ncl tot csz scap : Nat}
    (hsc : scap < 2 ^ 28) (hn : ncl ≤ scap) (ht : tot ≤ scap) (hcsz : csz ≤ scap)
    (hc1 : ¬ scap < (ncl + 1) % 2 ^ 64)
    (hc2 : ¬ scap < (tot + csz) % 2 ^ 64)
    (hc3 : ¬ scap < (2200 + 5 * ((ncl + 1) % 2 ^ 64) + tot + csz) % 2 ^ 64) :
    ncl + 1 ≤ scap ∧ tot + csz ≤ scap ∧ 2200 + 2 * ncl + 1 < scap ∧
      2200 + 5 * (ncl + 1) + (tot + csz) ≤ scap := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc1 hc2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc3
  omega

private theorem collect_k1_lt {k endv : Nat}
    (hk : k < endv) (hend : endv < 2 ^ 33)
    (hc : (k + 1) % 2 ^ 64 < endv) :
    k + 1 < endv := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc

private theorem collect_bv64_2200_shl1 {x : BitVec 64} (hx : 2200 + 2 * x.toNat < 2 ^ 64) :
    (2200#64 + (x <<< (1 : Nat))).toNat = 2200 + 2 * x.toNat := by
  have h1 : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  wnf_omega

private theorem collect_bv64_2200_shl1_1 {x : BitVec 64} (hx : 2200 + 2 * x.toNat + 1 < 2 ^ 64) :
    (2200#64 + (x <<< (1 : Nat)) + 1#64).toNat = 2200 + 2 * x.toNat + 1 := by
  have h1 : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  wnf_omega

private theorem collect_arenaSkipShrk_le (ar : List (BitVec 32)) (alen p k : Nat)
    (hp : p ≤ alen) :
    Spec.Arena.arenaSkipShrk ar alen p k ≤ alen := by
  induction k generalizing p with
  | zero => unfold Spec.Arena.arenaSkipShrk; exact Nat.min_le_right p alen
  | succ k ih =>
    unfold Spec.Arena.arenaSkipShrk
    split
    · split
      · exact ih _ (by omega)
      · omega
    · exact Nat.le_refl _

private theorem collect_arenaNextOff_le (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref ≤ alen := by
  unfold Spec.Arena.arenaNextOff
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact collect_arenaSkipShrk_le _ _ _ _ (by omega)
      · omega

c0_subexpr! collectArenaLoopSub from kissat_walk_collect_clauses_body at
  [to_jnz 3, jnzF, to_group, body 0, body 0]
private c0_subexpr! collectArenaJSub from collectArenaLoopSub at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_jnz, jnzT, entry]
c0_subexpr! collectWatchKSub from kissat_walk_collect_clauses_body at
  [to_jnz 3, jnzF, to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzF, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group]

/-- C0 AST of Loop 2's inner clause-literal scan (`while (j < csz)`). -/
private noncomputable abbrev collectArenaJExpr (hp cref two_v vals arena : Val i64)
    (hdr csz : Val i32) (Js_out : Cont [.bool, i64, i32]) : Expr Val Cont [i64] :=
  collectArenaJSub hp two_v vals arena cref hdr csz (Js_out, ())

private theorem collect_arena_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ag ni cref two_v : BitVec 64} {ar scr : List (BitVec 32)} {mA : Mem 64}
    {hdr csz : BitVec 32} {Js_out : Cont [.bool, i64, i32]}
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : ar.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h2v : two_v.toNat = 2 * h.cur_vars.toNat)
    (hc_end : (cref.toNat + 3 + csz.toNat) % 2 ^ 64 ≤ h.arena_len.toNat)
    (hcr_le : cref.toNat ≤ h.arena_len.toNat)
    (hcsz_pos : 3 ≤ csz.toNat)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 62)
    (hhdr_eq : hdr = ar[cref.toNat]?.getD 0#32)
    (hcsz_eq : csz = ar[cref.toNat + 2]?.getD 0#32)
    (hmA : CollectMem h hp vs R ag ni ar scr mA)
    (hJs : ∀ rsat un_cnt j ag' ni' ar' m',
      (rsat = false → ag' = ag ∧ ni' = ni ∧ ar' = ar ∧ un_cnt.toNat ≤ csz.toNat) →
      (rsat = true →
        ar' = ar.set cref.toNat (ar[cref.toNat]?.getD 0#32 ||| 0x00080000#32) ∧
        ar'.length = ar.length ∧
        CollectArenaPres h.cur_vars.toNat h.arena_len.toNat ar ar') →
      CollectMem h hp vs R ag' ni' ar' scr m' →
      Js_out (rsat, un_cnt, j, ()) m') :
    wp Γ Q X
      (collectArenaJExpr hp cref two_v h.values h.arena hdr csz Js_out)
      mA := by
  subst hhdr_eq
  have hcr_ar : cref.toNat < ar.length := by wnf_omega
  have hcr_idx : (cref * 4#64).toNat / 4 = cref.toNat := by wnf_omega
  have hhdr_eq : ar[(cref * 4#64).toNat / 4]?.getD 0#32 = ar[cref.toNat]?.getD 0#32 := by
    rw [hcr_idx]
  refine wp_loop_inv
    (Inv := fun (un_cnt, j, ()) mJ =>
      un_cnt.toNat ≤ j.toNat ∧ j.toNat ≤ csz.toNat ∧ mJ = mA)
    (μ := fun (_, j, ()) _ => csz.toNat - j.toNat)
    (fun _ _ => by
      sym => fsteps_nogrp; ftactic => exact ⟨Nat.zero_le _, rfl⟩)
    (fun _ ⟨un_cnt, j, ⟨⟩⟩ mJ ⟨hun_le, hj_le, hmJ⟩ ihJ => by
      rw [hmJ, Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_lt : j.toNat < csz.toNat := by assumption
            have har_j : (cref + 3#64 + j.setWidth 64).toNat < ar.length := by
              have hjw := j.isLt
              have hc_e : cref.toNat + 3 + csz.toNat < 2 ^ 64 := by wnf_omega
              wnf_omega
            refine wp_join_group
              (fun (_rs, un2, ()) m2 =>
                un2.toNat ≤ j.toNat + 1 ∧ m2 = mA)
              (fun _ ⟨_rs, un2, ⟨⟩⟩ m2 ⟨hun2_le, hm2⟩ => by
                rw [hm2, Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => have hjw := j.isLt; wnf_omega
                  · ftactic =>
                      have hjw := j.isLt
                      exact ⟨by wnf_omega, by wnf_omega, rfl⟩)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hAG_rw :
                          ((h.set_arena_garbage ag).set_num_irred ni).arena = h.arena := by
                        cases h; rfl
                      have hmA' : (Eq (((h.set_arena_garbage ag).set_num_irred ni).toBytes.At hp) ⋆
                          array (t := i8) h.values vs.values ⋆
                          array (t := i32) h.watch_vec vs.watch_vec ⋆
                          array (t := i32) h.watch_stk vs.watch_stk ⋆
                          array (t := i32) ((h.set_arena_garbage ag).set_num_irred ni).arena ar ⋆
                          array (t := i32) h.scratch_buf scr ⋆ R) mA := by
                        rw [hAG_rw]; exact hmA
                      sym =>
                        fsteps_nogrp; ftactic =>
                        rename_i ar' har'_eq har'_len _hm_st0 m_st1 hm_st1
                        refine wp_join0
                          (fun m4 => ∃ ni4,
                            CollectMem h hp vs R
                              (ag + 3#64 + csz.setWidth 64) ni4 ar' scr m4)
                          (fun _ m4 ⟨ni4, hm4⟩ => by
                            sym =>
                              fsteps_nogrp; ftactic =>
                              have har'_eq' : ar' =
                                  ar.set cref.toNat
                                    (ar[cref.toNat]?.getD 0#32 ||| 0x00080000#32) := by
                                rw [har'_eq]; try congr 1
                                all_goals rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
                              have hpres : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat
                                  ar ar' := by
                                rw [har'_eq']
                                exact collect_mark_garb_pres (by wnf_omega) hcr_ref
                                  (by wnf_omega)
                                  (by unfold arenaClauseSize; rw [← hcsz_eq]; wnf_omega)
                              exact hJs true un_cnt j (ag + 3#64 + csz.setWidth 64) ni4 ar' m4
                                (fun hf => absurd hf (by decide))
                                (fun _ => ⟨har'_eq', har'_len, hpres⟩) hm4)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i m_st2 hm_st2
                                  refine ⟨ni - 1#64, ?_⟩
                                  have heq_hdr :
                                      (((h.set_arena_garbage ag).set_num_irred
                                        ni).set_arena_garbage
                                          (ag + 3#64 + csz.setWidth 64)).set_num_irred
                                          (ni - 1#64) =
                                        (h.set_arena_garbage
                                          (ag + 3#64 + csz.setWidth 64)).set_num_irred
                                          (ni - 1#64) := by cases h; rfl
                                  rw [heq_hdr] at hm_st2
                                  exact by framecalc using hm_st2
                              · ftactic =>
                                  refine ⟨ni, ?_⟩
                                  have heq_hdr :
                                      ((h.set_arena_garbage ag).set_num_irred
                                        ni).set_arena_garbage
                                          (ag + 3#64 + csz.setWidth 64) =
                                        (h.set_arena_garbage
                                          (ag + 3#64 + csz.setWidth 64)).set_num_irred
                                          ni := by cases h; rfl
                                  rw [heq_hdr] at hm_st1
                                  exact by framecalc using hm_st1)
                  · ftactic =>
                      refine wp_join_group
                        (fun (un3, ()) m3 => un3.toNat ≤ j.toNat + 1 ∧ m3 = mA)
                        (fun _ ⟨un3, ⟨⟩⟩ m3 ⟨hun3_le, hm3⟩ => by
                          rw [hm3, Blocks.get_here]
                          sym => fsteps_nogrp; ftactic => exact ⟨hun3_le, rfl⟩)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨by
                                  change (un_cnt.toNat + 1) % 2 ^ 64 ≤ j.toNat + 1
                                  rw [Nat.mod_eq_of_lt (by wnf_omega)]; wnf_omega, rfl⟩
                            · ftactic => exact ⟨by wnf_omega, rfl⟩)
                  · ftactic => exact ⟨by wnf_omega, rfl⟩)
        · ftactic =>
            exact hJs false un_cnt j ag ni ar mA (fun _ => ⟨rfl, rfl, rfl, by wnf_omega⟩)
              (fun ht => absurd ht (by decide)) hmA)

/-- C0 AST of Loop 2 (`while (cref + 3 <= alen && !full)`) + return in `collect_clauses`. -/
public noncomputable abbrev collectArenaLoopExpr (hp two_v scap alen vals arena scr ncl0 tot0 : Val
  i64)
    (full0 : Val .bool) : Expr Val Cont [i64] :=
  collectArenaLoopSub hp scap two_v alen vals arena scr ncl0 tot0 full0

private theorem list_getElem_eq_getD {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hij : i = j) (d : α) :
    xs[i]'hi = xs[j]?.getD d := by
  subst hij; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem collect_arena_j_call_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {agA niA cref two_v : BitVec 64} {arA scrA : List (BitVec 32)} {mA : Mem 64}
    {i1 i2 : Nat} (hi1 : i1 < arA.length) (hi2 : i2 < arA.length)
    (hi1_eq : i1 = cref.toNat) (hi2_eq : i2 = cref.toNat + 2)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : arA.length = vs.arena.length) (hvs_ar : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h2v : two_v.toNat = 2 * h.cur_vars.toNat)
    (hc_e : (cref.toNat + 3 + (arA[i2]'hi2).toNat) % 2 ^ 64 ≤ h.arena_len.toNat)
    (hcr_le : cref.toNat ≤ h.arena_len.toNat)
    (hcsz_ge3 : 3 ≤ (arA[i2]'hi2).toNat)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs arA h.arena_len.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 62)
    (hmA : CollectMem h hp vs R agA niA arA scrA mA)
    (Js_r : Cont [.bool, i64, i32])
    (hJs_r : ∀ (p_r : Tup Val [.bool, i64, i32]) (mJ : Mem 64),
      let (rsat, un_cnt, _jo, ()) := p_r
      (∃ agJ niJ arJ, arJ.length = vs.arena.length ∧
        CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA arJ ∧
        (rsat = false → un_cnt.toNat ≤ h.arena_len.toNat) ∧
        CollectMem h hp vs R agJ niJ arJ scrA mJ) →
      Js_r p_r mJ) :
    wp Γ Q X
      (collectArenaJExpr hp cref two_v h.values h.arena (arA[i1]'hi1) (arA[i2]'hi2) Js_r)
      mA := by
  have hhdr_eq : (arA[i1]'hi1) = arA[cref.toNat]?.getD 0#32 :=
    list_getElem_eq_getD arA hi1 hi1_eq 0#32
  have hcsz_eq : (arA[i2]'hi2) = arA[cref.toNat + 2]?.getD 0#32 :=
    list_getElem_eq_getD arA hi2 hi2_eq 0#32
  exact collect_arena_j_wp hvals_len (har_len.trans hvs_ar) hal_le hcv_le h2v hc_e hcr_le
    hcsz_ge3 hcr_ref hal_lt hhdr_eq hcsz_eq hmA
    fun rsat un_cnt j ag' ni' ar' m' hf ht hm' => by
      by_cases hr : rsat = true
      · subst hr
        obtain ⟨_, har'len, hpres⟩ := ht rfl
        exact hJs_r (true, un_cnt, j, ()) m'
          ⟨ag', ni', ar', har'len.trans har_len, hpres, fun h => absurd h (by decide), hm'⟩
      · have hrf : rsat = false := by cases rsat; rfl; exact absurd rfl hr
        subst hrf
        obtain ⟨hag', hni', har', hun_le⟩ := hf rfl
        have hcsz_le : (arA[i2]'hi2).toNat ≤ h.arena_len.toNat := by
          have := (arA[i2]'hi2).isLt; wnf_omega
        exact hJs_r (false, un_cnt, j, ()) m'
          ⟨ag', ni', ar', by rw [har']; exact har_len,
            by rw [har']; exact collectArenaPres_refl,
            fun _ => by wnf_omega, hm'⟩

/-- Soundness of Loop 2 + return for `kissat_walk_collect_clauses`. -/
public theorem collect_arena_loop_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp two_v ncl0 tot0 : BitVec 64} {full0 : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {scrE : List (BitVec 32)} {mE : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hQ : ∀ (ag' ni' : BitVec 64) (ar' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      let h' := (h.set_arena_garbage ag').set_num_irred ni'
      ar'.length = vs.arena.length →
      scr'.length = vs.scratch_buf.length →
      CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar' →
      (Eq (h'.At hp) ⋆ ArrSet h' walkCollectArrs
        ((vs.set .arena ar').set .scratch_buf scr') ⋆ R) m' →
      Q (r, ()) m')
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2v : two_v.toNat = 2 * h.cur_vars.toNat)
    (hscrE : scrE.length = vs.scratch_buf.length)
    (hokE : CollectFit h ncl0 tot0 full0)
    (hmE : CollectMem h hp vs R h.arena_garbage h.num_irred vs.arena scrE mE) :
    wp Γ Q X
      (collectArenaLoopExpr hp two_v h.scratch_cap h.arena_len h.values h.arena h.scratch_buf
        ncl0 tot0 full0) mE := by
  have hcfg_agni : ∀ ag ni : BitVec 64,
      h.CfgEq ((h.set_arena_garbage ag).set_num_irred ni) := fun _ _ => by cases h; rfl
  have hptr_eq : ∀ ag ni : BitVec 64,
      ((h.set_arena_garbage ag).set_num_irred ni).values = h.values ∧
      ((h.set_arena_garbage ag).set_num_irred ni).watch_vec = h.watch_vec ∧
      ((h.set_arena_garbage ag).set_num_irred ni).watch_stk = h.watch_stk ∧
      ((h.set_arena_garbage ag).set_num_irred ni).arena = h.arena ∧
      ((h.set_arena_garbage ag).set_num_irred ni).scratch_buf = h.scratch_buf :=
    fun _ _ => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine wp_join_group
    (fun (nclR, totR, fullR, crefR, ()) mR =>
      ∃ agR niR arR scrR, arR.length = vs.arena.length ∧ scrR.length = vs.scratch_buf.length ∧
        CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena arR ∧
        CollectMem h hp vs R agR niR arR scrR mR)
    (fun _ ⟨nclR, totR, fullR, crefR, ⟨⟩⟩ mR
        ⟨agR, niR, arR, scrR, harR, hscrR, hpresR, hmR⟩ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine hQ agR niR arR scrR 0#64 mR harR hscrR hpresR ?_
            simp only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
            have hp := hptr_eq agR niR
            rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
            framecalc using hmR
        · ftactic =>
            refine hQ agR niR arR scrR _ mR harR hscrR hpresR ?_
            simp only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
            have hp := hptr_eq agR niR
            rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
            framecalc using hmR)
    (fun _ _ => by
      refine wp_loop_inv
        (Inv := fun (nclA, totA, fullA, cref, ()) mA =>
          ∃ agA niA arA scrA,
            arA.length = vs.arena.length ∧ scrA.length = vs.scratch_buf.length ∧
            cref.toNat ≤ h.arena_len.toNat ∧
            (cref.toNat + 3 ≤ h.arena_len.toNat →
              cref.toNat ∈ arenaClauseRefs arA h.arena_len.toNat) ∧
            CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena arA ∧
            CollectFit h nclA totA fullA ∧ CollectMem h hp vs R agA niA arA scrA mA)
        (μ := fun (_, _, fullA, cref, ()) _ =>
          (if fullA then 0 else 1) + (h.arena_len.toNat - cref.toNat))
        (fun _ _ => by
          sym =>
            fsteps_nogrp; ftactic =>
            have h0_mem : 0 + 3 ≤ h.arena_len.toNat →
                0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat := fun h3 => by
              unfold arenaClauseRefs
              cases hal : h.arena_len.toNat with
              | zero => wnf_omega
              | succ f =>
                unfold arenaScanRefs
                rw [← hal]
                simp only [h3, ↓reduceIte, List.mem_cons, true_or]
            exact ⟨h.arena_garbage, h.num_irred, vs.arena, scrE, rfl, hscrE, Nat.zero_le _,
              h0_mem, collectArenaPres_refl, hokE, hmE⟩)
        (fun _ ⟨nclA, totA, fullA, cref, ⟨⟩⟩ mA
            ⟨agA, niA, arA, scrA, harA, hscrA, hcr_le, hcr_ref_imp, hpresA, hokA, hmA⟩ ihA => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨agA, niA, arA, scrA, harA, hscrA, hpresA, hmA⟩
            · ftactic =>
                have hfullA_f : fullA = false := by assumption
                obtain ⟨hnclA, htotA, hfitA⟩ := hokA hfullA_f
                have hc0 : (cref + 3#64).toNat ≤ h.arena_len.toNat := by assumption
                have hc_le : cref.toNat + 3 ≤ h.arena_len.toNat := by
                  rwa [BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by wnf_omega)] at hc0
                have hcr_ref : cref.toNat ∈ arenaClauseRefs arA h.arena_len.toNat :=
                  hcr_ref_imp hc_le
                have hcr2_lt : cref.toNat + 2 < arA.length := by wnf_omega
                refine wp_join_group
                      (fun (ncl1, tot1, full1, ()) m1 =>
                        ∃ ag1 ni1 ar1 scr1, ar1.length = vs.arena.length ∧
                          scr1.length = vs.scratch_buf.length ∧
                          CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar1 ∧
                          CollectFit h ncl1 tot1 full1 ∧ CollectMem h hp vs R ag1 ni1 ar1 scr1 m1)
                      (fun _ ⟨ncl1, tot1, full1, ⟨⟩⟩ m1
                          ⟨ag1, ni1, ar1, scr1, har1, hscr1, hpres1, hok1, hm1⟩ => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            let h1 := (h.set_arena_garbage ag1).set_num_irred ni1
                            have h1_len : h1.arena_len = h.arena_len := by cases h; rfl
                            have h1_cap : h1.arena_cap = h.arena_cap := by cases h; rfl
                            have harok : ArenaOk h1 ar1 :=
                              ⟨h1_len ▸ h1_cap ▸ hal_le, h1_cap ▸ har1.trans har_len,
                                by rw [h1_cap]; wnf_omega⟩
                            have hm1' : (Eq (h1.At hp) ⋆ array (t := i32) h1.arena ar1 ⋆
                                (array (t := i8) h.values vs.values ⋆
                                  array (t := i32) h.watch_vec vs.watch_vec ⋆
                                  array (t := i32) h.watch_stk vs.watch_stk ⋆
                                  array (t := i32) h.scratch_buf scr1 ⋆ R)) m1 := by
                              rw [(hptr_eq ag1 ni1).2.2.2.1]
                              exact by framecalc using hm1
                            have hpresA1 : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat
                                vs.arena ar1 := collectArenaPres_trans hpresA hpres1
                            have hcr_ref1 : cref.toNat ∈ arenaClauseRefs ar1 h.arena_len.toNat := by
                              rw [hpres1.refs_eq]; exact hcr_ref
                            refine LeanQbe.T.wp_call_of_spec _ _ ?_
                            refine hArenaNext (hp, cref.setWidth 32, ()) m1 _ X
                              ⟨h1, ar1, _, harok, hm1', ?_⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine ⟨ag1, ni1, ar1, scr1, har1, hscr1, hpresA1, ?_⟩
                                  exact by framecalc using hm1'
                              · ftactic =>
                                  let nc := BitVec.ofNat 32
                                    (arenaNextOff ar1 h1.arena_len.toNat (cref.setWidth 32).toNat)
                                  have hnc_le : nc.toNat ≤ h.arena_len.toNat := by
                                    dsimp only [nc]
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                                    · rw [h1_len]; exact collect_arenaNextOff_le _ _ _
                                    · rw [h1_len]
                                      exact Nat.lt_of_le_of_lt
                                        (collect_arenaNextOff_le _ _ _) (by wnf_omega)
                                  have hnc_gt : cref.toNat < nc.toNat := by
                                    have hc_n : ¬ arenaNextOff ar1 h1.arena_len.toNat
                                        (cref.toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 ≤
                                        cref.toNat := by assumption
                                    have hcr_32 : cref.toNat % 2 ^ 32 = cref.toNat :=
                                      Nat.mod_eq_of_lt (by wnf_omega)
                                    rw [h1_len, hcr_32, Nat.mod_eq_of_lt (by
                                        have := collect_arenaNextOff_le ar1 h.arena_len.toNat
                                          cref.toNat
                                        wnf_omega),
                                      Nat.mod_eq_of_lt (by
                                        have := collect_arenaNextOff_le ar1 h.arena_len.toNat
                                          cref.toNat
                                        wnf_omega)] at hc_n
                                    dsimp only [nc]
                                    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hcr_32, h1_len,
                                      Nat.mod_eq_of_lt (by
                                        have := collect_arenaNextOff_le ar1 h.arena_len.toNat
                                          cref.toNat
                                        wnf_omega)]
                                    wnf_omega
                                  have hnc64_le : (nc.setWidth 64).toNat ≤ h.arena_len.toNat := by
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by wnf_omega)]
                                    exact hnc_le
                                  have hlt_meas :
                                      (if full1 = true then 0 else 1) +
                                        (h.arena_len.toNat - (nc.setWidth 64).toNat) <
                                      (if fullA = true then 0 else 1) +
                                        (h.arena_len.toNat - cref.toNat) := by
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by wnf_omega),
                                      hfullA_f]
                                    cases full1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                                      wnf_omega
                                  exact hlt_meas
                              · ftactic =>
                                  let nc := BitVec.ofNat 32
                                    (arenaNextOff ar1 h1.arena_len.toNat (cref.setWidth 32).toNat)
                                  have hcr_32 : cref.toNat % 2 ^ 32 = cref.toNat :=
                                    Nat.mod_eq_of_lt (by wnf_omega)
                                  have hnc_val : nc.toNat =
                                      arenaNextOff ar1 h.arena_len.toNat cref.toNat := by
                                    dsimp only [nc]
                                    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hcr_32, h1_len,
                                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                                        (collect_arenaNextOff_le _ _ _) (by wnf_omega))]
                                  have hnc_le : nc.toNat ≤ h.arena_len.toNat := by
                                    rw [hnc_val]; exact collect_arenaNextOff_le _ _ _
                                  have hnc64_le : (nc.setWidth 64).toNat ≤ h.arena_len.toNat := by
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by wnf_omega)]
                                    exact hnc_le
                                  have hnc_ref : (nc.setWidth 64).toNat + 3 ≤ h.arena_len.toNat →
                                      (nc.setWidth 64).toNat ∈
                                        arenaClauseRefs ar1 h.arena_len.toNat := fun h3 => by
                                    have heq : (nc.setWidth 64).toNat =
                                        arenaNextOff ar1 h.arena_len.toNat cref.toNat := by
                                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by wnf_omega),
                                        hnc_val]
                                    rw [heq] at h3 ⊢
                                    exact arenaScanRefs_next_uncond (by wnf_omega) hcr_ref1 h3
                                  refine ⟨ag1, ni1, ar1, scr1, har1, hscr1, hnc64_le, hnc_ref,
                                    hpresA1, hok1, ?_⟩
                                  exact by framecalc using hm1')
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              let csz := arA[cref.toNat + 2]'hcr2_lt
                              have hcsz_ge3 : 3 ≤ csz.toNat := by assumption
                              have hcsz_le : csz.toNat ≤ h.arena_len.toNat := by
                                have hc1 : csz.toNat % 2 ^ 64 ≤ h.arena_len.toNat := by assumption
                                have := csz.isLt
                                rwa [Nat.mod_eq_of_lt (by wnf_omega)] at hc1
                              have hc_e : (cref.toNat + 3 + csz.toNat) % 2 ^ 64 ≤
                                  h.arena_len.toNat := by assumption
                              have hcsz_eq_a : csz = arA[cref.toNat + 2]?.getD 0#32 :=
                                list_getElem_eq_getD arA hcr2_lt rfl 0#32
                              refine wp_join_group
                                (fun (p_r : Tup Val [.bool, i64, i32]) mJ =>
                                  let (rsat, un_cnt, _jo, ()) := p_r
                                  ∃ agJ niJ arJ, arJ.length = vs.arena.length ∧
                                    CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA arJ ∧
                                    (rsat = false → un_cnt.toNat ≤ h.arena_len.toNat) ∧
                                    CollectMem h hp vs R agJ niJ arJ scrA mJ)
                                (fun _ (p_r : Tup Val [.bool, i64, i32]) mJ h_r => by
                                  rcases p_r with ⟨rsat, un_cnt, _jo, ⟨⟩⟩
                                  obtain ⟨agJ, niJ, arJ, harJ, hpresJ, hun_bd, hmJ⟩ := h_r
                                  rw [Blocks.get_here]
                                  refine wp_join_group
                                    (fun (ncl2, tot2, full2, ()) m2 =>
                                      ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                        CollectFit h ncl2 tot2 full2 ∧
                                        CollectMem h hp vs R agJ niJ arJ scr2 m2)
                                    (fun _ ⟨ncl2, tot2, full2, ⟨⟩⟩ m2 ⟨scr2, hscr2, hok2, hm2⟩ => by
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact ⟨agJ, niJ, arJ, scr2, harJ, hscr2, hpresJ,
                                            hok2, hm2⟩)
                                    (fun _ _ => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact ⟨scrA, hscrA, hokA, hmJ⟩
                                        · ftactic =>
                                            refine wp_join_group
                                              (fun (ncl2, tot2, full2, ()) m2 =>
                                                ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                                  CollectFit h ncl2 tot2 full2 ∧
                                                  CollectMem h hp vs R agJ niJ arJ scr2 m2)
                                              (fun _ ⟨ncl2, tot2, full2, ⟨⟩⟩ m2
                                                  ⟨scr2, hscr2, hok2, hm2⟩ => by
                                                rw [Blocks.get_here]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => exact ⟨scr2, hscr2, hok2, hm2⟩)
                                              (fun _ _ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact ⟨scrA, hscrA,
                                                        fun hf => absurd hf (by decide), hmJ⟩
                                                  · ftactic =>
                                                      exact ⟨scrA, hscrA,
                                                        fun hf => absurd hf (by decide), hmJ⟩
                                                  · ftactic =>
                                                      exact ⟨scrA, hscrA,
                                                        fun hf => absurd hf (by decide), hmJ⟩
                                                  · ftactic =>
                                                      rename_i pk1 hpk1 hpk1l _m1 _hm1 m_st pk2 hpk2
                                                        hpk2l hm2
                                                      have h_un_sc : un_cnt.toNat ≤
                                                          h.scratch_cap.toNat := by
                                                        have hc0 : ¬ h.scratch_cap.toNat <
                                                            un_cnt.toNat := by assumption
                                                        wnf_omega
                                                      have hc1 : ¬ h.scratch_cap.toNat <
                                                          (nclA.toNat + 1) % 2 ^ 64 := by
                                                        rw [Nat.mod_eq_of_lt (by wnf_omega)]
                                                        wnf_omega
                                                      have hc2 : ¬ h.scratch_cap.toNat <
                                                          (totA.toNat + un_cnt.toNat) % 2 ^ 64 := by
                                                        assumption
                                                      have hc3 : ¬ h.scratch_cap.toNat <
                                                          (2200 + 5 * ((nclA.toNat + 1) % 2 ^ 64) +
                                                            totA.toNat + un_cnt.toNat) %
                                                            2 ^ 64 := by
                                                        assumption
                                                      have hbd := collect_arena_bounds hsc hnclA
                                                        htotA h_un_sc hc1 hc2 hc3
                                                      refine ⟨pk2, by wnf_omega, ?_,
                                                        by framecalc using hm2⟩
                                                      intro _
                                                      change (nclA + 1#64).toNat ≤ _ ∧
                                                        (totA + un_cnt).toNat ≤ _ ∧
                                                        2200 + 5 * (nclA + 1#64).toNat +
                                                          (totA + un_cnt).toNat ≤ _
                                                      have hna' : (nclA + 1#64).toNat =
                                                          nclA.toNat + 1 := by
                                                        rw [BitVec.toNat_add,
                                                          show (1#64 : BitVec 64).toNat = 1
                                                            from rfl,
                                                          Nat.mod_eq_of_lt (by wnf_omega)]
                                                      have hta' : (totA + un_cnt).toNat =
                                                          totA.toNat + un_cnt.toNat := by
                                                        rw [BitVec.toNat_add,
                                                          Nat.mod_eq_of_lt (by wnf_omega)]
                                                      rw [hna', hta']
                                                      exact ⟨hbd.1, hbd.2.1, hbd.2.2.2⟩)
                                        · ftactic => exact ⟨scrA, hscrA, hokA, hmJ⟩))
                                (fun Js_r hJs_r => by
                                  have hi1 : cref.toNat < arA.length := by wnf_omega
                                  have heq2 := list_getElem_eq_getD arA hcr2_lt rfl 0#32
                                  exact collect_arena_j_call_wp hi1 hcr2_lt rfl rfl
                                    hvals_len harA har_len hal_le hcv_le h2v
                                    (by rw [heq2, ← hcsz_eq_a]; exact hc_e) hcr_le
                                    (by rw [heq2, ← hcsz_eq_a]; exact hcsz_ge3)
                                    hcr_ref (by wnf_omega) hmA Js_r hJs_r)
                          · ftactic =>
                              exact ⟨agA, niA, arA, scrA, harA, hscrA, collectArenaPres_refl,
                                hokA, hmA⟩
                          · ftactic =>
                              exact ⟨agA, niA, arA, scrA, harA, hscrA, collectArenaPres_refl,
                                hokA, hmA⟩
                          · ftactic =>
                              exact ⟨agA, niA, arA, scrA, harA, hscrA, collectArenaPres_refl,
                                hokA, hmA⟩
                          · ftactic =>
                              exact ⟨agA, niA, arA, scrA, harA, hscrA, collectArenaPres_refl,
                                hokA, hmA⟩)
            · ftactic => exact ⟨agA, niA, arA, scrA, harA, hscrA, hpresA, hmA⟩))

/-- Inner watch-list `k < we` loop body of Loop 1 for `kissat_walk_collect_clauses`. -/
public noncomputable abbrev collectWatchKExpr
    (ncl0 tot0 : Val i64) (full0 : Val .bool)
    (offv we scap two_v vals_p wstk_p scr_p lit0 : Val i64)
    (Js_exit : Cont [i64, i64, .bool]) : Expr Val Cont [i64] :=
  collectWatchKSub scap two_v vals_p wstk_p scr_p ncl0 tot0 full0 lit0 offv (Js_exit, ()) we

private def ColWkRest (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (((h.set_arena_garbage h.arena_garbage).set_num_irred h.num_irred).At hp) ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.arena vs.arena ⋆ R

/-- Soundness of inner watch-list `k < we` loop for `kissat_walk_collect_clauses`. -/
public theorem collect_watch_k_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp lit0 offv we ncl0 tot0 : BitVec 64} {full0 : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {scrL : List (BitVec 32)} {mL : Mem 64}
    {Js_exit : Cont [i64, i64, Ty.bool]}
    (hwe_le : we.toNat ≤ h.wlen.toNat)
    (hoff_le : offv.toNat ≤ we.toNat)
    (hlit_lt : lit0.toNat < 2 * h.cur_vars.toNat)
    (hwc : h.wcap.toNat < 2 ^ 64)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hscrL : scrL.length = vs.scratch_buf.length)
    (hokL : CollectFit h ncl0 tot0 full0)
    (hmL : CollectMem h hp vs R h.arena_garbage h.num_irred vs.arena scrL mL)
    (hJs_exit : ∀ ncl' tot' full' m',
      (∃ scr', scr'.length = vs.scratch_buf.length ∧
        CollectFit h ncl' tot' full' ∧
        CollectMem h hp vs R h.arena_garbage h.num_irred vs.arena scr' m') →
      Js_exit (ncl', tot', full', ()) m') :
    wp Γ Q X (collectWatchKExpr ncl0 tot0 full0 offv we h.scratch_cap (h.cur_vars <<< 1)
      h.values h.watch_stk h.scratch_buf lit0 Js_exit) mL := by
  have h2_lit0 : lit0.toNat < vs.values.length := by wnf_omega
  have hmL_wk : (array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.scratch_buf scrL ⋆ ColWkRest h hp vs R) mL := by
    unfold CollectMem at hmL; unfold ColWkRest; exact by framecalc using hmL
  clear hmL
  refine wp_loop_inv
      (Inv := fun (nclK, totK, fullK, k, ()) mK =>
        ∃ scrK, scrK.length = vs.scratch_buf.length ∧
          k.toNat ≤ h.wcap.toNat ∧
          CollectFit h nclK totK fullK ∧
          (array (t := i8) h.values vs.values ⋆
            array (t := i32) h.watch_stk vs.watch_stk ⋆
            array (t := i32) h.scratch_buf scrK ⋆ ColWkRest h hp vs R) mK)
      (μ := fun (_, _, fullK, k, ()) _ =>
        (if fullK then 0 else 1) + (h.wcap.toNat - k.toNat))
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨scrL, hscrL, by wnf_omega, hokL, hmL_wk⟩)
      (fun _ ⟨nclK, totK, fullK, k, ⟨⟩⟩ mK ⟨scrK, hscrK, hk_le, hokK, hmK⟩ _ihK => by
        clear hmL_wk
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact ⟨scrK, hscrK, hokK,
                by
                  dsimp only [ColWkRest, CollectMem, FullHdr.At] at hmK ⊢
                  exact by framecalc using hmK⟩
          · ftactic =>
              have hk_lt : k.toNat < h.wcap.toNat := by
                have hc_k : k.toNat < we.toNat := by assumption
                wnf_omega
              have hfullK_f : fullK = false := by
                cases fullK
                · rfl
                · exact absurd (by assumption : (true : Bool) = false) (by decide)
              obtain ⟨hnclK, htotK, hfitK⟩ := hokK hfullK_f
              have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 := by wnf_omega
              refine wp_join_group
                (fun (ncl1, tot1, full1, k1, ()) m1 =>
                  ∃ scr1, scr1.length = vs.scratch_buf.length ∧
                    k.toNat < k1.toNat ∧ k1.toNat ≤ h.wcap.toNat ∧
                    CollectFit h ncl1 tot1 full1 ∧
                    (array (t := i8) h.values vs.values ⋆
                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                      array (t := i32) h.scratch_buf scr1 ⋆ ColWkRest h hp vs R) m1)
                (fun _ ⟨ncl1, tot1, full1, k1, ⟨⟩⟩ m1 ⟨scr1, hscr1, hk1_gt, hk1_le, hok1, hm1⟩ => by
                  clear hmK
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        cases full1 <;> rw [hfullK_f] <;>
                          simp only [↓reduceIte, Bool.false_eq_true] <;> wnf_omega
                    · ftactic => exact ⟨scr1, hscr1, hk1_le, hok1, hm1⟩)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group
                          (fun (nclB, totB, fullB, ()) mB =>
                            ∃ scrB, scrB.length = vs.scratch_buf.length ∧
                              CollectFit h nclB totB fullB ∧
                              (array (t := i8) h.values vs.values ⋆
                                array (t := i32) h.watch_stk vs.watch_stk ⋆
                                array (t := i32) h.scratch_buf scrB ⋆ ColWkRest h hp vs R) mB)
                          (fun _ ⟨nclB, totB, fullB, ⟨⟩⟩ mB ⟨scrB, hscrB, hokB, hmB⟩ => by
                            clear hmK
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨scrB, hscrB, by wnf_omega, by wnf_omega, hokB, hmB⟩)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join0 (fun mJ => mJ = mK)
                                    (fun _ mJ hmJ => by
                                      rw [hmJ]
                                      refine wp_join_group
                                        (fun (nclB, totB, fullB, ()) mB =>
                                          ∃ scrB, scrB.length = vs.scratch_buf.length ∧
                                            CollectFit h nclB totB fullB ∧
                                            (array (t := i8) h.values vs.values ⋆
                                              array (t := i32) h.watch_stk vs.watch_stk ⋆
                                              array (t := i32) h.scratch_buf scrB ⋆
                                                ColWkRest h hp vs R) mB)
                                        (fun _ ⟨nclB, totB, fullB, ⟨⟩⟩ mB
                                            ⟨scrB, hscrB, hokB, hmB⟩ => by
                                          clear hmK
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact ⟨scrB, hscrB, hokB, hmB⟩)
                                        (fun _ _ => by
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨scrK, hscrK,
                                                  fun hf => absurd hf (by decide), hmK⟩
                                            · ftactic =>
                                                rename_i m_st pk2 hpk2 hpk2l hm2
                                                have hc1 : ¬ h.scratch_cap.toNat <
                                                    (nclK.toNat + 1) % 2 ^ 64 := by
                                                  rw [Nat.mod_eq_of_lt (by wnf_omega)]; wnf_omega
                                                have hc2 : ¬ h.scratch_cap.toNat <
                                                    (totK.toNat + 2) % 2 ^ 64 := by assumption
                                                have hc3 : ¬ h.scratch_cap.toNat <
                                                    (2200 + 5 * ((nclK.toNat + 1) % 2 ^ 64) +
                                                      totK.toNat + 2) % 2 ^ 64 := by
                                                  assumption
                                                have hbd := collect_bin_bounds hsc hnclK htotK
                                                  hc1 hc2 hc3
                                                refine ⟨pk2, by wnf_omega, fun _ => ?_,
                                                  by framecalc using hm2⟩
                                                have hna : (nclK + 1).toNat = nclK.toNat + 1 := by
                                                  wnf_omega
                                                have hta : (totK + 2).toNat = totK.toNat + 2 := by
                                                  wnf_omega
                                                rw [hna, hta]
                                                exact ⟨hbd.1, hbd.2.1, hbd.2.2.2⟩))
                                    (fun _ _ => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                                        · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩)
                              · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩
                              · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩
                              · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩)
                    · ftactic =>
                        refine wp_join_group
                          (fun (k2, ()) m2 =>
                            m2 = mK ∧ k.toNat < k2.toNat ∧ k2.toNat ≤ h.wcap.toNat)
                          (fun _ ⟨k2, ⟨⟩⟩ m2 ⟨hm2, hk2_gt, hk2_le⟩ => by
                            rw [hm2]
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨scrK, hscrK, hk2_gt, hk2_le, hokK, hmK⟩)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hc_lt : (k + 1#64).toNat < we.toNat := by assumption
                                  exact ⟨rfl, by wnf_omega, by wnf_omega⟩
                              · ftactic => exact ⟨rfl, by wnf_omega, by wnf_omega⟩))
          · ftactic =>
              exact ⟨scrK, hscrK, hokK,
                by
                  dsimp only [ColWkRest, CollectMem, FullHdr.At] at hmK ⊢
                  exact by framecalc using hmK⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
