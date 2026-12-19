/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Clause Collection Helpers (`Proofs.Walk.CollectHelpers`)

Shared memory predicates, pure `BitVec`/`Nat` arithmetic lemmas, and `FC.Head` + `ControlComb`
loop proofs for `kissat_walk_collect_clauses`. (`0` `public section`, `0` `Proof.*` imports.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Walk LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Common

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

/-- Capacity invariant maintained across `kissat_walk_collect_clauses` loops. -/
public abbrev CollectFit (h : FullHdr) (ncl tot : BitVec 64) (full : Bool) : Prop :=
  full = false →
    ncl.toNat ≤ h.scratch_cap.toNat ∧
    tot.toNat ≤ h.scratch_cap.toNat ∧
    2200 + 5 * ncl.toNat + tot.toNat ≤ h.scratch_cap.toNat

/-! ## 1. Opaque Private Invariants, Pure `Nat`/`BitVec` & Arena Preservation Helpers -/

private def ClMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (ag ni : BitVec 64) (ar scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  CollectMem h hp vs R ag ni ar scr m
private def ClFit (h : FullHdr) (ncl tot : BitVec 64) (full : Bool) : Prop :=
  CollectFit h ncl tot full
private def ClRetInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ ag ni ar scr, ar.length = vs.arena.length ∧ scr.length = vs.scratch_buf.length ∧
    CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar ∧ ClMem h hp vs R ag ni ar scr m
private def ClLp2Inv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (ncl tot : BitVec 64) (full : Bool) (cref : BitVec 64) (m : Mem 64) : Prop :=
  ∃ ag ni ar scr, ar.length = vs.arena.length ∧ scr.length = vs.scratch_buf.length ∧
    cref.toNat ≤ h.arena_len.toNat ∧
    (cref.toNat + 3 ≤ h.arena_len.toNat → cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) ∧
    CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar ∧
    ClFit h ncl tot full ∧ ClMem h hp vs R ag ni ar scr m
private def ClJ1Inv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (arA : List (BitVec 32)) (ncl tot : BitVec 64) (full : Bool) (m : Mem 64) : Prop :=
  ∃ ag ni ar scr, ar.length = vs.arena.length ∧ scr.length = vs.scratch_buf.length ∧
    CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar ∧
    ClFit h ncl tot full ∧ ClMem h hp vs R ag ni ar scr m
private def ClJoutInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (arA scrA : List (BitVec 32)) (m : Mem 64) : Prop :=
  ∃ ag ni ar, ar.length = vs.arena.length ∧
    CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar ∧ ClMem h hp vs R ag ni ar scrA m
private def ClWkBInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (ncl tot : BitVec 64) (full : Bool) (m : Mem 64) : Prop :=
  ∃ scr, scr.length = vs.scratch_buf.length ∧ ClFit h ncl tot full ∧
    ClMem h hp vs R h.arena_garbage h.num_irred vs.arena scr m

private theorem cl_mk_ret {h hp vs R ag ni ar scr m} (h1 : ar.length = vs.arena.length)
    (h2 : scr.length = vs.scratch_buf.length)
    (h3 : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar)
    (h4 : ClMem h hp vs R ag ni ar scr m) : ClRetInv h hp vs R m :=
  ⟨ag, ni, ar, scr, h1, h2, h3, h4⟩
private theorem cl_mk_lp2 {h hp vs R ag ni ar scr ncl tot full cref m}
    (h1 : ar.length = vs.arena.length) (h2 : scr.length = vs.scratch_buf.length)
    (h3 : cref.toNat ≤ h.arena_len.toNat)
    (h4 : cref.toNat + 3 ≤ h.arena_len.toNat → cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (h5 : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar)
    (h6 : ClFit h ncl tot full) (h7 : ClMem h hp vs R ag ni ar scr m) :
    ClLp2Inv h hp vs R ncl tot full cref m := ⟨ag, ni, ar, scr, h1, h2, h3, h4, h5, h6, h7⟩
private theorem cl_mk_j1 {h hp vs R arA ag ni ar scr ncl tot full m}
    (h1 : ar.length = vs.arena.length) (h2 : scr.length = vs.scratch_buf.length)
    (h3 : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar)
    (h4 : ClFit h ncl tot full) (h5 : ClMem h hp vs R ag ni ar scr m) :
    ClJ1Inv h hp vs R arA ncl tot full m := ⟨ag, ni, ar, scr, h1, h2, h3, h4, h5⟩
private theorem cl_mk_jout {h hp vs R arA scrA ag ni ar m} (h1 : ar.length = vs.arena.length)
    (h2 : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar)
    (h3 : ClMem h hp vs R ag ni ar scrA m) : ClJoutInv h hp vs R arA scrA m :=
  ⟨ag, ni, ar, h1, h2, h3⟩
private theorem cl_mk_wkb {h hp vs R scr ncl tot full m} (h1 : scr.length = vs.scratch_buf.length)
    (h2 : ClFit h ncl tot full) (h3 : ClMem h hp vs R h.arena_garbage h.num_irred vs.arena scr m) :
    ClWkBInv h hp vs R ncl tot full m := ⟨scr, h1, h2, h3⟩
private theorem cl_elim_ret {h hp vs R m} {G : Prop} (hI : ClRetInv h hp vs R m)
    (k : ∀ ag ni ar scr, ar.length = vs.arena.length → scr.length = vs.scratch_buf.length →
      CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar →
      ClMem h hp vs R ag ni ar scr m → G) : G := by
  rcases hI with ⟨ag, ni, ar, scr, h1, h2, h3, h4⟩; exact k ag ni ar scr h1 h2 h3 h4
private theorem cl_elim_lp2 {h hp vs R ncl tot full cref m} {G : Prop}
    (hI : ClLp2Inv h hp vs R ncl tot full cref m)
    (k : ∀ ag ni ar scr, ar.length = vs.arena.length → scr.length = vs.scratch_buf.length →
      cref.toNat ≤ h.arena_len.toNat →
      (cref.toNat + 3 ≤ h.arena_len.toNat → cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) →
      CollectArenaPres h.cur_vars.toNat h.arena_len.toNat vs.arena ar →
      ClFit h ncl tot full → ClMem h hp vs R ag ni ar scr m → G) : G := by
  rcases hI with ⟨ag, ni, ar, scr, h1, h2, h3, h4, h5, h6, h7⟩
  exact k ag ni ar scr h1 h2 h3 h4 h5 h6 h7
private theorem cl_elim_j1 {h hp vs R arA ncl tot full m} {G : Prop}
    (hI : ClJ1Inv h hp vs R arA ncl tot full m)
    (k : ∀ ag ni ar scr, ar.length = vs.arena.length → scr.length = vs.scratch_buf.length →
      CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar →
      ClFit h ncl tot full → ClMem h hp vs R ag ni ar scr m → G) : G := by
  rcases hI with ⟨ag, ni, ar, scr, h1, h2, h3, h4, h5⟩; exact k ag ni ar scr h1 h2 h3 h4 h5
private theorem cl_elim_jout {h hp vs R arA scrA m} {G : Prop}
    (hI : ClJoutInv h hp vs R arA scrA m)
    (k : ∀ ag ni ar, ar.length = vs.arena.length →
      CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA ar →
      ClMem h hp vs R ag ni ar scrA m → G) : G := by
  rcases hI with ⟨ag, ni, ar, h1, h2, h3⟩; exact k ag ni ar h1 h2 h3
private theorem cl_elim_wkb {h hp vs R ncl tot full m} {G : Prop}
    (hI : ClWkBInv h hp vs R ncl tot full m)
    (f : ∀ scr, scr.length = vs.scratch_buf.length → ClFit h ncl tot full →
      ClMem h hp vs R h.arena_garbage h.num_irred vs.arena scr m → G) : G := by
  rcases hI with ⟨scr, h1, h2, h3⟩; exact f scr h1 h2 h3

private theorem cl_sub_lt {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab
private theorem cl_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem cl_meas_step {f1 : Bool} {n a b : Nat} (hab : a < b) (hbn : b ≤ n) :
    (if f1 then 0 else 1) + (n - b) < (if false then 0 else 1) + (n - a) := by
  cases f1
  · exact Nat.add_lt_add_left (cl_sub_lt hab hbn) 1
  · exact Nat.lt_of_lt_of_le (Nat.zero_add _ ▸ cl_sub_lt hab hbn) (Nat.le_add_left _ 1)
private theorem cl_bv_add {a b : BitVec 64} {na nb : Nat} (ha : a.toNat = na) (hb : b.toNat = nb)
    (h : na + nb < 2 ^ 64) : (a + b).toNat = na + nb := by
  rw [bv64_add_toNat (ha.symm ▸ hb.symm ▸ h), ha, hb]
private theorem cl_addr4 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl
private theorem cl_addr1 (base idx : BitVec 64) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change idx.toNat = (1 * idx.toNat) % 2 ^ 64; rw [Nat.one_mul, Nat.mod_eq_of_lt idx.isLt]
private theorem cl_getD_eq {α : Type _} (d : α) {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem cl_get_congr {α : Type _} {xs : List α} {i j : Nat} (hij : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by subst hij; rfl

private theorem cl_fit_step {ncl tot du scap : BitVec 64}
    (hsc : scap.toNat < 2 ^ 28) (hn : ncl.toNat ≤ scap.toNat) (ht : tot.toNat ≤ scap.toNat)
    (hdu : du.toNat ≤ scap.toNat)
    (hc1 : (ncl + 1#64).toNat ≤ scap.toNat) (hc2 : (tot + du).toNat ≤ scap.toNat)
    (hc3 : (2200#64 + 5#64 * (ncl + 1#64) + tot + du).toNat ≤ scap.toNat) :
    (2200#64 + (ncl <<< (1 : Nat))).toNat < scap.toNat ∧
    (2200#64 + (ncl <<< (1 : Nat)) + 1#64).toNat < scap.toNat ∧
    ((ncl + 1#64).toNat ≤ scap.toNat ∧ (tot + du).toNat ≤ scap.toNat ∧
      2200 + 5 * (ncl + 1#64).toNat + (tot + du).toNat ≤ scap.toNat) := by
  have hnl := Nat.lt_of_le_of_lt hn hsc; have htl := Nat.lt_of_le_of_lt ht hsc
  have hdl := Nat.lt_of_le_of_lt hdu hsc; have hn1l := Nat.add_lt_add_right hnl 1
  have hn1 : (ncl + 1#64).toNat = ncl.toNat + 1 := bv64_add1_toNat (Nat.lt_trans hn1l (by decide))
  have htd := cl_bv_add (a := tot) (b := du) rfl rfl
    (Nat.lt_trans (Nat.add_lt_add htl hdl) (by decide))
  have h5l : 5 * (ncl.toNat + 1) < 5 * (2 ^ 28 + 1) := Nat.mul_lt_mul_of_pos_left hn1l (by decide)
  have h5 : (5#64 * (ncl + 1#64)).toNat = 5 * (ncl.toNat + 1) := by
    rw [BitVec.toNat_mul, show (5#64 : BitVec 64).toNat = 5 from rfl, hn1,
      Nat.mod_eq_of_lt (Nat.lt_trans h5l (by decide))]
  have ha1l := Nat.add_lt_add_left h5l 2200; have ha2l := Nat.add_lt_add ha1l htl
  have ha1 := cl_bv_add (show (2200#64 : BitVec 64).toNat = 2200 from rfl) h5
    (Nat.lt_trans ha1l (by decide))
  have ha2 := cl_bv_add ha1 rfl (Nat.lt_trans ha2l (by decide))
  have ha3 := cl_bv_add ha2 rfl (Nat.lt_trans (Nat.add_lt_add ha2l hdl) (by decide))
  have hfit_raw : 2200 + 5 * (ncl.toNat + 1) + tot.toNat + du.toNat ≤ scap.toNat := ha3 ▸ hc3
  have hi0l := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hnl (by decide : 0 < 2)) 2200
  have hi0 := cl_bv_add (show (2200#64 : BitVec 64).toNat = 2200 from rfl)
    (bv64_shl1_lt63_toNat (x := ncl) (Nat.lt_trans hnl (by decide))) (Nat.lt_trans hi0l (by decide))
  have hi1 := cl_bv_add hi0 (show (1#64 : BitVec 64).toNat = 1 from rfl)
    (Nat.lt_trans (Nat.add_lt_add_right hi0l 1) (by decide))
  have h25 : 2 * ncl.toNat + 1 < 5 * (ncl.toNat + 1) := Nat.mul_succ 5 ncl.toNat ▸
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) (by decide)
  have hi1_sc : 2200 + 2 * ncl.toNat + 1 < scap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_assoc 2200 (2 * ncl.toNat) 1 ▸ Nat.add_lt_add_left h25 2200)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit_raw))
  exact ⟨hi0.symm ▸ Nat.lt_of_succ_lt hi1_sc, hi1.symm ▸ hi1_sc, hc1, hc2,
    by rw [hn1, htd, ← Nat.add_assoc]; exact hfit_raw⟩
private theorem arenaScanRefs_next_uncond {ar : List (BitVec 32)} {alen : Nat}
    {fuel pos r : Nat} (hfl : alen - pos ≤ fuel)
    (hr : r ∈ arenaScanRefs ar alen pos fuel) (hmore : arenaNextOff ar alen r + 3 ≤ alen) :
    arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel := by
  induction fuel generalizing pos with
  | zero => exact False.elim (List.not_mem_nil hr)
  | succ fuel ih =>
    dsimp only [arenaScanRefs] at hr ⊢
    by_cases hle : pos + 3 ≤ alen
    · rw [ite_eq_left hle] at hr ⊢
      have hb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases List.mem_cons.mp hr with rfl | hrest
      · apply List.mem_cons_of_mem
        cases fuel with
        | zero =>
          have h6 := Nat.le_trans (Nat.add_assoc r 3 3 ▸ Nat.add_le_add_right hb.1 3) hmore
          exact absurd (Nat.le_sub_of_add_le' h6)
            (Nat.not_le.mpr (Nat.lt_of_le_of_lt hfl (by decide : 1 < 6)))
        | succ _ => dsimp only [arenaScanRefs]; rw [ite_eq_left hmore]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (Nat.le_trans (Nat.sub_le_sub_left
          (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) pos) hb.1) alen)
          ((Nat.sub_add_eq alen pos 1).symm ▸ Nat.sub_le_of_le_add hfl)) hrest)
    · rw [ite_eq_right hle] at hr; exact False.elim (List.not_mem_nil hr)
private theorem arenaNextOff_lt_size_le {ar : List (BitVec 32)} {alen r : Nat}
    (h3 : r + 3 ≤ alen) (hlt : arenaNextOff ar alen r < alen) :
    r + 3 + arenaClauseSize ar r ≤ arenaNextOff ar alen r := by
  unfold arenaNextOff at hlt ⊢; rw [ite_eq_right (Nat.not_lt.mpr h3)] at hlt ⊢
  by_cases h2 : r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen
  · rw [ite_eq_left h2] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · rw [ite_eq_right h2]
    by_cases hsh : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh]
      exact (arenaSkipShrk_bounds (ar := ar) (alen := alen)
        (p := r + 3 + (ar[r + 2]?.getD 0#32).toNat)
        (fuel := alen - (r + 3 + (ar[r + 2]?.getD 0#32).toNat)) (Nat.le_of_not_lt h2)).1
    · rw [ite_eq_right hsh]; exact Nat.le_refl _
private theorem collect_arenaSkipShrk_le (ar : List (BitVec 32)) (alen p k : Nat)
    (hp : p ≤ alen) : Spec.Arena.arenaSkipShrk ar alen p k ≤ alen := by
  induction k generalizing p with
  | zero => exact Nat.min_le_right p alen
  | succ k ih =>
    dsimp only [Spec.Arena.arenaSkipShrk]; by_cases hlt : p < alen
    · rw [ite_eq_left hlt]; by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne]; exact ih _ hlt
      · rw [ite_eq_right hne]; exact hlt
    · rw [ite_eq_right hlt]; exact Nat.le_refl _
private theorem collect_arenaNextOff_le (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref ≤ alen := by
  unfold Spec.Arena.arenaNextOff; dsimp only; by_cases h1 : cref + 3 > alen
  · rw [ite_eq_left h1]; exact Nat.le_refl _
  · rw [ite_eq_right h1]; by_cases h2 : cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen
    · rw [ite_eq_left h2]; exact Nat.le_refl _
    · rw [ite_eq_right h2]; by_cases h3 : (ar[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32
      · rw [ite_eq_left h3]; exact collect_arenaSkipShrk_le _ _ _ _ (Nat.le_of_not_lt h2)
      · rw [ite_eq_right h3]; exact Nat.le_of_not_lt h2
private theorem watchSliceOk_refs_mono {F : List (List Nat)} {cv al : Nat}
    {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al)
    (h : WatchSliceOk F cv al ar wstk lit p rem) : WatchSliceOk F cv al ar' wstk lit p rem := by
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
  have hcr_al : cref < alen :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hcr_bd
  have ha_c : ar'[cref]? = some (arenaHdr ar cref ||| 0x00080000#32) :=
    List.getElem?_set_self (Nat.lt_of_lt_of_le hcr_al hal_le)
  have hbits := bv32_or_garb_bits (arenaHdr ar cref)
  have hne_gt : ∀ {r d : Nat}, cref < r → cref ≠ r + d := fun h =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  have hne_lt : ∀ {r d : Nat}, d < 3 → r + 3 ≤ arenaNextOff ar alen r →
      arenaNextOff ar alen r ≤ cref → cref ≠ r + d := fun {r _} hd h1 h2 =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd r) (Nat.le_trans h1 h2))
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r)
        (arenaScanRefs_mem_bounds hr).2
      exact arenaNextOff_congr_block (List.getElem?_set_ne (Nat.ne_of_gt hlt))
        (List.getElem?_set_ne (hne_lt (by decide) hnb.1 hnr))
        (fun k _ hk => List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hnr)))
    · subst hrc
      have h2eq : ar'[r + 2]? = ar[r + 2]? :=
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
      unfold arenaNextOff
      simp only [Nat.not_lt.mpr hcr_bd, ↓reduceIte, h2eq,
        show ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) from Nat.not_lt.mpr hcr_end,
        ha_c, Option.getD_some, hbits.2.2]
      rw [show ar[r]?.getD 0#32 = arenaHdr ar r from rfl]
      by_cases hsh : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32
      · rw [ite_eq_left hsh, ite_eq_left hsh]
        exact arenaSkipShrk_congr (ar1 := ar) (ar2 := ar') fun k hk _ =>
          List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_trans (Nat.le_add_right _ _) hk)))
      · rw [ite_eq_right hsh, ite_eq_right hsh]
    · exact arenaNextOff_congr_block (List.getElem?_set_ne (Nat.ne_of_lt hgt))
        (List.getElem?_set_ne (hne_gt hgt))
        (fun k hk _ => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hgt
          (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_trans (Nat.le_add_right _ _) hk)))))
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen := arenaClauseRefs_congr hnxt
  have hsz_eq : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseSize ar' r = arenaClauseSize ar r := by
    intro r hr; unfold arenaClauseSize; dsimp only [ar']
    rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r)
        (arenaScanRefs_mem_bounds hr).2
      rw [List.getElem?_set_ne (hne_lt (by decide) hnb.1 hnr)]
    · subst hrc
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))]
    · rw [List.getElem?_set_ne (hne_gt hgt)]
  have hlits_eq : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr; rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hlt_al := Nat.lt_of_le_of_lt hnr hcr_al
      have hle := arenaNextOff_lt_size_le (arenaScanRefs_mem_bounds hr).2 hlt_al
      have hle_ar := Nat.le_trans (Nat.le_trans hle (Nat.le_of_lt hlt_al)) hal_le
      refine arenaClauseLits_eq_of_hold hle_ar (by rw [List.length_set, hsz_eq r hr]; exact hle_ar)
        (hsz_eq r hr) fun j hj => List.getElem?_set_ne (Nat.ne_of_gt
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r + 3)) (Nat.le_trans hle hnr)))
    · subst hrc; have hle_ar := Nat.le_trans hcr_end hal_le
      refine arenaClauseLits_eq_of_hold hle_ar (by rw [List.length_set, hsz_eq _ hr]; exact hle_ar)
        (hsz_eq _ hr) fun j _ => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ j)))
    · unfold arenaClauseLits; rw [hsz_eq r hr]
      apply congrArg (List.map BitVec.toNat); apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, ar', List.length_set]
      · intro j hj1 hj2; simp only [List.getElem_take, List.getElem_drop, ar']
        exact List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hgt
          (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ j)))) _
  have hperm : ArenaRefsGarbPerm alen ar ar' := by
    refine ⟨hrefs, fun r hr => ⟨hsz_eq r hr, fun hg => ?_, by rw [hlits_eq r hr]⟩⟩
    by_cases hrc : r = cref
    · subst hrc; unfold arenaClauseGarb arenaHdr
      rw [ha_c, Option.getD_some, bne_iff_ne]; exact hbits.1
    · unfold arenaClauseGarb arenaHdr at hg ⊢; dsimp only [ar']
      rwa [List.getElem?_set_ne (Ne.symm hrc)]
  have hnd : ArenaVarsNodup alen ar → ArenaVarsNodup alen ar' := fun hnd0 r hr hng => by
    rw [hrefs] at hr; have hmeta := hperm.2 r hr
    have hng0 : arenaClauseGarb ar r = false := by
      cases hg : arenaClauseGarb ar r
      · rfl
      · have h1 := hmeta.2.1 hg; rw [hng] at h1; cases h1
    rw [hlits_eq r hr]; exact hnd0 r hr hng0
  have hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar →
      arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := fun hs r hr hng => by
    rw [hrefs] at hr; rcases Nat.lt_trichotomy r cref with hlt | hrc | hgt
    · have hnr := arenaScanRefs_disjoint hr hcr_ref hlt
      have hnb := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r)
        (arenaScanRefs_mem_bounds hr).2
      rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)] at hng
      rw [List.getElem?_set_ne (hne_lt (by decide) hnb.1 hnr),
        List.getElem?_set_ne (hne_lt (by decide) hnb.1 hnr)]; exact hs r hr hng
    · subst hrc; rw [ha_c, Option.getD_some] at hng
      exact absurd (bne_iff_ne.mpr hbits.1) (by rw [hng]; decide)
    · rw [List.getElem?_set_ne (Nat.ne_of_lt hgt)] at hng
      rw [List.getElem?_set_ne (hne_gt hgt), List.getElem?_set_ne (hne_gt hgt)]; exact hs r hr hng
  exact ⟨List.length_set, hrefs, hperm,
    fun _ ha => (arenaClausesInv_markGarb hal_le ha hcr_ref).2.1, hnd, hsrch,
    fun _ _ _ _ hw => ⟨hw.layout, fun l hl =>
      watchSliceOk_refs_mono (fun r hr => hrefs ▸ hr) (hw.slices l hl)⟩⟩

/-! ## 2. Separation & Fused `O(1)` `FC.Head` Micro-Kit -/

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {h : FullHdr} {hp ag ni : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
  {ar scr : List (BitVec 32)}

private theorem cl_ld_l {P Qp : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ Qp) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 hm) fun _ hs => loadVal_frame hs.2 (hl hs.1)
private theorem cl_ld_r {P Qp : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ Qp) m) (hl : ∀ {m1}, Qp m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  cl_ld_l (sep_comm P Qp ▸ hm) hl
private theorem cl_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := cl_ld_l hm fun hm => cl_ld_l hm fun hm => cl_ld_l hm hl
private theorem cl_st_l {P P' Qp : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ Qp) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Qp) (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 hm) fun _ h1 =>
    have h2 := hs h1.1
    ⟨storeOk_frame h1.2 h2.1, sep_eq_subst h2.2 (storeMem_frame h1.2 h2.1 v)⟩
private theorem cl_st_r {P Qp Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ Qp) m) (hs : ∀ {m1}, Qp m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  have h1 := cl_st_l (sep_comm P Qp ▸ hm) hs; ⟨h1.1, sep_comm Q' P ▸ h1.2⟩
private theorem cl_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  cl_st_l hm fun hm => cl_st_l hm fun hm => cl_st_l hm hs
private theorem cl_arr_ld {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : array a xs m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi ((sep_emp (array a xs)).symm ▸ hm)
private theorem cl_arr_st {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : array a xs m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    array a (xs.set i v) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have h1 := store_array v hb hi ((sep_emp (array a xs)).symm ▸ hm)
  ⟨h1.1, sep_emp (array a (xs.set i v)) ▸ h1.2⟩
private theorem cl_sep_lcomm (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem cl_sep_arena_call (H V WV WS AR SC R : Mem 64 → Prop) :
    (H ⋆ V ⋆ WV ⋆ WS ⋆ AR ⋆ SC ⋆ R) = (H ⋆ AR ⋆ (V ⋆ WV ⋆ WS ⋆ SC ⋆ R)) := by
  simp only [sep_assoc]; rw [cl_sep_lcomm WS AR, cl_sep_lcomm WV AR, cl_sep_lcomm V AR]
private theorem cl_mem_arena_call (hm : ClMem h hp vs R ag ni ar scr m) :
    (Eq (((h.set_arena_garbage ag).set_num_irred ni).At hp) ⋆ array (t := i32) h.arena ar ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.scratch_buf scr ⋆ R)) m := cl_sep_arena_call .. ▸ hm
private theorem cl_hdr_set_ag (h : FullHdr) (ag ni ag' : BitVec 64) :
    ((h.set_arena_garbage ag).set_num_irred ni).set_arena_garbage ag' =
      (h.set_arena_garbage ag').set_num_irred ni := rfl
private theorem cl_hdr_set_ni (h : FullHdr) (ag ni ni' : BitVec 64) :
    ((h.set_arena_garbage ag).set_num_irred ni).set_num_irred ni' =
      (h.set_arena_garbage ag).set_num_irred ni' := rfl
private theorem cl_sep_arrset (H A B C D E R : Mem 64 → Prop) :
    (H ⋆ A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) = (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) ⋆ R) := by
  simp only [sep_assoc]
private theorem cl_mem_to_arrSet (hm : ClMem h hp vs R ag ni ar scr m) :
    let h' := (h.set_arena_garbage ag).set_num_irred ni
    (Eq (h'.At hp) ⋆ ArrSet h' walkCollectArrs
      ((vs.set .arena ar).set .scratch_buf scr) ⋆ R) m := by
  simp only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  exact cl_sep_arrset .. ▸ (hm : (Eq (((h.set_arena_garbage ag).set_num_irred ni).At hp) ⋆
    array (t := i8) ((h.set_arena_garbage ag).set_num_irred ni).values vs.values ⋆
    array (t := i32) ((h.set_arena_garbage ag).set_num_irred ni).watch_vec vs.watch_vec ⋆
    array (t := i32) ((h.set_arena_garbage ag).set_num_irred ni).watch_stk vs.watch_stk ⋆
    array (t := i32) ((h.set_arena_garbage ag).set_num_irred ni).arena ar ⋆
    array (t := i32) ((h.set_arena_garbage ag).set_num_irred ni).scratch_buf scr ⋆ R) m)

private theorem cl_ld_ar {idx : BitVec 64} {k : Val i32 → Expr Val Cont [i64]}
    (hi : idx.toNat < ar.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : wp Γ Q X (k (ar[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load (cl_addr4 h.arena idx)
    (cl_ld_l hm fun hm => cl_ld_l hm fun hm => cl_ld_r hm fun hm => cl_arr_ld (by decide) hi hm) hk
private theorem cl_st_ar_at {idx : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hi : idx.toNat < ar.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : ∀ m', ClMem h hp vs R ag ni (ar.set idx.toNat v.val) scr m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (h.arena + idx * 4#64)) k) m :=
  have hs := cl_st_l hm fun hm => cl_st_l hm fun hm =>
    cl_st_r hm fun hm => cl_arr_st v.val (by decide) hi hm
  ⟨cl_addr4 h.arena idx ▸ hs.1, hk _ (cl_addr4 h.arena idx ▸ hs.2)⟩
private theorem cl_ld_wstk {idx : BitVec 64} {k : Val i32 → Expr Val Cont [i64]}
    (hi : idx.toNat < vs.watch_stk.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : wp Γ Q X (k (vs.watch_stk[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load (cl_addr4 h.watch_stk idx)
    (cl_ld_l3 hm fun hm => cl_ld_r hm fun hm => cl_arr_ld (by decide) hi hm) hk
private theorem cl_ld_vals_u64 {idx : BitVec 64} {k : Val i8 → Expr Val Cont [i64]}
    (hi : idx.toNat < vs.values.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : wp Γ Q X (k (vs.values[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.values, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load (cl_addr1 h.values idx)
    (cl_ld_l3 hm fun hm => cl_ld_l hm fun hm => cl_ld_l hm fun hm =>
      cl_ld_r hm fun hm => cl_arr_ld (by decide) hi hm) hk
private theorem cl_ld_vals_u32 {idx : BitVec 32} {k : Val i8 → Expr Val Cont [i64]}
    (hi : idx.toNat < vs.values.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : wp Γ Q X (k (vs.values[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var h.values, .var z.1, ())) fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| cl_ld_vals_u64 (bv32_setWidth64_toNat idx ▸ hi) hm
    (cl_get_congr (bv32_setWidth64_toNat idx) _ hi ▸ hk)
private theorem cl_scr_addr0 {ncl : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (h.scratch_buf + (2200#64 + (ncl <<< (1 : Nat))) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var ncl, .var s.1, ())) fun sh =>
      .let_ (Op.mk (.add i64) (.imm 2200#64, .var sh.1, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (.var i0.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var o.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := ncl) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl hk
private theorem cl_st_scr_at {idx : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hi : idx.toNat < scr.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : ∀ m', ClMem h hp vs R ag ni ar (scr.set idx.toNat v.val) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (h.scratch_buf + idx * 4#64)) k) m :=
  have hs := cl_st_l hm fun hm => cl_st_r hm fun hm => cl_arr_st v.val (by decide) hi hm
  ⟨cl_addr4 h.scratch_buf idx ▸ hs.1, hk _ (cl_addr4 h.scratch_buf idx ▸ hs.2)⟩
private theorem cl_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152)
    (hslice : (((h.set_arena_garbage ag).set_num_irred ni).toBytes.drop off).take 8 =
      Int.toBytes 8 val.toInt)
    (hm : ClMem h hp vs R ag ni ar scr m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, cl_ld_l3 hm fun hm => cl_ld_l3 hm fun hh => by
    have hbl := FullHdr.toBytes_length ((h.set_arena_garbage ag).set_num_irred ni)
    have hsp := bytes_slice hp _ off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : bytes hp _ _ := hh; rw [hsp] at hm1
    exact loadVal_cell64 hm1, hk⟩
private theorem cl_st_hdr {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {ag' ni' : BitVec 64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (((h.set_arena_garbage ag).set_num_irred ni).toBytes.drop off).take 8 =
      Int.toBytes 8 v0.toInt)
    (hupd : ((h.set_arena_garbage ag).set_num_irred ni).toBytes.take off ++
      Int.toBytes 8 v.val.toInt ++
      ((h.set_arena_garbage ag).set_num_irred ni).toBytes.drop (off + 8) =
      ((h.set_arena_garbage ag').set_num_irred ni').toBytes)
    (hm : ClMem h hp vs R ag ni ar scr m)
    (hk : ∀ m', ClMem h hp vs R ag' ni' ar scr m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length ((h.set_arena_garbage ag).set_num_irred ni)
  have hlen := hbl.symm ▸ hoff; have hfit : _ ≤ 2 ^ 64 := hbl.symm ▸ (by decide : 1152 ≤ 2 ^ 64)
  have hs := cl_st_l3 hm fun hm => cl_st_l3 hm fun hh => by
    have hsp := bytes_slice hp _ off 8 hlen hfit; rw [hslice] at hsp
    have hm1 : bytes hp _ _ := hh; rw [hsp] at hm1
    have hsc := store_cell64 v.val hm1; refine ⟨hsc.1, ?_⟩
    show bytes hp ((h.set_arena_garbage ag').set_num_irred ni').toBytes _
    rw [← hupd, bytes_slice_replace hp _ (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) hfit]; exact hsc.2
  exact ⟨hs.1, hk _ hs.2⟩

private theorem cl_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem cl_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem cl_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem cl_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem cl_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun h => hT (beq_iff_eq.mp h))
    (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem cl_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun h => hT (bne_iff_ne.mp h))
    (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem cl_jnz_i8_zero {o : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun p1 =>
      .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun p2 =>
      .let_ (Op.mk (.cmp o i32 .bool rfl) (.var p1.1, .var p2.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem cl_join_fwd3 {K : Cont [i64, i64, .bool]}
    {entry : Tup Cont [[i64, i64, .bool]] → Expr Val Cont [i64]}
    (hentry : ∀ J : Cont [i64, i64, .bool],
      (∀ a b c m', K (a, b, c, ()) m' → J (a, b, c, ()) m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, .bool]])
      (fun _ => .cons (fun p => .jump K (.var p.1, .var p.2.1, .var p.2.2.1, ())) .nil)
      entry) m :=
  wp_join_group K (fun _ p _ hk => by rcases p with ⟨a, b, c, ⟨⟩⟩; exact hk)
    (fun J hJ => hentry J fun a b c m' hk => hJ (a, b, c, ()) m' hk)

private theorem cl_cap_check {ncl tot scap : BitVec 64} {du : Arg Val i64}
    {J : Cont [i64, i64, .bool]} {eOk : Expr Val Cont [i64]} (hOvf : J (ncl, tot, true, ()) m)
    (hOk : (ncl + 1#64).toNat ≤ scap.toNat → (tot + du.val).toNat ≤ scap.toNat →
      (2200#64 + 5#64 * (ncl + 1#64) + tot + du.val).toNat ≤ scap.toNat → wp Γ Q X eOk m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var ncl, .imm 1#64, ())) fun p1 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p1.1, .var scap, ())) fun c1 =>
      .jnz (.var c1.1) (.jump J (.var ncl, .var tot, .imm true, ())) (
      .let_ (Op.mk (.add i64) (.var tot, du, ())) fun p2 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p2.1, .var scap, ())) fun c2 =>
      .jnz (.var c2.1) (.jump J (.var ncl, .var tot, .imm true, ())) (
      .let_ (Op.mk (.add i64) (.var ncl, .imm 1#64, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.imm 5#64, .var p3.1, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.imm 2200#64, .var p4.1, ())) fun p5 =>
      .let_ (Op.mk (.add i64) (.var p5.1, .var tot, ())) fun p6 =>
      .let_ (Op.mk (.add i64) (.var p6.1, du, ())) fun p7 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p7.1, .var scap, ())) fun c3 =>
      .jnz (.var c3.1) (.jump J (.var ncl, .var tot, .imm true, ())) eOk))) m :=
  head_wp_add rfl rfl <| cl_jnz_ugt (fun _ => head_wp_jump rfl rfl hOvf) fun hc1 =>
    head_wp_add rfl rfl <| cl_jnz_ugt (fun _ => head_wp_jump rfl rfl hOvf) fun hc2 =>
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        head_wp_add rfl rfl <| cl_jnz_ugt (fun _ => head_wp_jump rfl rfl hOvf) fun hc3 =>
        hOk hc1 hc2 hc3

private theorem cl_scr_write_tail {ncl tot : BitVec 64} {full : Bool} {v1 : Arg Val i32}
    {du : Arg Val i64} {J : Cont [i64, i64, .bool]}
    (hi1 : (2200#64 + (ncl <<< (1 : Nat)) + 1#64).toNat < scr.length)
    (hm : ClMem h hp vs R ag ni ar scr m)
    (hJ : ∀ m', ClMem h hp vs R ag ni ar
      (scr.set (2200#64 + (ncl <<< (1 : Nat)) + 1#64).toNat v1.val) m' →
      J (ncl + 1#64, tot + du.val, full, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var ncl, .var s.1, ())) fun sh =>
      .let_ (Op.mk (.add i64) (.imm 2200#64, .var sh.1, ())) fun i0 =>
      .let_ (Op.mk (.add i64) (.var i0.1, .imm 1#64, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (.var i1.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var o.1, ())) fun ptr =>
      .store (t := i32) v1 (.var ptr.1) (
      .let_ (Op.mk (.add i64) (.var ncl, .imm 1#64, ())) fun n1 =>
      .let_ (Op.mk (.add i64) (.var tot, du, ())) fun t1 =>
      .jump J (.var n1.1, .var t1.1, .var full, ()))) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := ncl) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    cl_st_scr_at hi1 hm fun m' hm' => head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      head_wp_jump rfl rfl (hJ m' hm')

private theorem cl_loop2_head {cref : BitVec 64} {fullA : Bool} {eRet : Expr Val Cont [i64]}
    {k : Val i32 → Val i32 → Expr Val Cont [i64]}
    (hcr_le : cref.toNat ≤ h.arena_len.toNat) (hal_lt : h.arena_len.toNat < 2 * 2 ^ 28)
    (hal_ar : h.arena_len.toNat ≤ ar.length) (hm : ClMem h hp vs R ag ni ar scr m)
    (hRet : wp Γ Q X eRet m)
    (hBody : fullA = false → cref.toNat + 3 ≤ h.arena_len.toNat →
      ∀ (hcr : cref.toNat < ar.length) (hcr2 : cref.toNat + 2 < ar.length),
      wp Γ Q X (k (ar[cref.toNat]'hcr) (ar[cref.toNat + 2]'hcr2)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var cref, .imm 3#64, ())) fun p1 =>
      .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p1.1, .var h.arena_len, ())) fun p2 =>
      .jnz (.var p2.1) (.jnz (.var fullA) eRet (
        .let_ (Op.mk (.mul i64) (.var cref, .imm 4#64, ())) fun p3 =>
        .let_ (Op.mk (.add i64) (.var h.arena, .var p3.1, ())) fun p4 =>
        .load i32 (.var p4.1) fun hdr =>
        .let_ (Op.mk (.add i64) (.var cref, .imm 2#64, ())) fun p5 =>
        .let_ (Op.mk (.mul i64) (.var p5.1, .imm 4#64, ())) fun p6 =>
        .let_ (Op.mk (.add i64) (.var h.arena, .var p6.1, ())) fun p7 =>
        .load i32 (.var p7.1) fun csz => k hdr csz)) eRet) m := by
  have hcr29 := Nat.lt_of_le_of_lt hcr_le hal_lt
  have hcr3 := bv64_add3_toNat (Nat.lt_trans (Nat.add_lt_add_right hcr29 3) (by decide))
  refine head_wp_add rfl rfl <| cl_jnz_ule (fun hc0 => ?_) (fun _ => hRet)
  refine head_wp_jnz (vc := fullA) rfl (fun _ => hRet) fun hf => ?_
  have hc_le : cref.toNat + 3 ≤ h.arena_len.toNat := hcr3 ▸ hc0
  have hcr2_lt : cref.toNat + 2 < ar.length := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (by decide : 2 < 3) cref.toNat) (Nat.le_trans hc_le hal_ar)
  have hcr_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hcr2_lt
  have hcr2 := bv64_add2_toNat (Nat.lt_trans (Nat.add_lt_add_right hcr29 2) (by decide))
  exact cl_ld_ar hcr_lt hm <| head_wp_add rfl rfl <| cl_ld_ar (hcr2.symm ▸ hcr2_lt) hm
    (cl_get_congr hcr2 _ hcr2_lt ▸ hBody hf hc_le hcr_lt hcr2_lt)

private theorem cl_arena_clause_guard {cref : BitVec 64} {hdr csz : BitVec 32}
    {eOk eSkip : Expr Val Cont [i64]}
    (hcr3 : (cref + 3#64).toNat = cref.toNat + 3) (hcr29 : cref.toNat < 2 * 2 ^ 28)
    (hal_lt : h.arena_len.toNat < 2 * 2 ^ 28) (hSkip : wp Γ Q X eSkip m)
    (hOk : csz.toNat ≤ h.arena_len.toNat → cref.toNat + 3 + csz.toNat ≤ h.arena_len.toNat →
      wp Γ Q X eOk m) :
    wp Γ Q X (.let_ (Op.mk (.or i32) (.imm 524288#32, .imm 4194304#32, ())) fun p8 =>
      .let_ (Op.mk (.and i32) (.var hdr, .var p8.1, ())) fun p9 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p9.1, .imm 0#32, ())) fun p10 =>
      .jnz (.var p10.1) (
        .let_ (Op.mk (.cmp .uge i32 .bool rfl) (.var csz, .imm 3#32, ())) fun p11 =>
        .jnz (.var p11.1) (.let_ (Op.mk (.zext 32 64) (.var csz, ())) fun p12 =>
          .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p12.1, .var h.arena_len, ())) fun p13 =>
          .jnz (.var p13.1) (.let_ (Op.mk (.add i64) (.var cref, .imm 3#64, ())) fun p14 =>
            .let_ (Op.mk (.zext 32 64) (.var csz, ())) fun p15 =>
            .let_ (Op.mk (.add i64) (.var p14.1, .var p15.1, ())) fun p16 =>
            .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p16.1, .var h.arena_len, ())) fun p17 =>
            .jnz (.var p17.1) eOk eSkip) eSkip) eSkip) eSkip) m :=
  head_wp_or rfl rfl <| head_wp_and rfl rfl <| cl_jnz_eq (fun _ =>
    cl_jnz_uge (fun _ => head_wp_zext rfl (by decide) <| cl_jnz_ule (fun hcsz0 =>
      have hcsz : csz.toNat ≤ h.arena_len.toNat := bv32_setWidth64_toNat csz ▸ hcsz0
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      cl_jnz_ule (fun hend0 => hOk hcsz (cl_bv_add hcr3 (bv32_setWidth64_toNat csz)
        (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right hcr29 3)
          (Nat.lt_of_le_of_lt hcsz hal_lt)) (by decide)) ▸ hend0)) (fun _ => hSkip))
      (fun _ => hSkip)) (fun _ => hSkip)) (fun _ => hSkip)

private theorem cl_watch_head {nclK totK k we : BitVec 64} {fullK : Bool}
    {J_lp : Cont [i64, i64, .bool, i64]} {eExit : Expr Val Cont [i64]}
    {eBin : Tup Cont [[i64, i64, .bool, i64]] → Tup Val [i64] → Tup Val [i32] → Expr Val Cont [i64]}
    (hwe_wc : we.toNat ≤ h.wcap.toNat) (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (hm : ClMem h hp vs R ag ni ar scr m) (hExit : wp Γ Q X eExit m)
    (hLarge : fullK = false → ∀ k2 : BitVec 64, k.toNat < k2.toNat → k2.toNat ≤ h.wcap.toNat →
      J_lp (nclK, totK, fullK, k2, ()) m)
    (hBin : fullK = false → ∀ (hk_wc : k.toNat < h.wcap.toNat),
      k.toNat < (k + 1#64).toNat → (k + 1#64).toNat ≤ h.wcap.toNat →
      ∀ Js : Cont [i64, i64, .bool, i64], (∀ x m', J_lp x m' → Js x m') →
      wp Γ Q X (eBin (Js, ()) (k + 1#64, ())
        ((vs.watch_stk[k.toNat]'(hws_len.symm ▸ hk_wc)) &&& 2147483647#32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var k, .var we, ())) fun p1 =>
      .jnz (.var p1.1) (.jnz (.var fullK) eExit (
        .let_ (Op.mk (.mul i64) (.var k, .imm 4#64, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var h.watch_stk, .var p2.1, ())) fun p3 =>
        .load i32 (.var p3.1) fun w0 =>
        .let_ (Op.mk (.add i64) (.var k, .imm 1#64, ())) fun p4 =>
        .group (sig := [[i64, i64, .bool, i64]]) (fun _ => .cons (fun p =>
          .jump J_lp (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1, ())) .nil) (fun Js =>
          .let_ (Op.mk (.and i32) (.var w0, .imm 2147483648#32, ())) fun p5 =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p5.1, .imm 0#32, ())) fun p6 =>
          .jnz (.var p6.1)
            (.let_ (Op.mk (.and i32) (.var w0, .imm 2147483647#32, ())) fun p7 => eBin Js p4 p7)
            (.group (sig := [[i64]]) (fun _ => .cons (fun p7 =>
              .jump Js.1 (.var nclK, .var totK, .var fullK, .var p7.1, ())) .nil) (fun J2 =>
              .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p4.1, .var we, ())) fun p =>
              .jnz (.var p.1) (.let_ (Op.mk (.add i64) (.var p4.1, .imm 1#64, ())) fun p =>
                .jump J2.1 (.var p.1, ())) (.jump J2.1 (.var p4.1, ()))))))) eExit) m := by
  refine cl_jnz_ult (fun hk_we => ?_) (fun _ => hExit)
  refine head_wp_jnz (vc := fullK) rfl (fun _ => hExit) fun hf => ?_
  have hk_wc := Nat.lt_of_lt_of_le hk_we hwe_wc; have hk1 := bv64_add1_toNat_lt hk_we
  have hk1_gt : k.toNat < (k + 1#64).toNat := hk1.symm ▸ Nat.lt_succ_self _
  have hk1_wc : (k + 1#64).toNat ≤ h.wcap.toNat := hk1.symm ▸ hk_wc
  refine cl_ld_wstk (hws_len.symm ▸ hk_wc) hm <| head_wp_add rfl rfl ?_
  refine wp_join_group J_lp (fun _ p _ hk => by rcases p with ⟨_, _, _, _, ⟨⟩⟩; exact hk)
    fun Js hJs => head_wp_and rfl rfl <|
      cl_jnz_ne (fun _ => head_wp_and rfl rfl (hBin hf hk_wc hk1_gt hk1_wc Js hJs)) fun _ =>
      wp_join_state1 (α := BitVec 64) id
        (fun k2 m2 => m2 = m ∧ k.toNat < k2.toNat ∧ k2.toNat ≤ h.wcap.toNat)
        (fun _ k2 m2 h2 => by
          have hm2 := h2.1; subst m2; dsimp only [Blocks.get]
          exact head_wp_jump rfl rfl <| hJs _ m (hLarge hf k2 h2.2.1 h2.2.2)) fun _ hJ2 =>
        cl_jnz_ult (fun hk1_we =>
          have hk2 := bv64_add1_toNat_lt hk1_we
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJ2 (k + 1#64 + 1#64) m
            ⟨rfl, hk2.symm ▸ Nat.lt_trans hk1_gt (Nat.lt_succ_self _),
              hk2.symm ▸ Nat.le_trans hk1_we hwe_wc⟩)
          (fun _ => head_wp_jump rfl rfl <| hJ2 (k + 1#64) m ⟨rfl, hk1_gt, hk1_wc⟩)

end Kit

/-! ## 3. Public Sub-AST Extractions -/

c0_subexpr! collectArenaLoopSub from kissat_walk_collect_clauses_body at
  [to_jnz 3, jnzF, to_group, body 0, body 0]
c0_subexpr! collectWatchKSub from kissat_walk_collect_clauses_body at
  [to_jnz 3, jnzF, to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzF, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group]

/-! ## 4. Loop 2 (`while (cref + 3 <= alen && !full)`) & Return -/

/-- C0 AST of Loop 2 (`while (cref + 3 <= alen && !full)`) + return in `collect_clauses`. -/
public noncomputable abbrev collectArenaLoopExpr
    (hp two_v scap alen vals arena scr ncl0 tot0 : Val i64)
    (full0 : Val .bool) : Expr Val Cont [i64] :=
  collectArenaLoopSub hp scap two_v alen vals arena scr ncl0 tot0 full0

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
  have hal_lt := Nat.lt_of_le_of_lt hal_le hac
  have h0_mem : 0 + 3 ≤ h.arena_len.toNat →
      0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat := fun h3 => by
    unfold arenaClauseRefs; cases hal : h.arena_len.toNat with
    | zero => exact absurd (hal ▸ h3) (by decide)
    | succ _ => dsimp only [arenaScanRefs]; rw [← hal, ite_eq_left h3]; exact List.mem_cons_self
  refine wp_join_state (α := BitVec 64 × BitVec 64 × Bool × BitVec 64)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun _ mR => ClRetInv h hp vs R mR)
    (fun _ _ mR hR => cl_elim_ret hR fun agR niR arR scrR harR hscrR hpresR hmR =>
      head_wp_jnz rfl
        (fun _ => head_wp_ret rfl
          (hQ agR niR arR scrR 0#64 mR harR hscrR hpresR (cl_mem_to_arrSet hmR)))
        (fun _ => head_wp_and rfl rfl <| head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <|
          head_wp_and rfl rfl <| head_wp_or rfl rfl <| head_wp_ret rfl
            (hQ agR niR arR scrR _ mR harR hscrR hpresR (cl_mem_to_arrSet hmR))))
    fun J_ret hJ_ret => ?_
  refine wp_while_state (α := BitVec 64 × BitVec 64 × Bool × BitVec 64)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s => (if s.2.2.1 then 0 else 1) + (h.arena_len.toNat - s.2.2.2.toNat))
    (fun s mA => ClLp2Inv h hp vs R s.1 s.2.1 s.2.2.1 s.2.2.2 mA)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (ncl0, tot0, full0, 0#64) mE <|
      cl_mk_lp2 rfl hscrE (Nat.zero_le _) h0_mem collectArenaPres_refl hokE hmE)
    fun _ s mA hInv ihA => ?_
  dsimp only [Blocks.get]
  refine cl_elim_lp2 hInv fun agA niA arA scrA harA hscrA hcr_le hcr_ref_imp hpresA hokA hmA => ?_
  have hal_ar : h.arena_len.toNat ≤ arA.length := (harA.trans har_len).symm ▸ hal_le
  have hcr29 := Nat.lt_of_le_of_lt hcr_le hal_lt
  have hcr3 := bv64_add3_toNat (Nat.lt_trans (Nat.add_lt_add_right hcr29 3) (by decide))
  refine cl_loop2_head hcr_le hal_lt hal_ar hmA
    (head_wp_jump rfl rfl <| hJ_ret s mA (cl_mk_ret harA hscrA hpresA hmA))
    fun hfullA_f hc_le hcr_lt hcr2_lt => ?_
  have hfa := hokA hfullA_f; have hcr_ref := hcr_ref_imp hc_le
  let hdr := arA[s.2.2.2.toNat]'hcr_lt; let csz := arA[s.2.2.2.toNat + 2]'hcr2_lt
  refine wp_join_state (α := BitVec 64 × BitVec 64 × Bool) (fun t => (t.1, t.2.1, t.2.2, ()))
    (fun t m1 => ClJ1Inv h hp vs R arA t.1 t.2.1 t.2.2 m1)
    (fun _ t m1 h1I => by
      dsimp only [Blocks.get]
      refine cl_elim_j1 h1I fun ag1 ni1 ar1 scr1 har1 hscr1 hpres1 hok1 hm1 => ?_
      let h1 := (h.set_arena_garbage ag1).set_num_irred ni1
      have harok : ArenaOk h1 ar1 := ⟨hal_le, har1.trans har_len, Nat.lt_trans hac (by decide)⟩
      have hpresA1 := collectArenaPres_trans hpresA hpres1
      have hcr_ref1 : s.2.2.2.toNat ∈ arenaClauseRefs ar1 h.arena_len.toNat :=
        hpres1.refs_eq.symm ▸ hcr_ref
      refine head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
        hArenaNext (hp, s.2.2.2.setWidth 32, ()) m1 _ X
          ⟨h1, ar1, _, harok, cl_mem_arena_call hm1, ?_⟩
      let nc := BitVec.ofNat 32 (arenaNextOff ar1 h1.arena_len.toNat (s.2.2.2.setWidth 32).toNat)
      have hcr_32 := bv64_setWidth32_toNat (Nat.lt_trans hcr29 (by decide))
      have hnxt_le := collect_arenaNextOff_le ar1 h.arena_len.toNat s.2.2.2.toNat
      have hnc64 : (nc.setWidth 64).toNat = arenaNextOff ar1 h.arena_len.toNat s.2.2.2.toNat := by
        rw [bv32_setWidth64_toNat]; dsimp only [nc]; rw [hcr_32]
        exact bv32_ofNat_toNat (Nat.lt_of_le_of_lt hnxt_le (Nat.lt_trans hal_lt (by decide)))
      exact head_wp_zext rfl (by decide) <| cl_jnz_ule
        (fun _ => head_wp_jump rfl rfl <| hJ_ret (t.1, t.2.1, t.2.2, s.2.2.2) m1 <|
          cl_mk_ret har1 hscr1 hpresA1 hm1)
        (fun hgt => head_wp_jump rfl rfl <| ihA (t.1, t.2.1, t.2.2, nc.setWidth 64) m1
          (hfullA_f.symm ▸ cl_meas_step hgt (hnc64.symm ▸ hnxt_le)) <|
          cl_mk_lp2 har1 hscr1 (hnc64.symm ▸ hnxt_le)
            (fun h3 => hnc64.symm ▸ arenaScanRefs_next_uncond (Nat.sub_le _ _) hcr_ref1
              (hnc64 ▸ h3)) hpresA1 hok1 hm1)) fun J1 hJ1 => ?_
  have hkeepA : wp Γ Q X (.jump J1 (.var s.1, .var s.2.1, .var s.2.2.1, ())) mA :=
    head_wp_jump rfl rfl <| hJ1 (s.1, s.2.1, s.2.2.1) mA <|
      cl_mk_j1 harA hscrA collectArenaPres_refl hokA hmA
  refine cl_arena_clause_guard hcr3 hcr29 hal_lt hkeepA fun hcsz_le hc_end => ?_
  have hcsz_lt := Nat.lt_of_le_of_lt hcsz_le hal_lt
  refine wp_join_state (α := Bool × BitVec 64 × BitVec 32) (fun u => (u.1, u.2.1, u.2.2, ()))
    (fun _ mJ => ClJoutInv h hp vs R arA scrA mJ)
    (fun _ u mJ hJI => cl_elim_jout hJI fun agJ niJ arJ harJ hpresJ hmJ =>
      cl_join_fwd3 fun J2 hJ2 =>
        have hskip : wp Γ Q X (.jump J2 (.var s.1, .var s.2.1, .var s.2.2.1, ())) mJ :=
          head_wp_jump rfl rfl <| hJ2 s.1 s.2.1 s.2.2.1 mJ <| hJ1 (s.1, s.2.1, s.2.2.1) mJ <|
            cl_mk_j1 harJ hscrA hpresJ hokA hmJ
        head_wp_jnz rfl (fun _ => hskip) fun _ => cl_jnz_ugt (fun _ =>
          cl_join_fwd3 fun J3 hJ3 =>
            have hovf := hJ3 s.1 s.2.1 true mJ <| hJ2 s.1 s.2.1 true mJ <|
              hJ1 (s.1, s.2.1, true) mJ <|
                cl_mk_j1 harJ hscrA hpresJ (fun hf => Bool.noConfusion hf) hmJ
            cl_jnz_ugt (fun _ => head_wp_jump rfl rfl hovf) fun hun_sc =>
              cl_cap_check (du := .var u.2.1) hovf fun hc1 hc2 hc3 =>
                have hbd := cl_fit_step hsc hfa.1 hfa.2.1 hun_sc hc1 hc2 hc3
                have hscrA_sc := hscrA.trans hscr_len
                cl_scr_addr0 <| head_wp_trunc rfl (by decide) <|
                  cl_st_scr_at (hscrA_sc.symm ▸ hbd.1) hmJ fun m3 hm3 =>
                  cl_scr_write_tail (List.length_set.trans hscrA_sc |>.symm ▸ hbd.2.1) hm3
                    fun m4 hm4 => hJ3 (s.1 + 1#64) (s.2.1 + u.2.1) s.2.2.1 m4 <|
                      hJ2 (s.1 + 1#64) (s.2.1 + u.2.1) s.2.2.1 m4 <|
                        hJ1 (s.1 + 1#64, s.2.1 + u.2.1, s.2.2.1) m4 <|
                          cl_mk_j1 harJ (List.length_set.trans (List.length_set.trans hscrA))
                            hpresJ (fun _ => hbd.2.2) hm4) (fun _ => hskip))
    fun _ hJs_out => ?_
  refine wp_while_state_pure (α := BitVec 64 × BitVec 32) (fun u => (u.1, u.2, ()))
    (fun u => csz.toNat - u.2.toNat) (fun u => u.1.toNat ≤ u.2.toNat ∧ u.2.toNat ≤ csz.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, 0#32) ⟨Nat.le_refl 0, Nat.zero_le _⟩)
    fun _ u hu ihJ => ?_
  dsimp only [Blocks.get]
  refine cl_jnz_ult (fun hj_lt => ?_) (fun _ => head_wp_jump rfl rfl <|
    hJs_out (false, u.1, u.2) mA (cl_mk_jout harA collectArenaPres_refl hmA))
  have hj_ar_n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt (s.2.2.2.toNat + 3))
    (Nat.le_trans hc_end hal_ar)
  have hj_idx := cl_bv_add hcr3 (bv32_setWidth64_toNat u.2) (Nat.lt_trans
    (Nat.add_lt_add_left hj_lt (s.2.2.2.toNat + 3))
    (Nat.lt_of_le_of_lt hc_end (Nat.lt_trans hal_lt (by decide : 2 * 2 ^ 28 < 2 ^ 64))))
  have hj1 := bv32_add1_bv_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt)
    (Nat.lt_trans hcsz_lt (by decide : 2 * 2 ^ 28 < 2 ^ 32)))
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cl_ld_ar (hj_idx.symm ▸ hj_ar_n) hmA ?_
  let lit := arA[(s.2.2.2 + 3#64 + u.2.setWidth 64).toNat]'(hj_idx.symm ▸ hj_ar_n)
  refine wp_join_state_pure (α := Bool × BitVec 64) (fun v => (v.1, v.2, ()))
    (fun v => v.2.toNat ≤ u.2.toNat + 1)
    (fun _ v hv => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihJ (v.2, u.2 + 1#32) (hj1.symm ▸ cl_sub_succ hj_lt) ⟨hj1.symm ▸ hv, hj1.symm ▸ hj_lt⟩)
    fun _ hJ3 => ?_
  refine head_wp_zext rfl (by decide) <| cl_jnz_ult (fun hlit_lt => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJ3 (false, u.1) (Nat.le_succ_of_le hu.1))
  have hlit_v : lit.toNat < vs.values.length :=
    hvals_len.symm ▸ Nat.lt_of_lt_of_le (bv32_setWidth64_toNat lit ▸ h2v ▸ hlit_lt)
      (Nat.mul_le_mul_left 2 hcv_le)
  refine cl_ld_vals_u32 hlit_v hmA <| cl_jnz_i8_zero ?_ ?_
  · refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_or rfl rfl <|
      cl_st_ar_at hcr_lt hmA fun m1 hm1 => ?_
    let ag' := agA + 3#64 + csz.setWidth 64
    refine cl_ld_hdr (off := 472) (by decide) (FullHdr.slice_arena_garbage _) hm1 <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      cl_st_hdr (off := 472) (ag' := ag') (ni' := niA) (by decide) (FullHdr.slice_arena_garbage _)
        ((FullHdr.set_arena_garbage_toBytes _ ag').trans
          (congrArg FullHdr.toBytes (cl_hdr_set_ag h agA niA ag'))) hm1 fun m2 hm2 =>
      wp_join0 (fun m4 => ∃ ni4, ClMem h hp vs R ag' ni4 _ scrA m4)
        (fun _ m4 h4 => Exists.elim h4 fun ni4 hm4 =>
          have hhdr_eq : arA[s.2.2.2.toNat]?.getD 0#32 = hdr := (cl_getD_eq 0#32 hcr_lt).symm
          have hpres : CollectArenaPres h.cur_vars.toNat h.arena_len.toNat arA
              (arA.set s.2.2.2.toNat (hdr ||| 524288#32)) :=
            hhdr_eq ▸ collect_mark_garb_pres hal_ar hcr_ref hc_le
              (by unfold arenaClauseSize; rw [← cl_getD_eq 0#32 hcr2_lt]; exact hc_end)
          head_wp_jump rfl rfl <| hJs_out (true, u.1, u.2) m4 <|
            cl_mk_jout (List.length_set.trans harA) hpres hm4)
        fun _ hJ0 => cl_ld_hdr (off := 488) (by decide) (FullHdr.slice_num_irred _) hm2 <|
          cl_jnz_ugt (fun _ => cl_ld_hdr (off := 488) (by decide) (FullHdr.slice_num_irred _) hm2 <|
            head_wp_sub rfl rfl <| cl_st_hdr (off := 488) (ag' := ag') (ni' := niA - 1#64)
              (by decide) (FullHdr.slice_num_irred _)
              ((FullHdr.set_num_irred_toBytes _ (niA - 1#64)).trans
                (congrArg FullHdr.toBytes (cl_hdr_set_ni h ag' niA (niA - 1#64)))) hm2
              fun m3 hm3 => head_wp_jump rfl rfl (hJ0 m3 ⟨niA - 1#64, hm3⟩))
            (fun _ => head_wp_jump rfl rfl (hJ0 m2 ⟨niA, hm2⟩))
  · refine wp_join_state_pure (α := BitVec 64) (fun v => (v, ()))
      (fun v => v.toNat ≤ u.2.toNat + 1)
      (fun _ v hv => head_wp_jump rfl rfl <| hJ3 (false, v) hv) fun _ hJ4 =>
      cl_jnz_i8_zero (head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJ4 (u.1 + 1#64)
        (bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hu.1 hj_lt))
          (Nat.lt_trans hcsz_lt (by decide : 2 * 2 ^ 28 < 2 ^ 64))) |>.symm ▸
            Nat.add_le_add_right hu.1 1))
        (head_wp_jump rfl rfl <| hJ4 u.1 (Nat.le_succ_of_le hu.1))

/-! ## 5. Inner Watch-List `k < we` Loop of Loop 1 -/

/-- Inner watch-list `k < we` loop body of Loop 1 for `kissat_walk_collect_clauses`. -/
public noncomputable abbrev collectWatchKExpr
    (ncl0 tot0 : Val i64) (full0 : Val .bool)
    (offv we scap two_v vals_p wstk_p scr_p lit0 : Val i64)
    (Js_exit : Cont [i64, i64, .bool]) : Expr Val Cont [i64] :=
  collectWatchKSub scap two_v vals_p wstk_p scr_p ncl0 tot0 full0 lit0 offv (Js_exit, ()) we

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
  have _ := hwc; have hwe_wc := Nat.le_trans hwe_le hwl_le
  have h2_lit0 : lit0.toNat < vs.values.length :=
    hvals_len.symm ▸ Nat.lt_of_lt_of_le hlit_lt (Nat.mul_le_mul_left 2 hcv_le)
  refine wp_while_state (α := BitVec 64 × BitVec 64 × Bool × BitVec 64)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s => (if s.2.2.1 then 0 else 1) + (h.wcap.toNat - s.2.2.2.toNat))
    (fun s mK => s.2.2.2.toNat ≤ h.wcap.toNat ∧ ClWkBInv h hp vs R s.1 s.2.1 s.2.2.1 mK)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (ncl0, tot0, full0, offv) mL
      ⟨Nat.le_trans hoff_le hwe_wc, cl_mk_wkb hscrL hokL hmL⟩)
    fun _ s mK hInv ihK => cl_elim_wkb hInv.2 fun scrK hscrK hokK hmK => ?_
  refine cl_watch_head hwe_wc hws_len hmK
    (head_wp_jump rfl rfl <| hJs_exit s.1 s.2.1 s.2.2.1 mK ⟨scrK, hscrK, hokK, hmK⟩)
    (fun hf k2 hg hl => ihK (s.1, s.2.1, s.2.2.1, k2) mK (hf.symm ▸ cl_meas_step hg hl)
      ⟨hl, cl_mk_wkb hscrK hokK hmK⟩)
    fun hfullK_f hk_wc hk1_gt hk1_wc _ hJs => ?_
  have hfk := hokK hfullK_f
  let lit1 := (vs.watch_stk[s.2.2.2.toNat]'(hws_len.symm ▸ hk_wc)) &&& 2147483647#32
  refine wp_join_state (α := BitVec 64 × BitVec 64 × Bool) (fun t => (t.1, t.2.1, t.2.2, ()))
    (fun t mB => ClWkBInv h hp vs R t.1 t.2.1 t.2.2 mB)
    (fun _ t mB hBI => by
      dsimp only [Blocks.get]
      exact head_wp_jump rfl rfl <| hJs _ mB <| ihK (t.1, t.2.1, t.2.2, s.2.2.2 + 1#64) mB
        (hfullK_f.symm ▸ cl_meas_step hk1_gt hk1_wc) ⟨hk1_wc, hBI⟩) fun JB hJB => ?_
  have hskip : wp Γ Q X (.jump JB (.var s.1, .var s.2.1, .var s.2.2.1, ())) mK :=
    head_wp_jump rfl rfl <| hJB (s.1, s.2.1, s.2.2.1) mK (cl_mk_wkb hscrK hokK hmK)
  refine head_wp_zext rfl (by decide) <| cl_jnz_ult (fun hlit1_lt => ?_) (fun _ => hskip)
  refine head_wp_zext rfl (by decide) <| cl_jnz_ult (fun _ => ?_) (fun _ => hskip)
  have hlit1_v : lit1.toNat < vs.values.length :=
    hvals_len.symm ▸ Nat.lt_of_lt_of_le (bv32_setWidth64_toNat lit1 ▸ h2cv ▸ hlit1_lt)
      (Nat.mul_le_mul_left 2 hcv_le)
  refine cl_ld_vals_u32 hlit1_v hmK <| cl_jnz_i8_zero ?_ hskip
  refine wp_join0 (fun mJ => mJ = mK) (fun _ _ hmJ => hmJ ▸ cl_join_fwd3 fun J3 hJ3 =>
    have hovf := hJ3 s.1 s.2.1 true mK <| hJB (s.1, s.2.1, true) mK <|
      cl_mk_wkb hscrK (fun hf => Bool.noConfusion hf) hmK
    cl_cap_check (du := .imm 2#64) hovf fun hc1 hc2 hc3 =>
      have h2_sc : (2#64 : BitVec 64).toNat ≤ h.scratch_cap.toNat :=
        Nat.le_trans (by decide : 2 ≤ 2200)
          (Nat.le_trans (Nat.le_add_right 2200 _) (Nat.le_trans (Nat.le_add_right _ _) hfk.2.2))
      have hbd := cl_fit_step hsc hfk.1 hfk.2.1 h2_sc hc1 hc2 hc3
      have hscrK_sc := hscrK.trans hscr_len
      cl_scr_addr0 <| head_wp_trunc rfl (by decide) <| head_wp_or rfl rfl <|
        cl_st_scr_at (hscrK_sc.symm ▸ hbd.1) hmK fun m1 hm1 =>
        cl_scr_write_tail (List.length_set.trans hscrK_sc |>.symm ▸ hbd.2.1) hm1 fun m2 hm2 =>
          hJ3 (s.1 + 1#64) (s.2.1 + 2#64) s.2.2.1 m2 <|
            hJB (s.1 + 1#64, s.2.1 + 2#64, s.2.2.1) m2 <|
              cl_mk_wkb (List.length_set.trans (List.length_set.trans hscrK))
                (fun _ => hbd.2.2) hm2)
    fun _ hJ0 => cl_ld_vals_u64 h2_lit0 hmK <|
      cl_jnz_i8_zero (head_wp_jump rfl rfl (hJ0 mK rfl)) <|
      cl_ld_vals_u32 hlit1_v hmK <| cl_jnz_i8_zero (head_wp_jump rfl rfl (hJ0 mK rfl)) hskip

end LeanQbe.T.Examples.Kissat.Proofs.Walk
