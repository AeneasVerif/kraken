/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure Helpers for `kissat_rewatch_*`
(`Proofs.Collect.RewatchHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect

/-! ## 1. Memory Predicate, Header & `ArrLensOk` / `WatchArenaBounds` Bridges -/

public abbrev RewatchMem (hp : BitVec 64) (h : FullHdr) (wl wu oom : BitVec 64)
    (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((((h.set_wlen wl).set_wusable wu).set_oom oom).At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.level lvl ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R

public theorem rewatchMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h collectRewatchArrs vs ⋆ R) m) :
    RewatchMem hp h h.wlen h.wusable h.oom vs.arena vs.values vs.level vs.watch_vec vs.watch_stk
      vs.wsort R m := by
  have hs : ((h.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom = h := by
    cases h; simp [FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_oom]
  rw [RewatchMem, hs]
  simpa only [collectRewatchArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

public theorem rewatchMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wl' wu' oom' : BitVec 64} {ar' wvec' wstk' wsort' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RewatchMem hp h wl' wu' oom' ar' vs.values vs.level wvec' wstk' wsort' R m) :
    (Eq ((collectRewatchHdr h wl' wu' oom').At hp) ⋆
      ArrSet (collectRewatchHdr h wl' wu' oom') collectRewatchArrs
        ((((vs.set .arena ar').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
      R) m := by
  have harr : ArrSet (collectRewatchHdr h wl' wu' oom') collectRewatchArrs
      ((((vs.set .arena ar').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') =
      (array (t := i32) h.arena ar' ⋆
        (array (t := i8) h.values vs.values ⋆
          (array (t := i32) h.level vs.level ⋆
            (array (t := i32) h.watch_vec wvec' ⋆
              (array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort'))))) := by
    simp only [collectRewatchArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
    rfl
  rw [harr]
  simpa only [RewatchMem, collectRewatchHdr, sep_assoc] using hm

public theorem rewatchMem_to_push_pre {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wl wu : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RewatchMem hp h wl wu h.oom ar vs.values vs.level wvec wstk wsort R m) :
    let h0 := collectRewatchHdr h wl wu h.oom
    let vs0 := (((vs.set .arena ar).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort
    (Eq (h0.At hp) ⋆ ArrSet h0 collectRewatchArrs vs0 ⋆ R) m :=
  rewatchMem_to_arrSet hm

public theorem pushWatchHdr_rewatch_eq (h : FullHdr) (wl wu wl' wu' : BitVec 64) :
    pushWatchHdr (collectRewatchHdr h wl wu h.oom) wl' wu' =
      collectRewatchHdr h wl' wu' h.oom := by
  cases h; simp [pushWatchHdr, collectRewatchHdr, FullHdr.set_wlen, FullHdr.set_wusable,
    FullHdr.set_oom]

public theorem rewatch_push_vs_eq (vs : ArrVals)
    (ar wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)) :
    let vs0 := (((vs.set .arena ar).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort
    ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      (((vs.set .arena ar).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' := by
  cases vs; rfl

public theorem rewatchMem_of_push_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wl wu wl' wu' : BitVec 64} {ar wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((pushWatchHdr (collectRewatchHdr h wl wu h.oom) wl' wu').At hp) ⋆
      ArrSet (pushWatchHdr (collectRewatchHdr h wl wu h.oom) wl' wu') collectRewatchArrs
        (((((((vs.set .arena ar).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort).set
          .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆ R) m) :
    RewatchMem hp h wl' wu' h.oom ar vs.values vs.level wvec' wstk' wsort' R m := by
  rw [pushWatchHdr_rewatch_eq, rewatch_push_vs_eq] at hm
  have harr : ArrSet (collectRewatchHdr h wl' wu' h.oom) collectRewatchArrs
      ((((vs.set .arena ar).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') =
      (array (t := i32) h.arena ar ⋆
        (array (t := i8) h.values vs.values ⋆
          (array (t := i32) h.level vs.level ⋆
            (array (t := i32) h.watch_vec wvec' ⋆
              (array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort'))))) := by
    simp only [collectRewatchArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
    rfl
  rw [harr] at hm
  simpa only [RewatchMem, collectRewatchHdr, sep_assoc] using hm

public theorem rewatch_arrLensOk_upd {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectRewatchArrs vs)
    {ar wvec wstk wsort : List (BitVec 32)} {wl' wu' oom' : BitVec 64}
    (har : ar.length = h.arena_cap.toNat)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hwl : wstk.length = h.wcap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) :
    ArrLensOk (collectRewatchHdr h wl' wu' oom') collectRewatchArrs
      ((((vs.set .arena ar).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort) := by
  have hc : h.CfgEq (collectRewatchHdr h wl' wu' oom') := rfl
  have h1 := col_arrLensOk_congr_hdr hc hlen
  have h2 := col_arrLensOk_set h1 (a := .arena) (xs := ar)
    (by rw [expectedArrLen_congr_hdr hc]; exact har)
  have h3 := col_arrLensOk_set h2 (a := .watch_vec) (xs := wvec)
    (by rw [expectedArrLen_congr_hdr hc]; exact hwv)
  have h4 := col_arrLensOk_set h3 (a := .watch_stk) (xs := wstk)
    (by rw [expectedArrLen_congr_hdr hc]; exact hwl)
  exact col_arrLensOk_set h4 (a := .wsort) (xs := wsort)
    (by rw [expectedArrLen_congr_hdr hc]; exact hws)

public theorem rewatch_watchArenaBounds_upd {h : FullHdr} (hb : WatchArenaBounds h)
    {wl' wu' oom' : BitVec 64} (hwl : wl'.toNat ≤ h.wcap.toNat) :
    WatchArenaBounds (collectRewatchHdr h wl' wu' oom') :=
  { hdr :=
      { max_vars_lt := hb.hdr.max_vars_lt
        wcap_lt := hb.hdr.wcap_lt
        cur_vars_le := hb.hdr.cur_vars_le
        wlen_le := hwl }
    arena_cap_lt := hb.arena_cap_lt
    arena_len_le := hb.arena_len_le }

public theorem rewatch_watchHdrBounds_upd {h : FullHdr} (hb : WatchArenaBounds h)
    {wl' wu' oom' : BitVec 64} (hwl : wl'.toNat ≤ h.wcap.toNat) :
    WatchHdrBounds (collectRewatchHdr h wl' wu' oom') :=
  (rewatch_watchArenaBounds_upd hb hwl).hdr

/-! ## 2. Pure BitVec & Clause-Literal Permutation Helpers -/

public theorem rw_bv32_large_props (l : BitVec 32) :
    ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 from rfl,
      BitVec.and_zero]
  · intro h
    have h31 := congrArg (fun x : BitVec 32 => x[31]) h
    revert h31; simp

public theorem rw_bv64_setWidth32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

public theorem rw_u32_ofNat_lt {p alen : Nat} (ha : alen < 2 * dimacsBound) (hp : p < alen) :
    (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat = p ∧
    (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat < 0x80000000 ∧
    BitVec.truncate 32 (BitVec.ofNat 64 p) ≠ 0xFFFFFFFF#32 := by
  unfold dimacsBound at ha
  have hto : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat = p := by
    change (BitVec.setWidth 32 (BitVec.ofNat 64 p)).toNat = p
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hto, by omega, ?_⟩
  intro heq
  have h1 := congrArg BitVec.toNat heq
  have hmax : (0xFFFFFFFF#32).toNat = 2 ^ 32 - 1 := by decide
  rw [hto, hmax] at h1
  omega

private theorem list_count_set {α : Type} [DecidableEq α] (xs : List α) (i : Nat) (v x : α)
    (hi : i < xs.length) :
    (xs.set i v).count x + (if xs[i] = x then 1 else 0) =
      xs.count x + (if v = x then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero]
      simp only [List.count_cons, beq_iff_eq]
      split <;> split <;> omega
    | succ j =>
      simp only [List.set_cons_succ, List.getElem_cons_succ]
      simp only [List.count_cons]
      have ihj := ih j (by simpa using hi)
      omega

private theorem list_swap_perm {α : Type} [DecidableEq α] (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) :
    ((xs.set a (xs[b]'hb)).set b (xs[a]'ha)).Perm xs := by
  by_cases hab : a = b
  · subst hab
    simp [List.set_getElem_self]
  · rw [List.perm_iff_count]
    intro x
    have ha1 : a < (xs.set a (xs[b]'hb)).length := by simpa using ha
    have hb1 : b < (xs.set a (xs[b]'hb)).length := by simpa using hb
    have h1 := list_count_set xs a (xs[b]'hb) x ha
    have h2 := list_count_set (xs.set a (xs[b]'hb)) b (xs[a]'ha) x hb1
    rw [List.getElem_set_ne (by omega)] at h2
    omega

private theorem list_drop_set_ge {α : Type} (xs : List α) {k idx : Nat} (hk : k ≤ idx)
    (v : α) :
    (xs.set idx v).drop k = (xs.drop k).set (idx - k) v := by
  induction xs generalizing k idx with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases idx with
      | zero => omega
      | succ idx =>
        simp only [List.set_cons_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
        exact ih (by omega)

private theorem list_take_set_lt {α : Type} (xs : List α) {sz idx : Nat} (hi : idx < sz)
    (v : α) :
    (xs.set idx v).take sz = (xs.take sz).set idx v := by
  induction xs generalizing sz idx with
  | nil => simp
  | cons x xs ih =>
    cases sz with
    | zero => omega
    | succ sz =>
      cases idx with
      | zero => simp
      | succ idx =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        rw [ih (by omega)]

public theorem rw_swap_clause_lits_perm {ar : List (BitVec 32)} {p sz a b : Nat}
    (hfit : p + 3 + sz ≤ ar.length) (ha : a < sz) (hb : b < sz)
    (hsz : arenaClauseSize ar p = sz)
    (h2eq : (((((ar.set (p + 3 + a) (ar[p + 3 + b]'(by omega))).set (p + 3 + b)
        (ar[p + 3 + a]'(by omega))).drop (p + 3)).take sz).map BitVec.toNat) =
      arenaClauseLits ((ar.set (p + 3 + a) (ar[p + 3 + b]'(by omega))).set (p + 3 + b)
        (ar[p + 3 + a]'(by omega))) p) :
    (arenaClauseLits ((ar.set (p + 3 + a) (ar[p + 3 + b]'(by omega))).set (p + 3 + b)
      (ar[p + 3 + a]'(by omega))) p).Perm (arenaClauseLits ar p) := by
  rw [← h2eq]
  let pa := p + 3 + a
  let pb := p + 3 + b
  let l0 := (ar.drop (p + 3)).take sz
  have hl0_len : l0.length = sz := by simp [l0]; omega
  have h1 : ((ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))).drop (p + 3) =
      ((ar.drop (p + 3)).set a (ar[pb]'(by omega))).set b (ar[pa]'(by omega)) := by
    rw [list_drop_set_ge _ (by omega), list_drop_set_ge _ (by omega)]
    simp only [pa, pb, Nat.add_sub_cancel_left]
  have h2 : (((ar.drop (p + 3)).set a (ar[pb]'(by omega))).set b
      (ar[pa]'(by omega))).take sz = (l0.set a (l0[b]'(by omega))).set b (l0[a]'(by omega)) := by
    rw [list_take_set_lt _ hb, list_take_set_lt _ ha]
    have ha_l : l0[a]'(by omega) = ar[pa]'(by omega) := by
      simp [l0, pa, List.getElem_take, List.getElem_drop]
    have hb_l : l0[b]'(by omega) = ar[pb]'(by omega) := by
      simp [l0, pb, List.getElem_take, List.getElem_drop]
    rw [ha_l, hb_l]
  rw [h1, h2]
  have hperm := list_swap_perm (a := a) (b := b) l0 (by omega) (by omega)
  unfold arenaClauseLits
  rw [hsz]
  exact hperm.map BitVec.toNat

/-! ## 3. Arena Chain, Preservation & `WatchesInv` Helpers -/

public theorem rw_arenaNextOff_no_shrk {ar : List (BitVec 32)} {alen r : Nat}
    (hno : (arenaHdr ar r &&& 0x00800000#32) = 0#32)
    (hfit : r + 3 + arenaClauseSize ar r ≤ alen) :
    arenaNextOff ar alen r = r + 3 + arenaClauseSize ar r := by
  unfold arenaHdr at hno
  unfold arenaClauseSize at hfit
  unfold arenaNextOff arenaClauseSize
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp [hno])]

private theorem rw_arenaScanRefs_congr_aux (ar1 ar2 : List (BitVec 32)) (alen : Nat) :
    ∀ fuel pos,
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 alen r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 alen pos fuel = arenaScanRefs ar1 alen pos fuel
  | 0, _, _ => rfl
  | fuel + 1, pos, h => by
    unfold arenaScanRefs
    split
    · next h3 =>
      have hhead : pos ∈ pos :: arenaScanRefs ar1 alen (arenaNextOff ar1 alen pos) fuel :=
        List.mem_cons_self
      have hn : arenaNextOff ar2 alen pos = arenaNextOff ar1 alen pos := h pos (by
        unfold arenaScanRefs; rw [ite_eq_left h3]; exact hhead)
      rw [hn, rw_arenaScanRefs_congr_aux ar1 ar2 alen fuel (arenaNextOff ar1 alen pos)
        (fun r hr => h r (by
          unfold arenaScanRefs; rw [ite_eq_left h3]; exact List.mem_cons_of_mem _ hr))]
    · rfl

private theorem rw_arenaScanRefs_step_disjoint (ar : List (BitVec 32)) (alen : Nat)
    (hwf : ∀ r ∈ arenaClauseRefs ar alen,
      r + 3 ≤ arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ alen) :
    ∀ fuel pos r1 r2,
      (∀ r ∈ arenaScanRefs ar alen pos fuel,
        r + 3 ≤ arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ alen) →
      r1 ∈ arenaScanRefs ar alen pos fuel →
      r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, _, h1, _, _ => by simp [arenaScanRefs] at h1
  | fuel + 1, pos, r1, r2, hsub, h1, h2, hlt => by
    unfold arenaScanRefs at h1 h2
    split at h1
    · next h3 =>
      have hsub_tl : ∀ r ∈ arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel,
          r + 3 ≤ arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ alen :=
        fun r hr => hsub r (by
          unfold arenaScanRefs; rw [ite_eq_left h3]; exact List.mem_cons_of_mem _ hr)
      rw [ite_eq_left h3] at h2
      have hpos_le : ∀ fuel' pos' x,
          (∀ z ∈ arenaScanRefs ar alen pos' fuel', z + 3 ≤ arenaNextOff ar alen z) →
          x ∈ arenaScanRefs ar alen pos' fuel' → pos' ≤ x := by
        intro fuel'
        induction fuel' with
        | zero => intro _ _ _ hx; simp [arenaScanRefs] at hx
        | succ f' ihf =>
          intro pos' x hz hx
          unfold arenaScanRefs at hx
          split at hx
          · next h3' =>
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.le_refl _
            · have ihx := ihf (arenaNextOff ar alen pos') x (fun z hz' => hz z (by
                unfold arenaScanRefs; rw [ite_eq_left h3']; exact List.mem_cons_of_mem _ hz')) hx'
              have hhead := hz pos' (by
                unfold arenaScanRefs; rw [ite_eq_left h3']; exact List.mem_cons_self)
              omega
          · simp at hx
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · omega
        · exact hpos_le fuel (arenaNextOff ar alen r1) r2 (fun z hz => (hsub_tl z hz).1) h2'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · have := hpos_le fuel (arenaNextOff ar alen r2) r1 (fun z hz => (hsub_tl z hz).1) h1'
          have hpos_step := (hsub r2 (by
            unfold arenaScanRefs; rw [ite_eq_left h3]; exact List.mem_cons_self)).1
          omega
        · exact rw_arenaScanRefs_step_disjoint ar alen hwf fuel (arenaNextOff ar alen pos) r1 r2
            hsub_tl h1' h2' hlt
    · simp at h1

public theorem rw_refs_disjoint {ar : List (BitVec 32)} {alen r1 r2 : Nat}
    (hwf : ∀ r ∈ arenaClauseRefs ar alen,
      r + 3 ≤ arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ alen)
    (h1 : r1 ∈ arenaClauseRefs ar alen) (h2 : r2 ∈ arenaClauseRefs ar alen) (hlt : r1 < r2) :
    arenaNextOff ar alen r1 ≤ r2 :=
  rw_arenaScanRefs_step_disjoint ar alen hwf alen 0 r1 r2 hwf h1 h2 hlt

public theorem rw_arenaPermEq_refl (alen : Nat) (ar : List (BitVec 32)) :
    ArenaPermEq alen ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩

public theorem rw_arenaPermEq_trans {alen : Nat} {ar0 ar1 ar2 : List (BitVec 32)}
    (h01 : ArenaPermEq alen ar0 ar1) (h12 : ArenaPermEq alen ar1 ar2) :
    ArenaPermEq alen ar0 ar2 := by
  refine ⟨h12.1.trans h01.1, fun r hr => ?_⟩
  have hr1 : r ∈ arenaClauseRefs ar1 alen := h01.1 ▸ hr
  obtain ⟨hs01, hg01, hp01⟩ := h01.2 r hr
  obtain ⟨hs12, hg12, hp12⟩ := h12.2 r hr1
  exact ⟨hs12.trans hs01, hg12.trans hg01, hp12.trans hp01⟩

public theorem rw_watchSliceOk_relocate {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hb hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hb hne hlt hent
      (ih fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @large p rem w0 cr hp hp1 hnb hlt href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1)
      hnb hlt href (ih fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))

public theorem rw_watchSliceOk_congr_refs {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar' wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hb hne hlt hent _ ih => exact .bin hp hb hne hlt hent ih
  | large hp hp1 hnb hlt href _ ih =>
    exact .large hp hp1 hnb hlt (hrefs ▸ href) ih

public theorem rw_watchSliceOk_append_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 cr : BitVec 32}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hp : wstk[p + rem]? = some w0) (hp1 : wstk[p + rem + 1]? = some cr)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 0x80000000)
    (href : cr.toNat ∈ arenaClauseRefs ar al) :
    WatchSliceOk F_cur cv al ar wstk lit p (rem + 2) := by
  induction h with
  | empty =>
    rw [Nat.zero_add]
    exact .large (by simpa using hp) (by simpa using hp1) hnb hlt href .empty
  | @bin p rem w0' hbp hb hne hlt' hent htl ih =>
    rw [show rem + 1 + 2 = (rem + 2) + 1 by omega]
    exact .bin hbp hb hne hlt' hent
      (ih (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp1))
  | @large p rem w0' cr' hbp hbp1 hnb' hlt' href' htl ih =>
    rw [show rem + 2 + 2 = (rem + 2) + 2 by omega]
    exact .large hbp hbp1 hnb' hlt' href'
      (ih (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp1))

private theorem rw_arenaSkipShrk_le_self {ar : List (BitVec 32)} {alen q : Nat} :
    ∀ fuel, q ≤ alen → q ≤ arenaSkipShrk ar alen q fuel
  | 0, h => by simp [arenaSkipShrk, h]
  | fuel + 1, h => by
    unfold arenaSkipShrk
    split
    · next hqa =>
      split
      · have h1 := rw_arenaSkipShrk_le_self (ar := ar) (alen := alen) (q := q + 1) fuel (by omega)
        omega
      · omega
    · omega

private theorem rw_arenaSkipShrk_congr_le {ar ar1 : List (BitVec 32)} {alen p q : Nat} :
    ∀ fuel, q ≤ p → p ≤ alen → arenaSkipShrk ar alen q fuel ≤ p →
      (∀ i < p, ar1[i]? = ar[i]?) →
      arenaSkipShrk ar1 alen q fuel = arenaSkipShrk ar alen q fuel
  | 0, _, _, _, _ => rfl
  | fuel + 1, hqp, hpal, hle, heq => by
    unfold arenaSkipShrk at hle ⊢
    split at hle
    · next hqa =>
      have hq_lt_p : q < p := by
        rcases Nat.lt_or_ge q p with hlt | hge
        · exact hlt
        · have hqp' : q = p := by omega
          subst hqp'
          split at hle
          · have h1 :=
              rw_arenaSkipShrk_le_self (ar := ar) (alen := alen) (q := q + 1) fuel (by omega)
            omega
          · omega
      rw [ite_eq_left hqa, ite_eq_left hqa, heq q hq_lt_p]
      split at hle
      · next hne =>
        rw [ite_eq_left hne, ite_eq_left hne]
        exact rw_arenaSkipShrk_congr_le fuel (by omega) hpal hle heq
      · next hne => rw [ite_eq_right hne, ite_eq_right hne]
    · next hqa => rw [ite_eq_right hqa, ite_eq_right hqa]

private theorem rw_arenaSkipShrk_congr_ge {ar ar1 : List (BitVec 32)} {alen lo q : Nat} :
    ∀ fuel, lo ≤ q → (∀ i, lo ≤ i → i < alen → ar1[i]? = ar[i]?) →
      arenaSkipShrk ar1 alen q fuel = arenaSkipShrk ar alen q fuel
  | 0, _, _ => rfl
  | fuel + 1, hlo, heq => by
    unfold arenaSkipShrk
    split
    · next hqa =>
      rw [heq q hlo hqa]
      split
      · exact rw_arenaSkipShrk_congr_ge fuel (by omega) heq
      · rfl
    · rfl

private theorem rw_arenaSkipShrk_exists_lt {ar : List (BitVec 32)} {alen p q : Nat} :
    ∀ fuel, q ≤ p → q < alen → alen ≤ ar.length → q + fuel = alen →
      arenaSkipShrk ar alen q fuel ≤ p →
      (∃ t0, q ≤ t0 ∧ t0 < alen ∧ ar[t0]? = some 0xFFFFFFFF#32) →
      ∃ t, q ≤ t ∧ t < p ∧ ar[t]? = some 0xFFFFFFFF#32
  | 0, _, hqa, _, hfl, _, _ => by omega
  | fuel + 1, hqp, hqa, hal, hfl, hle, ⟨t0, ht0_1, ht0_2, ht0_v⟩ => by
    unfold arenaSkipShrk at hle
    rw [ite_eq_left hqa] at hle
    have hq_lt_p : q < p := by
      rcases Nat.lt_or_ge q p with hlt | hge
      · exact hlt
      · have hqp' : q = p := by omega
        subst hqp'
        split at hle
        · have h1 :=
            rw_arenaSkipShrk_le_self (ar := ar) (alen := alen) (q := q + 1) fuel (by omega)
          omega
        · omega
    split at hle
    · next hne =>
      have hqt0 : q ≠ t0 := by
        rintro rfl
        have h1 : ar[q]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by simp [ht0_v]
        exact hne h1
      obtain ⟨t, ht1, ht2, htv⟩ :=
        rw_arenaSkipShrk_exists_lt fuel (by omega) (by omega) hal (by omega) hle
          ⟨t0, by omega, ht0_2, ht0_v⟩
      exact ⟨t, by omega, ht2, htv⟩
    · next hne =>
      have hget : ar[q]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := Classical.not_not.mp hne
      have hq_len : q < ar.length := by omega
      refine ⟨q, Nat.le_refl _, hq_lt_p, ?_⟩
      rw [List.getElem?_eq_getElem hq_len, Option.getD_some] at hget
      rw [List.getElem?_eq_getElem hq_len, hget]

public theorem rw_arena_modify_body {F_cur : List (List Nat)} {cv alen wl acap : Nat}
    {ar ar1 wvec wstk : List (BitVec 32)} {p sz : Nat}
    (hal_le : alen ≤ acap) (har : ar.length = acap) (har1 : ar1.length = acap)
    (hp_ref : p ∈ arenaClauseRefs ar alen)
    (hno_p : arenaClauseGarb ar p = false ∧ (arenaHdr ar p &&& 0x00800000#32) = 0#32)
    (hinv : ArenaClausesInv F_cur cv alen ar)
    (hw : WatchesInv F_cur cv alen wl ar wvec wstk)
    (hsz_eq : arenaClauseSize ar p = sz)
    (hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]?)
    (h2eq : ar1[p + 2]? = ar[p + 2]?)
    (hperm : (arenaClauseLits ar1 p).Perm (arenaClauseLits ar p)) :
    arenaClauseRefs ar1 alen = arenaClauseRefs ar alen ∧
    ArenaClausesInv F_cur cv alen ar1 ∧
    WatchesInv F_cur cv alen wl ar1 wvec wstk ∧
    ArenaPermEq alen ar ar1 ∧
    (∀ r ∈ arenaClauseRefs ar alen,
      arenaHdr ar1 r = arenaHdr ar r ∧ arenaClauseSize ar1 r = arenaClauseSize ar r) ∧
    ∀ r ∈ arenaClauseRefs ar alen, r ≠ p → ar1[r + 1]? = ar[r + 1]? := by
  have hwf : ∀ r ∈ arenaClauseRefs ar alen,
      r + 3 ≤ arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ alen := by
    intro r hr
    have hrw := hinv.refs_wf r hr
    exact ⟨by omega, hrw.2.2.2.1⟩
  have hp_wf := hinv.refs_wf p hp_ref
  have hn_p : arenaNextOff ar alen p = p + 3 + sz := by
    rw [rw_arenaNextOff_no_shrk hno_p.2 (by omega), hsz_eq]
  have hmeta : ∀ r ∈ arenaClauseRefs ar alen,
      arenaHdr ar1 r = arenaHdr ar r ∧ arenaClauseSize ar1 r = arenaClauseSize ar r ∧
      arenaNextOff ar1 alen r = arenaNextOff ar alen r ∧
      arenaClauseGarb ar1 r = arenaClauseGarb ar r := by
    intro r hr
    have hrw := hinv.refs_wf r hr
    have hr0 : ar1[r]? = ar[r]? := by
      rcases Nat.lt_trichotomy r p with hlt | rfl | hgt
      · have := rw_refs_disjoint hwf hr hp_ref hlt
        exact hout r (Or.inl (by omega))
      · exact hout r (Or.inl (by omega))
      · have := rw_refs_disjoint hwf hp_ref hr hgt
        exact hout r (Or.inr (by omega))
    have hr2 : ar1[r + 2]? = ar[r + 2]? := by
      rcases Nat.lt_trichotomy r p with hlt | rfl | hgt
      · have := rw_refs_disjoint hwf hr hp_ref hlt
        exact hout (r + 2) (Or.inl (by omega))
      · exact h2eq
      · have := rw_refs_disjoint hwf hp_ref hr hgt
        exact hout (r + 2) (Or.inr (by omega))
    have hhdr : arenaHdr ar1 r = arenaHdr ar r := by
      unfold arenaHdr; rw [hr0]
    have hszr : arenaClauseSize ar1 r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hr2]
    have hgb : arenaClauseGarb ar1 r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb; rw [hhdr]
    have hn1 : arenaNextOff ar1 alen r = arenaNextOff ar alen r := by
      unfold arenaNextOff
      have h3r : ¬ r + 3 > alen := by omega
      rw [ite_eq_right h3r, ite_eq_right h3r]
      have hdr_eq : ar1[r]?.getD 0#32 = ar[r]?.getD 0#32 := by rw [hr0]
      have sz_eq : (ar1[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by rw [hr2]
      rw [hdr_eq, sz_eq]
      have hfitr : ¬ r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen := by
        change ¬ r + 3 + arenaClauseSize ar r > alen; omega
      rw [ite_eq_right hfitr, ite_eq_right hfitr]
      split
      · next hsh =>
        rcases Nat.lt_trichotomy r p with hlt | rfl | hgt
        · have hd := rw_refs_disjoint hwf hr hp_ref hlt
          have hnxt_eq : arenaNextOff ar alen r =
              arenaSkipShrk ar alen (r + 3 + (ar[r + 2]?.getD 0#32).toNat)
                (alen - (r + 3 + (ar[r + 2]?.getD 0#32).toNat)) := by
            unfold arenaNextOff
            rw [ite_eq_right h3r, ite_eq_right hfitr, ite_eq_left hsh]
          exact rw_arenaSkipShrk_congr_le _ (by change r + 3 + arenaClauseSize ar r ≤ p; omega)
            (by omega) (hnxt_eq ▸ hd) (fun i hi => hout i (Or.inl (by omega)))
        · exact absurd hno_p.2 hsh
        · have hd := rw_refs_disjoint hwf hp_ref hr hgt
          rw [hn_p] at hd
          exact rw_arenaSkipShrk_congr_ge (lo := p + 3 + sz) _ (by omega)
            (fun i hi1 _ => hout i (Or.inr (by omega)))
      · rfl
    exact ⟨hhdr, hszr, hn1, hgb⟩
  have hrefs : arenaClauseRefs ar1 alen = arenaClauseRefs ar alen :=
    rw_arenaScanRefs_congr_aux ar ar1 alen alen 0 fun r hr => (hmeta r hr).2.2.1
  have hlits_oth : ∀ r ∈ arenaClauseRefs ar alen, r ≠ p →
      arenaClauseLits ar1 r = arenaClauseLits ar r := by
    intro r hr hne
    have hrw := hinv.refs_wf r hr
    have hszr := (hmeta r hr).2.1
    have hall : ∀ idx, r + 3 ≤ idx → idx < r + 3 + arenaClauseSize ar r →
        ar1[idx]? = ar[idx]? := by
      intro idx hi1 hi2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd := rw_refs_disjoint hwf hr hp_ref hlt
        exact hout idx (Or.inl (by omega))
      · have hd := rw_refs_disjoint hwf hp_ref hr hgt
        exact hout idx (Or.inr (by rw [hn_p] at hd; omega))
    unfold arenaClauseLits
    rw [hszr]
    have htake : (ar1.drop (r + 3)).take (arenaClauseSize ar r) =
        (ar.drop (r + 3)).take (arenaClauseSize ar r) := by
      refine List.ext_getElem (by
        have := hrw.2.2.1; have := hrw.2.2.2.1; simp [har, har1]) fun i hi1 hi2 => ?_
      simp only [List.getElem_take, List.getElem_drop]
      have hhi : i < arenaClauseSize ar r := by
        simp only [List.length_take] at hi1; omega
      have hidx := hall (r + 3 + i) (by omega) (by omega)
      have h1_lt : r + 3 + i < ar1.length := by
        have := hrw.2.2.1; have := hrw.2.2.2.1; omega
      have h0_lt : r + 3 + i < ar.length := by
        have := hrw.2.2.1; have := hrw.2.2.2.1; omega
      rw [List.getElem?_eq_getElem h1_lt, List.getElem?_eq_getElem h0_lt] at hidx
      exact Option.some.inj hidx
    rw [htake]
  have hinv1 : ArenaClausesInv F_cur cv alen ar1 :=
    { len_ok := hinv.len_ok
      refs_wf := fun r hr => by
        rw [hrefs] at hr
        obtain ⟨_, hszr, hn1, _⟩ := hmeta r hr
        rw [hszr, hn1]
        exact hinv.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [hrefs] at hr
        have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
          rw [← (hmeta r hr).1]; exact hsh
        have hszr := (hmeta r hr).2.1
        rcases Nat.lt_trichotomy r p with hlt | rfl | hgt
        · have hrw := hinv.refs_wf r hr
          have hd := rw_refs_disjoint hwf hr hp_ref hlt
          have hnxt_eq : arenaNextOff ar alen r =
              arenaSkipShrk ar alen (r + 3 + arenaClauseSize ar r)
                (alen - (r + 3 + arenaClauseSize ar r)) := by
            unfold arenaNextOff
            dsimp only
            have h3r : ¬ r + 3 > alen := by omega
            have hfitr : ¬ r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen := by
              change ¬ r + 3 + arenaClauseSize ar r > alen; omega
            rw [ite_eq_right h3r, ite_eq_right hfitr]
            change (if (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 then
              arenaSkipShrk ar alen (r + 3 + arenaClauseSize ar r)
                (alen - (r + 3 + arenaClauseSize ar r))
              else r + 3 + arenaClauseSize ar r) = _
            rw [ite_eq_left hsh0]
          have hq_lt : r + 3 + arenaClauseSize ar r < alen := by
            obtain ⟨t, ht1, ht2, _⟩ := hinv.shrk_term r hr hsh0; omega
          obtain ⟨t, ht1, ht2, htv⟩ := rw_arenaSkipShrk_exists_lt _ (by omega) hq_lt (by omega)
            (by omega) (hnxt_eq ▸ hd) (hinv.shrk_term r hr hsh0)
          exact ⟨t, by rw [hszr]; exact ht1, by omega,
            (hout t (Or.inl (by omega))).trans htv⟩
        · exact absurd hno_p.2 hsh0
        · have hd := rw_refs_disjoint hwf hp_ref hr hgt
          rw [hn_p] at hd
          obtain ⟨t, ht1, ht2, htv⟩ := hinv.shrk_term r hr hsh0
          exact ⟨t, by rw [hszr]; exact ht1, ht2, (hout t (Or.inr (by omega))).trans htv⟩
      lits_lt := fun r hr hng l hl => by
        rw [hrefs] at hr
        have hng0 : arenaClauseGarb ar r = false := by
          unfold arenaClauseGarb; rw [← (hmeta r hr).1]; exact hng
        by_cases hrp : r = p
        · subst hrp
          exact hinv.lits_lt r hr hng0 l (hperm.mem_iff.mp hl)
        · rw [hlits_oth r hr hrp] at hl
          exact hinv.lits_lt r hr hng0 l hl
      entails := fun r hr hng => by
        rw [hrefs] at hr
        have hng0 : arenaClauseGarb ar r = false := by
          unfold arenaClauseGarb; rw [← (hmeta r hr).1]; exact hng
        by_cases hrp : r = p
        · subst hrp
          exact entails_of_mem_or_false (hinv.entails r hr hng0) fun l hl =>
            Or.inl (hperm.mem_iff.mpr hl)
        · rw [hlits_oth r hr hrp]
          exact hinv.entails r hr hng0 }
  have hw1 : WatchesInv F_cur cv alen wl ar1 wvec wstk :=
    { layout := hw.layout
      slices := fun l hl => rw_watchSliceOk_congr_refs hrefs (hw.slices l hl) }
  have hperm_eq : ArenaPermEq alen ar ar1 := by
    refine ⟨hrefs, fun r hr => ?_⟩
    obtain ⟨_, hszr, _, hgb⟩ := hmeta r hr
    refine ⟨hszr, hgb, ?_⟩
    by_cases hrp : r = p
    · subst hrp; exact hperm
    · rw [hlits_oth r hr hrp]
  refine ⟨hrefs, hinv1, hw1, hperm_eq, fun r hr => ?_, fun r hr hrp => ?_⟩
  · obtain ⟨hh, hs, _, _⟩ := hmeta r hr
    exact ⟨hh, hs⟩
  · rcases Nat.lt_or_gt_of_ne hrp with hlt | hgt
    · have := rw_refs_disjoint hwf hr hp_ref hlt
      exact hout (r + 1) (Or.inl (by omega))
    · have := rw_refs_disjoint hwf hp_ref hr hgt
      exact hout (r + 1) (Or.inr (by rw [hn_p] at this; omega))

public theorem rw_pushWatch_preserves_watchesInv {F_cur : List (List Nat)}
    {cv alen wl wl' : Nat} {ar wvec wstk wvec' wstk' : List (BitVec 32)}
    {lit w0 cr : BitVec 32} {ok : Bool}
    (hw : WatchesInv F_cur cv alen wl ar wvec wstk)
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hw0 : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cr.toNat < 0x80000000)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs ar alen)
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * cv ∧ (2 = 1 ∨ 2 = 2) ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
      (2 = 2 → wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cr))
    (hfail : ok = false → lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) :
    WatchesInv F_cur cv alen wl' ar wvec' wstk' := by
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hws⟩ := hfail rfl hl
      rw [hsz]
      exact rw_watchSliceOk_relocate hws (hw.slices lit.toNat hl)
    | true =>
      obtain ⟨_, _, hsz, hws, hw0_at, hcr_at⟩ := hok rfl
      have hbase := rw_watchSliceOk_relocate hws (hw.slices lit.toNat hl)
      rw [hsz]
      exact rw_watchSliceOk_append_large hbase hw0_at (hcr_at rfl) hw0 hcr_lt hcr_ref
  · obtain ⟨hsz, hws⟩ := hoth l hl hll
    rw [hsz]
    exact rw_watchSliceOk_relocate hws (hw.slices l hl)

private theorem arenaScanRefs_mem_next_aux {ar : List (BitVec 32)} {alen r : Nat} :
    ∀ fuel pos,
      3 * (alen - fuel) ≤ pos →
      (∀ x ∈ arenaScanRefs ar alen pos fuel, x + 3 ≤ arenaNextOff ar alen x) →
      r ∈ arenaScanRefs ar alen pos fuel →
      arenaNextOff ar alen r < alen →
      arenaNextOff ar alen r + 3 ≤ alen →
      arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel
  | 0, _, _, _, hr, _, _ => by simp [arenaScanRefs] at hr
  | fuel + 1, pos, hprog, hstep, hr, hlt, hn3 => by
    unfold arenaScanRefs at hr ⊢
    split at hr
    · next h3 =>
      rw [ite_eq_left h3]
      have hpos_step := hstep pos (by
        unfold arenaScanRefs; rw [ite_eq_left h3]; exact List.mem_cons_self)
      have htl_step : ∀ x ∈ arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel,
          x + 3 ≤ arenaNextOff ar alen x :=
        fun x hx => hstep x (by
          unfold arenaScanRefs; rw [ite_eq_left h3]; exact List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hr with rfl | hr'
      · apply List.mem_cons_of_mem
        cases fuel with
        | zero => omega
        | succ f' =>
          unfold arenaScanRefs
          rw [ite_eq_left hn3]
          exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        exact arenaScanRefs_mem_next_aux fuel (arenaNextOff ar alen pos) (by omega) htl_step hr'
          hlt hn3
    · simp at hr

public theorem rw_next_ref_mem {F_cur : List (List Nat)} {cv alen p sz : Nat}
    {ar : List (BitVec 32)}
    (hinv : ArenaClausesInv F_cur cv alen ar)
    (hno : (arenaHdr ar p &&& 0x00800000#32) = 0#32)
    (hp : p ∈ arenaClauseRefs ar alen) (hsz : arenaClauseSize ar p = sz)
    (hlt : p + 3 + sz < alen) :
    p + 3 + sz ∈ arenaClauseRefs ar alen := by
  have hrw := hinv.refs_wf p hp
  have hnext : arenaNextOff ar alen p = p + 3 + sz := by
    rw [rw_arenaNextOff_no_shrk (alen := alen) hno (by
      have := hrw.2.2.1; have := hrw.2.2.2.1; omega), hsz]
  have hn3 : arenaNextOff ar alen p + 3 ≤ alen := by
    rcases hrw.2.2.2.2 with heq | hle
    · rw [hnext] at heq; omega
    · exact hle
  rw [← hnext]
  exact arenaScanRefs_mem_next_aux alen 0 (by omega)
    (fun x hx => by have := hinv.refs_wf x hx; omega) hp (by rw [hnext]; exact hlt) hn3

public theorem rw_zero_mem_refs {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv alen ar) (hpos : 0 < alen) :
    0 ∈ arenaClauseRefs ar alen := by
  have h3 : 3 ≤ alen := by rcases hinv.len_ok with h0 | h3 <;> omega
  cases alen with
  | zero => omega
  | succ n =>
    unfold arenaClauseRefs arenaScanRefs
    rw [ite_eq_left h3]
    exact List.mem_cons_self

/-! ## 5. Wave D BCP (`ArenaVarsNodup`, `arenaLargeSrchOk`, `DenseWatchLargeOk`) -/

public theorem rw_arenaVarsNodup_of_perm {alen : Nat} {ar0 ar : List (BitVec 32)}
    (hnd : ArenaVarsNodup alen ar0) (hperm : ArenaPermEq alen ar0 ar) :
    ArenaVarsNodup alen ar := by
  intro r hr hng
  have hr0 : r ∈ arenaClauseRefs ar0 alen := hperm.1 ▸ hr
  have hm := hperm.2 r hr0
  exact (hm.2.2.map _).nodup_iff.mpr (hnd r hr0 (hm.2.1 ▸ hng))

public theorem rw_arenaLargeSrchOk_reloc {alen : Nat} {ar ar1 : List (BitVec 32)}
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hrefs : arenaClauseRefs ar1 alen = arenaClauseRefs ar alen)
    (hhdr : ∀ r ∈ arenaClauseRefs ar alen, arenaHdr ar1 r = arenaHdr ar r)
    (hsz : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseSize ar1 r = arenaClauseSize ar r)
    (h1 : ∀ r ∈ arenaClauseRefs ar alen,
      ((ar1[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      ar1[r + 1]? = ar[r + 1]? ∨
        (2 ≤ (ar1[r + 1]?.getD 0#32).toNat ∧
          (ar1[r + 1]?.getD 0#32).toNat < arenaClauseSize ar1 r)) :
    Arena.arenaLargeSrchOk (arenaClauseRefs ar1 alen) ar1 := by
  intro r hr hng
  rw [hrefs] at hr
  have hhdr_r := hhdr r hr
  have hsz_r := hsz r hr
  have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    unfold arenaHdr at hhdr_r; simpa [← hhdr_r] using hng
  have hs2 : (ar1[r + 2]?.getD 0#32).toNat = arenaClauseSize ar1 r := rfl
  rcases h1 r hr hng with heq | hok
  · obtain ⟨hle, hlt⟩ := hsrch r hr hng0
    have hs2' : (ar1[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by
      simpa [arenaClauseSize] using hsz_r
    simpa [heq, hs2'] using And.intro hle hlt
  · simpa [hs2] using hok

public theorem rw_wlp_append_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cr : BitVec 32}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) (hw0 : wstk'[p' + rem]? = some w0)
    (hcr : wstk'[p' + rem + 1]? = some cr) (hfl : (w0 &&& 0x80000000#32) = 0#32) :
    Arena.arenaWatchLargePairs wstk' p' (rem + 2) =
      Arena.arenaWatchLargePairs wstk p rem ++ [(w0, cr)] := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; simp [Arena.arenaWatchLargePairs, hw0, hcr, hfl]
  | @bin p rem' w hp hf _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp; simp only [Nat.add_zero] at h0
    rw [show rem' + 1 + 2 = (rem' + 2) + 1 by omega,
      fb_wlp_step (w := wstk') (p := p') (r := rem' + 2),
      fb_wlp_step (w := wstk) (p := p) (r := rem')]
    simp only [h0, hp, Option.getD_some, hf, ↓reduceIte]
    exact ih (p' := p' + 1) (fun j hj => by
      rw [Nat.add_assoc p', Nat.add_assoc p]; exact hw (1 + j) (by omega))
      (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega])
      (by rwa [show p' + 1 + rem' + 1 = p' + (rem' + 1) + 1 by omega])
  | @large p rem' w cr' hp1 hp2 hfl2 _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp1; simp only [Nat.add_zero] at h0
    have h1 : wstk'[p' + 1]? = some cr' := (hw 1 (by omega)).trans hp2
    rw [show rem' + 2 + 2 = (rem' + 3) + 1 by omega,
      fb_wlp_step (w := wstk') (p := p') (r := rem' + 3),
      show rem' + 2 = (rem' + 1) + 1 by omega,
      fb_wlp_step (w := wstk) (p := p) (r := rem' + 1)]
    simp only [h0, h1, hp1, hp2, Option.getD_some, hfl2, ↓reduceIte, List.cons_append,
      List.cons.injEq, true_and]
    exact ih (p' := p' + 2) (fun j hj => by
      rw [Nat.add_assoc p', Nat.add_assoc p]; exact hw (2 + j) (by omega))
      (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])
      (by rwa [show p' + 2 + rem' + 1 = p' + (rem' + 2) + 1 by omega])

public theorem rw_watchLargePairsOk_ar_prefix {F_cur : List (List Nat)}
    {cv alen : Nat} {oom : BitVec 64} {ar ar1 wvec wstk : List (BitVec 32)} {p sz : Nat}
    (hp_ref : p ∈ arenaClauseRefs ar alen) (hinv : ArenaClausesInv F_cur cv alen ar)
    (hrefs : arenaClauseRefs ar1 alen = arenaClauseRefs ar alen)
    (hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]?)
    (hlt : ∀ l < 2 * cv, ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l)
      (watchSize wvec l), pr.2.toNat < p)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar1 alen) ar1 oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro l hl
  rw [hrefs]
  refine ⟨(hwok l hl).1, fun pr hp => ?_⟩
  obtain ⟨h1, hr, hmatch⟩ := (hwok l hl).2 pr hp
  have hpr_lt : pr.2.toNat < p := hlt l hl pr hp
  have hrw := hinv.refs_wf pr.2.toNat hr
  have hwf : ∀ r ∈ arenaClauseRefs ar alen,
      r + 3 ≤ arenaNextOff ar alen r ∧ arenaNextOff ar alen r ≤ alen :=
    fun r h => ⟨by have := (hinv.refs_wf r h).2.2.1; omega, (hinv.refs_wf r h).2.2.2.1⟩
  have hd := rw_refs_disjoint hwf hr hp_ref hpr_lt
  have hc3 := hrw.2.1
  have hsz_le := hrw.2.2.1
  have heq0 : ar1[pr.2.toNat]? = ar[pr.2.toNat]? := hout _ (Or.inl (by omega))
  have heq3 : ar1[pr.2.toNat + 3]? = ar[pr.2.toNat + 3]? := hout _ (Or.inl (by omega))
  have heq4 : ar1[pr.2.toNat + 4]? = ar[pr.2.toNat + 4]? := hout _ (Or.inl (by omega))
  exact ⟨h1, hr, fun ho hng => by
    simpa [heq0, heq3, heq4] using hmatch ho (by simpa [heq0] using hng)⟩

public theorem rw_clause_first_two_lits {F_cur : List (List Nat)} {cv alen acap p sz : Nat}
    {ar : List (BitVec 32)}
    (hnd : ArenaVarsNodup alen ar) (hinv : ArenaClausesInv F_cur cv alen ar)
    (hp_ref : p ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar p = false)
    (hal_le : alen ≤ acap) (har : ar.length = acap) (hsz : arenaClauseSize ar p = sz)
    (h3 : 3 ≤ sz) (hfit : p + 3 + sz ≤ alen) :
    let l0 := ar[p + 3]'(by omega)
    let l1 := ar[p + 4]'(by omega)
    l0.toNat < 2 * cv ∧ l1.toNat < 2 * cv ∧ l0.toNat ≠ l1.toNat := by
  intro l0 l1
  let lits := arenaClauseLits ar p
  have hlits_eq : lits = ((ar.drop (p + 3)).take sz).map BitVec.toNat := by
    simp [lits, arenaClauseLits, hsz]
  have hlen : lits.length = sz := by rw [hlits_eq]; simp; omega
  have h0_at : lits[0]'(by omega) = l0.toNat := by
    simp only [hlits_eq, List.getElem_map, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rfl
  have h1_at : lits[1]'(by omega) = l1.toNat := by
    simp only [hlits_eq, List.getElem_map, List.getElem_take, List.getElem_drop]
    rfl
  have h0_lt := hinv.lits_lt p hp_ref hng l0.toNat (h0_at ▸ List.getElem_mem _)
  have h1_lt := hinv.lits_lt p hp_ref hng l1.toNat (h1_at ▸ List.getElem_mem _)
  have hnodup := hnd p hp_ref hng
  have hne_div : l0.toNat / 2 ≠ l1.toNat / 2 := by
    have h01 := List.pairwise_iff_getElem.mp hnodup 0 1
      (by change 0 < (lits.map (· / 2)).length; rw [List.length_map, hlen]; omega)
      (by change 1 < (lits.map (· / 2)).length; rw [List.length_map, hlen]; omega) (by omega)
    rw [List.getElem_map, List.getElem_map] at h01
    intro heq; apply h01
    change lits[0]'(by omega) / 2 = lits[1]'(by omega) / 2
    rw [h0_at, h1_at, heq]
  exact ⟨h0_lt, h1_lt, by omega⟩

public theorem rw_pushWatch_preserves_watchLargePairsOk {F_cur : List (List Nat)}
    {cv alen wl : Nat} {oom : BitVec 64}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit w0 cr : BitVec 32} {ok : Bool}
    (hw : WatchesInv F_cur cv alen wl ar wvec wstk)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hw0 : (w0 &&& 0x80000000#32) = 0#32) (hw0_lt : w0.toNat < 2 * cv)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs ar alen)
    (hlit_mem : (ar[cr.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (ar[cr.toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hfresh : ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec lit.toNat)
        (watchSize wvec lit.toNat), pr.2.toNat ≠ cr.toNat)
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok : ok = true →
      lit.toNat < 2 * cv ∧ (2 = 1 ∨ 2 = 2) ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
      (2 = 2 → wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cr))
    (hfail : ok = false → lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) :
    (ok = true → ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
      (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) ∧
    (ok = false → ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar 1#64 cv l
      (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) := by
  constructor
  · intro ht l hl
    by_cases hll : l = lit.toNat
    · subst hll
      obtain ⟨_, _, hsz, hws, hw0_at, hcr_at⟩ := hok ht
      rw [hsz, rw_wlp_append_large hws (hw.slices lit.toNat hl) hw0_at (hcr_at rfl) hw0]
      refine ⟨?_, fun pr hp => ?_⟩
      · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        refine ⟨(hwok lit.toNat hl).1, by simp, fun x hx y hy heq => ?_⟩
        simp only [List.mem_map, List.mem_singleton] at hx hy
        rcases hx with ⟨pr0, hpr0, rfl⟩
        exact hfresh pr0 hpr0 (by simpa [hy] using heq)
      · rcases List.mem_append.mp hp with hm | hm
        · exact (hwok lit.toNat hl).2 pr hm
        · simp only [List.mem_singleton] at hm
          subst hm
          exact ⟨hw0_lt, hcr_ref, fun _ _ => hlit_mem⟩
    · obtain ⟨hsz, hws⟩ := hoth l hl hll
      rw [hsz, fb_wlp_congr hws]
      exact hwok l hl
  · intro hf l hl
    by_cases hll : l = lit.toNat
    · subst hll
      obtain ⟨hsz, hws⟩ := hfail hf hl
      rw [hsz, fb_wlp_congr hws]
      exact ⟨(hwok lit.toNat hl).1, fun pr hp =>
        have hm := (hwok lit.toNat hl).2 pr hp
        ⟨hm.1, hm.2.1, fun ho => absurd ho (by decide)⟩⟩
    · obtain ⟨hsz, hws⟩ := hoth l hl hll
      rw [hsz, fb_wlp_congr hws]
      exact ⟨(hwok l hl).1, fun pr hp =>
        have hm := (hwok l hl).2 pr hp
        ⟨hm.1, hm.2.1, fun ho => absurd ho (by decide)⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
