/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_unwatch_large
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_unwatch_large` (`Proofs.Watch.kissat_unwatch_large`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private def UnwatchQInv (cv wlen : Nat) (dm : BitVec 64) (wvec wstk : List (BitVec 32))
    (lit cref : BitVec 32) (off sz : Nat) (m0 : Mem 64) (q : BitVec 64) (m : Mem 64) : Prop :=
  m = m0 ∧ off ≤ q.toNat ∧ q.toNat ≤ off + sz ∧
  (q.toNat < off + sz →
    q.toNat + 2 ≤ off + sz ∧
    ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
      (∃ w0 w1 : BitVec 32,
        wstk[q.toNat]? = some w0 ∧ wstk[q.toNat + 1]? = some w1 ∧
        (w0 &&& 0x80000000#32) = 0#32 ∧ (w1 &&& 0x80000000#32) = 0#32) ∧
      (dm = 0#64 → alen < 2 ^ 30 → lit.toNat < 2 * cv →
        WatchBoundary wstk off sz q.toNat)) ∧
  ((cref &&& 0x40000000#32) = 0#32 → dm = 0#64 → lit.toNat < 2 * cv →
    (q.toNat < off + sz → wstk[q.toNat + 1]? = some cref) ∧
    (q.toNat = off + sz → ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk off sz, pr.2 ≠ cref))

private def UnwatchShiftInv (wstk0 : List (BitVec 32)) (off sz q0 : Nat)
    (q p : BitVec 64) (wstk : List (BitVec 32)) : Prop :=
  off ≤ q0 ∧ q0 ≤ q.toNat ∧ p.toNat = q.toNat + 2 ∧ p.toNat ≤ off + sz ∧
  wstk.length = wstk0.length ∧
  (∀ idx, idx < q0 → wstk[idx]? = wstk0[idx]?) ∧
  (∀ idx, q0 ≤ idx → idx < q.toNat → wstk[idx]? = wstk0[idx + 2]?) ∧
  (∀ idx, p.toNat ≤ idx → idx < wstk0.length → wstk[idx]? = wstk0[idx]?)

private theorem unwatchShiftInv_init_bv (wstk0 : List (BitVec 32)) {off sz : Nat} {q0 : BitVec 64}
    (hq0 : off ≤ q0.toNat) (hq2 : q0.toNat + 2 ≤ off + sz) (hsz : off + sz ≤ wstk0.length)
    (hwc : wstk0.length < 2 ^ 64) :
    UnwatchShiftInv wstk0 off sz q0.toNat q0 (q0 + 2#64) wstk0 := by
  have hp_b : (q0 + 2#64).toNat = q0.toNat + 2 := by bv_omega
  exact ⟨hq0, Nat.le_refl _, hp_b, by omega, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega,
    fun _ _ _ => rfl⟩

private theorem unwatchShiftInv_step1 {wstk0 wstk : List (BitVec 32)} {off sz q0 : Nat}
    {q p : BitVec 64} (hinv : UnwatchShiftInv wstk0 off sz q0 q p wstk)
    (hlt : p.toNat < off + sz) (hsz : off + sz ≤ wstk0.length) (hwc : wstk0.length < 2 ^ 32) :
    UnwatchShiftInv wstk0 off sz q0 (q + 1#64) (p + 1#64)
      (wstk.set q.toNat (wstk[p.toNat]'(by have := hinv.2.2.2.2.1; omega))) := by
  rcases hinv with ⟨h0, h1, h2, h3, hlen, hpre, hsh, hpost⟩
  have hq1 : (q + 1#64).toNat = q.toNat + 1 := by bv_omega
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
  have hql : q.toNat < wstk.length := by omega
  have hpl : p.toNat < wstk.length := by omega
  have hwp : wstk[p.toNat]? = wstk0[p.toNat]? := hpost p.toNat (Nat.le_refl _) (by omega)
  refine ⟨h0, by omega, by omega, by omega, by simp [hlen],
    fun idx hi => by rw [List.getElem?_set_ne (by omega), hpre idx hi],
    fun idx hi1 hi2 => by
      by_cases heq : idx = q.toNat
      · subst heq
        rw [List.getElem?_set_self hql, ← List.getElem?_eq_getElem hpl, hwp,
          show q.toNat + 2 = p.toNat by omega]
      · rw [List.getElem?_set_ne (Ne.symm heq), hsh idx hi1 (by omega)],
    fun idx hi1 hi2 => by rw [List.getElem?_set_ne (by omega), hpost idx (by omega) hi2]⟩

private theorem unwatchShiftInv_step2 {wstk0 wstk : List (BitVec 32)} {off sz q0 : Nat}
    {q p : BitVec 64} (hinv : UnwatchShiftInv wstk0 off sz q0 q p wstk)
    (hlt : p.toNat + 2 ≤ off + sz) (hsz : off + sz ≤ wstk0.length) (hwc : wstk0.length < 2 ^ 32) :
    let hpl0 : p.toNat < wstk.length := by have := hinv.2.2.2.2.1; omega
    let hpl1 : p.toNat + 1 < wstk.length := by have := hinv.2.2.2.2.1; omega
    let v0 := u32PairToU64 (wstk[p.toNat]'hpl0) (wstk[p.toNat + 1]'hpl1)
    UnwatchShiftInv wstk0 off sz q0 (q + 2#64) (p + 2#64)
      ((wstk.set q.toNat (u64ToU32Lo v0)).set (q.toNat + 1) (u64ToU32Hi v0)) := by
  intro hpl0 hpl1 v0
  rcases hinv with ⟨h0, h1, h2, h3, hlen, hpre, hsh, hpost⟩
  have hq2 : (q + 2#64).toNat = q.toNat + 2 := by bv_omega
  have hp2 : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
  have hlo_eq : u64ToU32Lo v0 = wstk[p.toNat]'hpl0 := u64ToU32Lo_u32PairToU64 _ _
  have hhi_eq : u64ToU32Hi v0 = wstk[p.toNat + 1]'hpl1 := u64ToU32Hi_u32PairToU64 _ _
  have hw0 : wstk[p.toNat]? = wstk0[p.toNat]? := hpost p.toNat (Nat.le_refl _) (by omega)
  have hw1 : wstk[p.toNat + 1]? = wstk0[p.toNat + 1]? := hpost (p.toNat + 1) (by omega) (by omega)
  refine ⟨h0, by omega, by omega, by omega, by simp [hlen],
    fun idx hi => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hpre idx hi],
    fun idx hi1 hi2 => by
      by_cases he0 : idx = q.toNat
      · subst he0
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
          hlo_eq, ← List.getElem?_eq_getElem hpl0, hw0, show q.toNat + 2 = p.toNat by omega]
      · by_cases he1 : idx = q.toNat + 1
        · subst he1
          rw [List.getElem?_set_self (by simp [hlen]; omega),
            hhi_eq, ← List.getElem?_eq_getElem hpl1, hw1,
            show q.toNat + 1 + 2 = p.toNat + 1 by omega]
        · rw [List.getElem?_set_ne (Ne.symm he1), List.getElem?_set_ne (Ne.symm he0),
            hsh idx hi1 (by omega)],
    fun idx hi1 hi2 => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        hpost idx (by omega) hi2]⟩

private theorem unwatchShiftInv_step4 {wstk0 wstk : List (BitVec 32)} {off sz q0 : Nat}
    {q p : BitVec 64} (hinv : UnwatchShiftInv wstk0 off sz q0 q p wstk)
    (hlt : p.toNat + 4 ≤ off + sz) (hsz : off + sz ≤ wstk0.length) (hwc : wstk0.length < 2 ^ 32) :
    let hpl0 : p.toNat < wstk.length := by have := hinv.2.2.2.2.1; omega
    let hpl1 : p.toNat + 1 < wstk.length := by have := hinv.2.2.2.2.1; omega
    let hpl2 : p.toNat + 2 < wstk.length := by have := hinv.2.2.2.2.1; omega
    let hpl3 : p.toNat + 3 < wstk.length := by have := hinv.2.2.2.2.1; omega
    let v0 := u32PairToU64 (wstk[p.toNat]'hpl0) (wstk[p.toNat + 1]'hpl1)
    let v1 := u32PairToU64 (wstk[p.toNat + 2]'hpl2) (wstk[p.toNat + 3]'hpl3)
    UnwatchShiftInv wstk0 off sz q0 (q + 4#64) (p + 4#64)
      ((((wstk.set q.toNat (u64ToU32Lo v0)).set (q.toNat + 1) (u64ToU32Hi v0)).set
        (q.toNat + 2) (u64ToU32Lo v1)).set (q.toNat + 3) (u64ToU32Hi v1)) := by
  intro hpl0 hpl1 hpl2 hpl3 v0 v1
  have h1 := unwatchShiftInv_step2 hinv (by omega) hsz hwc
  have hlen := hinv.2.2.2.2.1
  have hqp : p.toNat = q.toNat + 2 := hinv.2.2.1
  let wstk1 := (wstk.set q.toNat (u64ToU32Lo v0)).set (q.toNat + 1) (u64ToU32Hi v0)
  have h2 := unwatchShiftInv_step2 (wstk := wstk1) h1 (by
    have hp2 : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
    omega) hsz hwc
  have hq2 : (q + 2#64).toNat = q.toNat + 2 := by bv_omega
  have hp2 : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
  have hq4 : (q + 2#64) + 2#64 = q + 4#64 := by bv_omega
  have hp4 : (p + 2#64) + 2#64 = p + 4#64 := by bv_omega
  have hw_s2 : wstk1[p.toNat + 2]'(by simp [wstk1, hlen]; omega) =
      wstk[p.toNat + 2]'hpl2 := by
    simp only [wstk1, List.getElem_set_ne (by omega : q.toNat + 1 ≠ p.toNat + 2),
      List.getElem_set_ne (by omega : q.toNat ≠ p.toNat + 2)]
  have hw_s3 : wstk1[p.toNat + 2 + 1]'(by simp [wstk1, hlen]; omega) =
      wstk[p.toNat + 3]'hpl3 := by
    simp only [wstk1, List.getElem_set_ne (by omega : q.toNat + 1 ≠ p.toNat + 2 + 1),
      List.getElem_set_ne (by omega : q.toNat ≠ p.toNat + 2 + 1)]
  simp only [hq2, hp2, hq4, hp4] at h2
  simp only [hw_s2, hw_s3] at h2
  dsimp only [wstk1, v0, v1] at h2 ⊢
  simp only [u64ToU32Lo_u32PairToU64, u64ToU32Hi_u32PairToU64, Nat.add_assoc,
    show 2 + 1 = 3 from rfl] at h2 ⊢
  exact h2

private theorem unwatchLarge_noop {hp : BitVec 64} {lit cref : BitVec 32} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post []} {m : Mem 64}
    (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hnoop_cr : lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
      h.dense_mode = 0#64 → ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      alen < 2 ^ 30 →
      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
      ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
        (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
        (watchSize vs.watch_vec lit.toNat), pr.2 ≠ cref)
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk) ⋆ R) m)
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      let h' := h.set_wusable wu'
      let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk') →
      (h.dense_mode = 0#64 →
        ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ∀ l < 2 * h.cur_vars.toNat,
            (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
              (watchSize wvec' l)).Sublist
              (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                (watchSize vs.watch_vec l))) →
      (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
        h.dense_mode = 0#64 →
        ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
          ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
            (watchSize wvec' lit.toNat), pr.2 ≠ cref) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
      Q () m') :
    Q () m := by
  have hwv_len : vs.watch_vec.length = expectedArrLen h .watch_vec :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = expectedArrLen h .watch_stk :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  have hcfg : h.CfgEq (h.set_wusable h.wusable) := rfl
  have hself : h.set_wusable h.wusable = h := rfl
  refine hQ vs.watch_vec vs.watch_stk h.wusable m
    (wt_arrLensOk_set (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
      (by rw [expectedArrLen_congr_hdr hcfg .watch_vec]; exact hwv_len))
      (by rw [expectedArrLen_congr_hdr hcfg .watch_stk]; exact hws_len))
    hlay (fun _ _ _ hmw => hmw) (fun _ _ _ _ _ _ _ _ => .refl _) hnoop_cr ?_
  rw [wt_arrSet_watchBaseArrs, hself]
  exact hm

private theorem unwatchLarge_scan_occ_hit {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {off sz : Nat} {m : Mem 64}
    {pf : BitVec 64} {lit cref : BitVec 32}
    (hfast : (cref &&& 0x40000000#32) ≠ 0#32)
    (hpf_ge : off + 1 ≤ pf.toNat) (hpf_lt : pf.toNat < off + sz) (hsz_le : off + sz ≤ wstk.length)
    (hoff_eq : off = watchOff wvec lit.toNat) (hsz_eq : sz = watchSize wvec lit.toNat)
    (hw0 : ((wstk[pf.toNat - 1]'(by omega)) &&& 0xC0000000#32) = 0x40000000#32)
    (hw1 : wstk[pf.toNat]'(by omega) = (cref &&& 0x3FFFFFFF#32)) :
    UnwatchQInv cv wlen dm wvec wstk lit cref off sz m (pf - 1#64) m := by
  have hpf1 : (pf - 1#64).toNat = pf.toNat - 1 := by bv_omega
  have hw0_at : wstk[(pf - 1#64).toNat]? = some (wstk[pf.toNat - 1]'(by omega)) := by
    rw [hpf1, List.getElem?_eq_getElem (by omega)]
  refine ⟨rfl, by omega, by omega, fun _ => ⟨by omega, fun F_cur alen ar hmw => ⟨?_, ?_⟩⟩,
    fun hcr => absurd hcr hfast⟩
  · refine ⟨wstk[pf.toNat - 1]'(by omega), cref &&& 0x3FFFFFFF#32, hw0_at, ?_,
      wt_bv32_and_8000_of_4000 hw0, wt_bv32_and_3fff_nonbin cref⟩
    rw [hpf1, show pf.toNat - 1 + 1 = pf.toNat by omega, List.getElem?_eq_getElem (by omega), hw1]
  · intro hdm hal_lt hlit_lt
    simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
    subst hoff_eq hsz_eq
    exact watchSliceOk_boundary_of_bit30 (arenaClauseRefs_lt_of_lt hal_lt)
      (hmw.slices lit.toNat hlit_lt) (by omega) (by omega) hw0_at hw0

private theorem unwatchLarge_scan_bwd_hit {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {off sz : Nat} {m : Mem 64}
    {pb : BitVec 64} {lit cref : BitVec 32}
    (hpb_ge : off + 2 ≤ pb.toNat) (hpb_le : pb.toNat ≤ off + sz) (hsz_le : off + sz ≤ wstk.length)
    (hcref_nb : (cref &&& 0x80000000#32) = 0#32)
    (hw1 : wstk[pb.toNat - 1]'(by omega) = cref)
    (hbd : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat) :
    UnwatchQInv cv wlen dm wvec wstk lit cref off sz m (pb - 2#64) m := by
  have hpb2 : (pb - 2#64).toNat = pb.toNat - 2 := by bv_omega
  have hq1 : wstk[(pb - 2#64).toNat + 1]? = some cref := by
    rw [hpb2, show pb.toNat - 2 + 1 = pb.toNat - 1 by omega,
      List.getElem?_eq_getElem (by omega), hw1]
  refine ⟨rfl, by omega, by omega, fun _ => ⟨by omega, fun F_cur alen ar hmw => ?_⟩,
    fun _ _ _ => ⟨fun _ => hq1, fun h => by omega⟩⟩
  rcases watchBoundary_prev (hbd F_cur alen ar hmw) (by omega) with
    ⟨w0, hw0, hbin, _⟩ | ⟨w0, cr, _, hw0, hw1', h0nb, hlt, hr'⟩
  · rw [List.getElem?_eq_getElem (by omega), hw1] at hw0; cases hw0
    exact absurd hcref_nb hbin
  · exact ⟨⟨w0, cr, by rwa [hpb2], by rwa [hpb2, show pb.toNat - 2 + 1 = pb.toNat - 1 by omega],
      h0nb, wt_bv32_and_8000_of_lt hlt⟩, fun _ _ _ => by rwa [hpb2]⟩

private theorem unwatchLarge_bwd_step_pairs {wstk : List (BitVec 32)} {off sz p : Nat}
    {cref : BitVec 32} (hp2 : off + 2 ≤ p) (hp_le : p ≤ off + sz)
    (hwidx : p - 1 < wstk.length) (hne : wstk[p - 1]'hwidx ≠ cref)
    (hbd : WatchBoundary wstk off sz p)
    (hpost : ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk p (off + sz - p), pr.2 ≠ cref) :
    ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk (p - 2 + ((wstk[p - 1]'hwidx) >>> 31#32).toNat)
      (off + sz - (p - 2 + ((wstk[p - 1]'hwidx) >>> 31#32).toNat)), pr.2 ≠ cref := by
  rcases watchBoundary_prev hbd (by omega) with
    ⟨w0, hw0, hbin, _⟩ | ⟨w0, cref', _, hw0, hw1, hlg, hlt', _⟩
  · have hweq : w0 = wstk[p - 1]'hwidx := by
      have hs := List.getElem?_eq_getElem hwidx; rw [hw0] at hs; cases hs; rfl
    rw [wt_bv32_ushr31_of_bin (hweq ▸ hbin), show (1#32 : BitVec 32).toNat = 1 from rfl,
      show p - 2 + 1 = p - 1 by omega, show off + sz - (p - 1) = (off + sz - p) + 1 by omega,
      arenaWatchLargePairs_succ]
    simp [hw0, hbin]; simpa [show p - 1 + 1 = p by omega] using hpost
  · have hweq : cref' = wstk[p - 1]'hwidx := by
      have hs := List.getElem?_eq_getElem hwidx; rw [hw1] at hs; cases hs; rfl
    rw [wt_bv32_ushr31_of_nonbin (hweq ▸ wt_bv32_and_8000_of_lt hlt'),
      show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero,
      show off + sz - (p - 2) = (off + sz - p + 1) + 1 by omega, arenaWatchLargePairs_succ]
    simp only [show p - 2 + 1 = p - 1 by omega, hw0, Option.getD_some, hlg, ↓reduceIte, hw1,
      List.mem_cons]
    rintro pr (rfl | hm)
    · exact hweq ▸ hne
    · exact hpost pr (by simpa [show p - 2 + 2 = p by omega,
        show off + sz - p + 1 - 1 = off + sz - p by omega] using hm)

private theorem unwatchLarge_end_pairs {wstk : List (BitVec 32)} {off sz p : Nat}
    {cref : BitVec 32} (hp_ge : off ≤ p) (hlt : ¬ off + 2 ≤ p)
    (hbd : WatchBoundary wstk off sz p)
    (hpost : ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk p (off + sz - p), pr.2 ≠ cref) :
    ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk off sz, pr.2 ≠ cref := by
  have hble := watchBoundary_le hbd
  by_cases hp0 : p = off
  · subst hp0; simpa using hpost
  · rcases watchBoundary_prev hbd (by omega) with ⟨w0, hw0, hbin, hbd'⟩ | _
    · have := watchBoundary_le hbd'; have hp1 : p = off + 1 := by omega
      subst hp1; have hw0' : wstk[off]? = some w0 := by simpa using hw0
      cases hsz : sz with
      | zero => omega
      | succ r' =>
        rw [arenaWatchLargePairs_succ, hw0', Option.getD_some, ite_eq_right hbin]
        simp only [hsz, show off + (r' + 1) - (off + 1) = r' by omega] at hpost; exact hpost
    · omega

private theorem unwatchLarge_post_shift {hp : BitVec 64} {lit cref : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post []}
    {q0 q p : BitVec 64} {wstk wstk' wvec' : List (BitVec 32)} {m m' : Mem 64}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hqinv : UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode vs.watch_vec vs.watch_stk
      lit cref (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) m q0 m)
    (hq0_lt : q0.toNat < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hsh_inv : UnwatchShiftInv vs.watch_stk (watchOff vs.watch_vec lit.toNat)
      (watchSize vs.watch_vec lit.toNat) q0.toNat q p wstk)
    (hp_end : p.toNat = watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hwstk'_eq : wstk' = (wstk.set (p.toNat - 2) 0xFFFFFFFF#32).set (p.toNat - 1) 0xFFFFFFFF#32)
    (hwvec'_eq : wvec' = vs.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat - 2)))
    (hm' : (Eq ((h.set_wusable (h.wusable + 2#64)).toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk') ⋆ R) m')
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      let h' := h.set_wusable wu'
      let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk') →
      (h.dense_mode = 0#64 →
        ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ∀ l < 2 * h.cur_vars.toNat,
            (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
              (watchSize wvec' l)).Sublist
              (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                (watchSize vs.watch_vec l))) →
      (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
        h.dense_mode = 0#64 →
        ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
          ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
            (watchSize wvec' lit.toNat), pr.2 ≠ cref) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
      Q () m') :
    Q () m' := by
  have hmv := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmv hwc
  have hcv := hb.cur_vars_le; have hwl := hb.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
  have hbd_lit := hlay.bounds lit.toNat hlit
  have hq0_ge : watchOff vs.watch_vec lit.toNat ≤ q0.toNat := hqinv.2.1
  obtain ⟨hq0_2, hq0_mw⟩ := hqinv.2.2.2.1 hq0_lt
  rcases hsh_inv with ⟨_, _, _, _, hlen_s, hpre_s, hsh_s, hpost_s⟩
  have hws'_len : wstk'.length = h.wcap.toNat := by simp [hwstk'_eq, hlen_s, hws_len]
  have hwv'_len : wvec'.length = 4 * h.max_vars.toNat := by simp [hwvec'_eq, hwv_len]
  let h' := h.set_wusable (h.wusable + 2#64)
  have hcfg : h.CfgEq h' := rfl
  have hlen' : ArrLensOk h' watchBaseArrs ((vs.set .watch_vec wvec').set .watch_stk wstk') :=
    wt_arrLensOk_set
      (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
        (by rw [expectedArrLen_congr_hdr hcfg .watch_vec]
            simpa [arrset_simp, Val] using hwv'_len))
      (by rw [expectedArrLen_congr_hdr hcfg .watch_stk]
          simpa [arrset_simp, Val] using hws'_len)
  have hout : ∀ idx, idx < watchOff vs.watch_vec lit.toNat ∨
      watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]? := fun idx hidx => by
    have hne1 : p.toNat - 1 ≠ idx := by omega
    have hne2 : p.toNat - 2 ≠ idx := by omega
    rw [hwstk'_eq, List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]
    rcases hidx with hi | hi
    · exact hpre_s idx (by omega)
    · by_cases hlt : idx < h.wcap.toNat
      · exact hpost_s idx (by omega) (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hpre' : ∀ idx, watchOff vs.watch_vec lit.toNat ≤ idx → idx < q0.toNat →
      wstk'[idx]? = vs.watch_stk[idx]? := fun idx hi1 hi2 => by
    rw [hwstk'_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hpre_s idx hi2]
  have hsh' : ∀ idx, q0.toNat ≤ idx →
      idx < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat - 2 →
      wstk'[idx]? = vs.watch_stk[idx + 2]? := fun idx hi1 hi2 => by
    rw [hwstk'_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      hsh_s idx hi1 (by omega)]
  have hlay_fn : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat
        (vs.watch_vec.set (2 * lit.toNat + 1)
          (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat - 2)))
        wstk' := fun hlay_in =>
    wt_watchStackLayout_erase_slice hlay_in hlit h2l1 (by omega) hq0_ge hq0_2 hout hpre' hsh'
  have hoff_self : watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat := by
    rw [hwvec'_eq]; exact watchOff_set_size_self _
  have hsz_self : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat - 2 := by
    rw [hwvec'_eq, watchSize_set_size_self h2l1]
    exact wt_bv32_ofNat (by have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega)
  refine hQ wvec' wstk' (h.wusable + 2#64) m' hlen' (by rw [hwvec'_eq]; exact hlay_fn hlay)
    (fun F_cur alen ar hmw => ?_) (fun hdm F_cur alen ar hal_lt hw l hl => ?_)
    (fun _ hcr hdm F_cur alen ar hal_lt hw hnd pr hmem => ?_) ?_
  · obtain ⟨⟨w0, w1, hw0, hw1, hw0_nb, hw1_nb⟩, _⟩ := hq0_mw F_cur alen ar hmw
    rw [hwvec'_eq]
    exact wt_modeWatchesInv_erase_slice hlit h2l1 hbd_lit (by omega) hout hlay_fn
      (fun _ _ _ hs => watchSliceOk_erase2 hq0_ge hq0_2 hw0 hw0_nb hw1 hw1_nb
        (fun i h1 h2 => hpre' i h1 h2) (fun i h1 h2 => hsh' i h1 h2) hs)
      (fun _ _ _ hds => denseWatchSliceOk_erase2 hq0_ge hq0_2 hw0 hw0_nb hw1 hw1_nb
        (fun i h1 h2 => hpre' i h1 h2) (fun i h1 h2 => hsh' i h1 h2) hds)
      hmw
  · by_cases hle : l = lit.toNat
    · subst hle
      have hmw : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk := by simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
      obtain ⟨⟨w0, w1, hw0, hw1, hw0_nb, _⟩, hbd_q⟩ := hq0_mw F_cur alen ar hmw
      obtain ⟨pre, post, h_orig, h_new⟩ := arenaWatchLargePairs_erase2 (hw.slices lit.toNat hlit)
        (hbd_q hdm hal_lt hlit) hq0_2 hw0 hw1 hw0_nb hpre' hsh'
      rw [hoff_self, hsz_self, h_new, h_orig]
      exact .append (.refl pre) (.cons _ (.refl post))
    · rw [hwvec'_eq, watchOff_set_size_other hle _, watchSize_set_size_other hle _]
      by_cases hszl : watchSize vs.watch_vec l = 0
      · rw [hszl]; exact .refl _
      · have hd := hw.layout.disjoint l lit.toNat hl hlit hle (Nat.pos_of_ne_zero hszl) (by omega)
        rw [arenaWatchLargePairs_congr_slice (w2 := vs.watch_stk) fun k _ =>
          hout (watchOff vs.watch_vec l + k) (by
            rcases hd with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))]
        exact .refl _
  · have hmw : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk := by simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
    have hcr40 : (cref &&& 0x40000000#32) = 0#32 := by
      have h1 := congrArg (· &&& 0x40000000#32) hcr
      rw [BitVec.and_assoc, show (0xC0000000#32 &&& 0x40000000#32) = 0x40000000#32 by decide] at h1
      simpa using h1
    obtain ⟨⟨w0, w1, hw0, hw1, hw0_nb, _⟩, hbd_q⟩ := hq0_mw F_cur alen ar hmw
    have h1_cref : vs.watch_stk[q0.toNat + 1]? = some cref :=
      (hqinv.2.2.2.2 hcr40 hdm hlit).1 hq0_lt
    rw [hw1] at h1_cref; cases h1_cref
    obtain ⟨pre, post, h_orig, h_new⟩ := arenaWatchLargePairs_erase2 (hw.slices lit.toNat hlit)
      (hbd_q hdm hal_lt hlit) hq0_2 hw0 hw1 hw0_nb hpre' hsh'
    rw [hoff_self, hsz_self] at hmem
    rw [h_new] at hmem
    rw [h_orig] at hnd
    simp only [List.map_append, List.map_cons, List.nodup_append] at hnd
    intro heq
    have hin : cref.toNat ∈ (pre ++ post).map (·.2.toNat) :=
      List.mem_map.mpr ⟨pr, hmem, congrArg BitVec.toNat heq⟩
    rw [List.map_append, List.mem_append] at hin
    rcases hin with hpre_in | hpost_in
    · exact hnd.2.2 _ hpre_in _ (by simp) rfl
    · have := (List.nodup_cons.mp hnd.2.1).1; exact this hpost_in
  · rw [wt_arrSet_watchBaseArrs]
    have h1 : h'.watch_vec = h.watch_vec := rfl
    have h2 : h'.watch_stk = h.watch_stk := rfl
    have h3 : ((vs.set .watch_vec wvec').set .watch_stk wstk').watch_vec = wvec' := rfl
    have h4 : ((vs.set .watch_vec wvec').set .watch_stk wstk').watch_stk = wstk' := rfl
    rw [h1, h2, h3, h4]
    simpa only [sep_assoc] using hm'

private theorem unwatchLarge_bwd_addr (pb : BitVec 64) (off sz : Nat) (w : BitVec 32)
    (hoff_lt : off < 2 ^ 32) (hsz_lt : sz < 2 ^ 32)
    (hpb_ge2 : off + 2 ≤ pb.toNat) (hpb_le : pb.toNat ≤ off + sz) :
    (w >>> 31#32).toNat ≤ 1 ∧
    ((pb - 2) + BitVec.setWidth 64 (w >>> (31 : Nat))).toNat =
      pb.toNat - 2 + (w >>> 31#32).toNat ∧
    ((pb - 2) + BitVec.setWidth 64 (w >>> (31 : BitVec 32))).toNat =
      pb.toNat - 2 + (w >>> 31#32).toNat := by
  have hsh : w >>> (31 : Nat) = w >>> 31#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
  have hsh' : w >>> (31 : BitVec 32) = w >>> 31#32 := rfl
  have hsh_le : (w >>> 31#32).toNat ≤ 1 := by
    rw [← hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := w.isLt; omega
  have h2le : (2 : BitVec 64) ≤ pb := by
    rw [BitVec.le_def, show (2 : BitVec 64).toNat = 2 from rfl]; omega
  have hsub2 : (pb - 2 : BitVec 64).toNat = pb.toNat - 2 := by
    rw [BitVec.toNat_sub_of_le h2le, show (2 : BitVec 64).toNat = 2 from rfl]
  refine ⟨hsh_le, ?_, ?_⟩
  · rw [BitVec.toNat_add, hsub2, wt_bv32_setWidth64, Nat.mod_eq_of_lt (by omega), hsh]
  · rw [BitVec.toNat_add, hsub2, wt_bv32_setWidth64, Nat.mod_eq_of_lt (by omega), hsh']

private theorem unwatchLarge_end_qinv {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {lit cref : BitVec 32} {off sz : Nat}
    {m : Mem 64} {pb : BitVec 64}
    (hsz_lt : off + sz < 2 ^ 64) (hpb_ge : off ≤ pb.toNat) (hnot_lt : ¬ off + 2 ≤ pb.toNat)
    (hbd_fn : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat)
    (hpost_p : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk pb.toNat (off + sz - pb.toNat), pr.2 ≠ cref) :
    UnwatchQInv cv wlen dm wvec wstk lit cref off sz m (BitVec.ofNat 64 (off + sz)) m := by
  have hof : (BitVec.ofNat 64 (off + sz)).toNat = off + sz := wt_bv64_ofNat hsz_lt
  refine ⟨rfl, by rw [hof]; omega, by rw [hof]; omega,
    fun hlt => by rw [hof] at hlt; omega,
    fun _ hdm _ => ⟨fun h => by rw [hof] at h; omega, fun _ F_cur alen ar hw => by
      have hmw : ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk := by
        simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
      exact unwatchLarge_end_pairs hpb_ge hnot_lt (hbd_fn F_cur alen ar hmw)
        (hpost_p F_cur alen ar hdm hw)⟩⟩

private theorem unwatchLarge_bwd_init {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {lit cref : BitVec 32} {off sz : Nat}
    (hlit_lt : lit.toNat < 2 * cv) (hsz_lt : off + sz < 2 ^ 64)
    (hoff : off = watchOff wvec lit.toNat) (hsz : sz = watchSize wvec lit.toNat) :
    off ≤ (BitVec.ofNat 64 (off + sz)).toNat ∧
    (BitVec.ofNat 64 (off + sz)).toNat ≤ off + sz ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
      WatchBoundary wstk off sz (BitVec.ofNat 64 (off + sz)).toNat) ∧
    (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk (BitVec.ofNat 64 (off + sz)).toNat
        (off + sz - (BitVec.ofNat 64 (off + sz)).toNat), pr.2 ≠ cref) := by
  have hof : (BitVec.ofNat 64 (off + sz)).toNat = off + sz := wt_bv64_ofNat hsz_lt
  refine ⟨by rw [hof]; omega, by rw [hof]; omega, fun F_cur alen ar hmw => ?_,
    fun _ _ _ _ _ pr hm => by
      rw [hof, Nat.sub_self] at hm; simp [Spec.Arena.arenaWatchLargePairs] at hm⟩
  rw [hof]
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
  · simpa only [hoff, hsz] using watchSliceOk_boundary_end (hmw.slices lit.toNat hlit_lt)
  · simpa only [hoff, hsz] using denseWatchSliceOk_boundary_end (hmw.slices lit.toNat hlit_lt)

private theorem unwatchLarge_bwd_step_inv {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {cref : BitVec 32} {off sz : Nat} {m : Mem 64} {pb : BitVec 64}
    {_hpb_ge : off ≤ pb.toNat} {hpb_le : pb.toNat ≤ off + sz} {hsz_le : off + sz ≤ wstk.length}
    {hoff_lt : off < 2 ^ 32} {hsz_lt : sz < 2 ^ 32}
    (hc : off + 2 ≤ pb.toNat)
    (hne_w : wstk[pb.toNat - 1]'(by omega) ≠ cref)
    (hbd_fn : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat)
    (hpost_p : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk pb.toNat (off + sz - pb.toNat), pr.2 ≠ cref) :
    let w := wstk[pb.toNat - 1]'(by omega)
    let x1 := (pb - 2 + BitVec.setWidth 64 (w >>> (31 : Nat))).toNat
    let x2 := (pb - 2 + BitVec.setWidth 64 (w >>> (31 : BitVec 32))).toNat
    (m = m ∧ off ≤ x1 ∧ x1 ≤ off + sz ∧
      (∀ F_cur alen ar, ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
        WatchBoundary wstk off sz x1) ∧
      (∀ F_cur alen ar, dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
        ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk x1 (off + sz - x1), pr.2 ≠ cref)) ∧
    (m = m ∧ off ≤ x2 ∧ x2 ≤ off + sz ∧
      (∀ F_cur alen ar, ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
        WatchBoundary wstk off sz x2) ∧
      (∀ F_cur alen ar, dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
        ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk x2 (off + sz - x2), pr.2 ≠ cref)) := by
  intro w x1 x2
  obtain ⟨hsh_le, haddr1, haddr2⟩ := unwatchLarge_bwd_addr pb off sz w hoff_lt hsz_lt hc hpb_le
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [x1]; rw [haddr1]; omega
  · dsimp only [x1]; rw [haddr1]; omega
  · intro F_cur alen ar hmw; dsimp only [x1]; rw [haddr1]
    exact watchBoundary_bwd_step (off := off) (sz := sz) hc (by omega) (hbd_fn F_cur alen ar hmw)
  · intro F_cur alen ar hdm hw; dsimp only [x1]; rw [haddr1]
    have hmw : ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk := by
      simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
    exact unwatchLarge_bwd_step_pairs hc hpb_le (by omega) hne_w (hbd_fn F_cur alen ar hmw)
      (hpost_p F_cur alen ar hdm hw)
  · dsimp only [x2]; rw [haddr2]; omega
  · dsimp only [x2]; rw [haddr2]; omega
  · intro F_cur alen ar hmw; dsimp only [x2]; rw [haddr2]
    exact watchBoundary_bwd_step (off := off) (sz := sz) hc (by omega) (hbd_fn F_cur alen ar hmw)
  · intro F_cur alen ar hdm hw; dsimp only [x2]; rw [haddr2]
    have hmw : ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk := by
      simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
    exact unwatchLarge_bwd_step_pairs hc hpb_le (by omega) hne_w (hbd_fn F_cur alen ar hmw)
      (hpost_p F_cur alen ar hdm hw)

private theorem unwatchLarge_small_slice_no_large {h : FullHdr} {vs : ArrVals}
    {lit cref : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hc : (vs.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat < 2) :
    ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
        (watchSize vs.watch_vec lit.toNat), pr.2 ≠ cref := by
  intro F_cur alen ar hw
  have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
  have hsz1 : watchSize vs.watch_vec lit.toNat < 2 := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]; exact hc
  obtain ⟨sz_n, hsz_eq, hws⟩ : ∃ sz_n, watchSize vs.watch_vec lit.toNat = sz_n ∧
      WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) sz_n := ⟨_, rfl, hw.slices lit.toNat hlit⟩
  cases hws with
  | empty => rw [hsz_eq]; rintro _ hmem; simp [Spec.Arena.arenaWatchLargePairs] at hmem
  | @bin _ rem1 w0' hw0' hfl' =>
    have : rem1 = 0 := by omega
    subst this
    rw [hsz_eq, show (0 + 1 : Nat) = 1 from rfl, arenaWatchLargePairs_succ, hw0',
      Option.getD_some, ite_eq_right hfl']
    rintro _ hmem; simp [Spec.Arena.arenaWatchLargePairs] at hmem
  | @large => omega

private theorem unwatchLarge_tail_end_post {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post []} {hp : BitVec 64} {lit cref : BitVec 32}
    {off sz : Nat} {m m_end : Mem 64} {q0 qF : BitVec 64} {wstkF pk1 pk2 pk3 : List (BitVec 32)}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (h2l : 2 * lit.toNat < vs.watch_vec.length) (h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length)
    (hoff_def : off = watchOff vs.watch_vec lit.toNat)
    (hsz_def : sz = watchSize vs.watch_vec lit.toNat)
    (hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off)
    (hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz) (hsz_ge2 : 2 ≤ sz)
    (hq0_inv : UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode
      vs.watch_vec vs.watch_stk lit cref off sz m q0 m)
    (hq0_lt : q0.toNat < off + sz)
    (hinvF : UnwatchShiftInv vs.watch_stk off sz q0.toNat qF (qF + 2#64) wstkF)
    (hpF : (qF + 2#64).toNat = off + sz)
    (hpk1 : pk1 = wstkF.set (vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 2) 0xFFFFFFFF#32)
    (hpk2 : pk2 = pk1.set (vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 1) 0xFFFFFFFF#32)
    (hpk3 : pk3 = vs.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.setWidth 32 (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 2#64)))
    (hm_end : (Eq ((h.set_wusable (h.wusable + 2#64)).toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec pk3 ⋆ array (t := i32) h.watch_stk pk2) ⋆ R) m_end)
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      let h' := h.set_wusable wu'
      let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk') →
      (h.dense_mode = 0#64 →
        ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ∀ l < 2 * h.cur_vars.toNat,
            (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
              (watchSize wvec' l)).Sublist
              (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                (watchSize vs.watch_vec l))) →
      (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
        h.dense_mode = 0#64 →
        ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
          ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
            (watchSize wvec' lit.toNat), pr.2 ≠ cref) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' → Q () m') :
    Q () m_end := by
  have hidx2 : vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 2 = (qF + 2#64).toNat - 2 := by
    rw [hoff_eq, hsz_eq, hpF]; omega
  have hidx1 : vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 1 = (qF + 2#64).toNat - 1 := by
    rw [hoff_eq, hsz_eq, hpF]; omega
  have hsz2 : BitVec.setWidth 32
      (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 2#64) =
      BitVec.ofNat 32 (sz - 2) := by
    apply BitVec.eq_of_toNat_eq
    have hlt32 : sz - 2 < 2 ^ 32 := by
      have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega
    have hv_ge2 : 2 ≤ (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by omega
    rw [wt_bv32_ofNat hlt32, ← hsz_eq]; bv_omega
  have hpk2_eq : pk2 = (wstkF.set ((qF + 2#64).toNat - 2) 0xFFFFFFFF#32).set
      ((qF + 2#64).toNat - 1) 0xFFFFFFFF#32 := by rw [hpk2, hpk1, hidx2, hidx1]
  have hpk3_eq : pk3 = vs.watch_vec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 2)) := by
    rw [hpk3, hsz2]
  subst hoff_def hsz_def
  exact unwatchLarge_post_shift (m := m) hb hlen hlay hlit hq0_inv hq0_lt hinvF hpF
    hpk2_eq hpk3_eq hm_end hQ

private def UnwShiftTail (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆ R

/-- WP soundness proof for `kissat_unwatch_large` against `Spec.Watch.unwatchLargeSpec`. -/
public theorem kissat_unwatch_large_wp (Γ : Env) :
    ∀ a m Q X, unwatchLargeSpec a m Q X → Func.wp Γ kissat_unwatch_large_body a m Q X := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm, hQ⟩
  rw [wt_arrSet_watchBaseArrs] at hm
  have hmv := hb.max_vars_lt
  have hwc := hb.wcap_lt
  unfold dimacsBound at hmv hwc
  have hcv := hb.cur_vars_le
  have hwl := hb.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  unfold Func.wp kissat_unwatch_large_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact unwatchLarge_noop hlen hlay (fun hlt => absurd hlt (by omega)) hm hQ
    · ftactic =>
        refine unwatchLarge_noop hlen hlay (fun _ hcr => by
          exfalso
          have h1 := congrArg (· &&& 0x80000000#32) hcr
          rw [BitVec.and_assoc, show (0xC0000000#32 &&& 0x80000000#32) = 0x80000000#32 by decide]
            at h1
          exact absurd (by simpa using h1 : cref &&& 0x80000000#32 = 0#32) (by assumption)) hm hQ
    · ftactic =>
        refine unwatchLarge_noop hlen hlay (fun hlit' _ _ _ _ _ _ hw _ =>
          unwatchLarge_small_slice_no_large hlit' hwv_len hcv
            (by assumption) _ _ _ hw) hm hQ
    · ftactic =>
        rename_i hlit_lt hcref_nb
        have hsz_ge2 : 2 ≤ vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
        have h2l : 2 * lit.toNat < vs.watch_vec.length := by omega
        have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
        let off := watchOff vs.watch_vec lit.toNat
        let sz := watchSize vs.watch_vec lit.toNat
        have hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off := by
          unfold off watchOff; rw [List.getElem?_eq_getElem h2l, Option.getD_some]
        have hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz := by
          unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
        have hbd : off + sz ≤ h.wlen.toNat := hlay.bounds lit.toNat hlit_lt
        have hend_bv :
            (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l) +
              BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1)).toNat = off + sz := by
          rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64, hoff_eq, hsz_eq,
            Nat.mod_eq_of_lt (by omega)]
        have hend_eq :
            BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l) +
              BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) =
              BitVec.ofNat 64 (off + sz) := by
          apply BitVec.eq_of_toNat_eq; rw [hend_bv, wt_bv64_ofNat (by omega)]
        have hoff1_eq :
            BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l) + 1 =
              BitVec.ofNat 64 (off + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, wt_bv32_setWidth64, hoff_eq, wt_bv64_ofNat (by omega)]
          bv_omega
        refine wp_join_state1 (fun q : BitVec 64 => q)
          (UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode
            vs.watch_vec vs.watch_stk lit cref off sz m)
          ?_ ?_
        · rintro Js q0 m' ⟨hm'_eq, hq0_ge, hq0_le, hq0_fn, hq0_cr⟩
          rw [hm'_eq]; clear hm'_eq m'
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine unwatchLarge_noop hlen hlay (fun _ hcr hdm F_cur alen ar _ hw _ => by
                  have hcr40 : (cref &&& 0x40000000#32) = 0#32 := by
                    have h1 := congrArg (· &&& 0x40000000#32) hcr
                    rw [BitVec.and_assoc,
                      show (0xC0000000#32 &&& 0x40000000#32) = 0x40000000#32 by decide] at h1
                    simpa using h1
                  have hq0_eq : q0.toNat = off + sz := by bv_omega
                  exact (hq0_cr hcr40 hdm hlit_lt).2 hq0_eq F_cur alen ar hw) hm hQ
            · ftactic =>
                rename_i hq0_lt_bv
                have hq0_lt : q0.toNat < off + sz := by bv_omega
                have hq0_2 : q0.toNat + 2 ≤ off + sz := (hq0_fn hq0_lt).1
                have hinv0 := unwatchShiftInv_init_bv vs.watch_stk hq0_ge hq0_2 (by omega)
                  (by omega)
                refine wp_join_state
                  (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                  (fun st mL =>
                    UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 (st.1 + 2#64) st.2 ∧
                    (array (t := i32) h.watch_stk st.2 ⋆ UnwShiftTail hp h vs R) mL) ?_ ?_
                · rintro Js₂ ⟨q₁, wstk₁⟩ m₁ ⟨hinv₁, hm₁⟩
                  clear hm
                  dsimp only at hinv₁ hm₁
                  rw [Blocks.get_here]; dsimp only
                  refine wp_while_state
                    (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                    (fun st => off + sz - (st.1 + 2#64).toNat)
                    (fun st mL =>
                      UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 (st.1 + 2#64) st.2 ∧
                      (array (t := i32) h.watch_stk st.2 ⋆ UnwShiftTail hp h vs R) mL) ?_ ?_
                  · intro L hL
                    exact hL (q₁, wstk₁) m₁ ⟨hinv₁, hm₁⟩
                  · rintro L ⟨qL, wstkL⟩ mL ⟨hinvL, hmL⟩ hL
                    clear hm₁
                    dsimp only at hinvL hmL
                    have hqL_le : (qL + 2#64).toNat ≤ off + sz := hinvL.2.2.2.1
                    have hqL_p : (qL + 2#64).toNat = qL.toNat + 2 := hinvL.2.2.1
                    have hwsL_len : wstkL.length = vs.watch_stk.length := hinvL.2.2.2.2.1
                    rw [Blocks.get_here]; dsimp only
                    by_cases hlt4 : (qL + 2#64).toNat + 4 ≤ off + sz
                    · have hql_len : qL.toNat + 5 < wstkL.length := by omega
                      have ha0 : h.watch_stk + BitVec.ofNat 64 (4 * qL.toNat) =
                          h.watch_stk + qL * 4#64 := by
                        congr 1; apply BitVec.eq_of_toNat_eq; simp; bv_omega
                      have ha1 : h.watch_stk + BitVec.ofNat 64 (4 * (qL.toNat + 2)) =
                          h.watch_stk + (qL + 2#64) * 4#64 := by
                        congr 1; apply BitVec.eq_of_toNat_eq; simp; bv_omega
                      have ha2 : h.watch_stk + BitVec.ofNat 64 (4 * (qL.toNat + 4)) =
                          h.watch_stk + ((qL + 2#64) * 4#64 + 8#64) := by
                        refine congrArg (h.watch_stk + ·) ?_
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, hqL_p]
                        simp; omega
                      rw [wt_array32_focus_3pairs h.watch_stk wstkL hql_len,
                        ha0, ha1, ha2] at hmL
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m' hm'
                          let v0 := u32PairToU64 (wstkL[qL.toNat + 2]'(by omega))
                            (wstkL[qL.toNat + 3]'(by omega))
                          let v1 := u32PairToU64 (wstkL[qL.toNat + 4]'(by omega))
                            (wstkL[qL.toNat + 5]'(by omega))
                          let wstkNext := (((wstkL.set qL.toNat (u64ToU32Lo v0)).set
                            (qL.toNat + 1) (u64ToU32Hi v0)).set (qL.toNat + 2)
                            (u64ToU32Lo v1)).set (qL.toNat + 3) (u64ToU32Hi v1)
                          have hm'' : (array (t := i32) h.watch_stk wstkNext ⋆
                              UnwShiftTail hp h vs R) m' := by
                            rw [wt_array32_set_2of3_pairs_u64 h.watch_stk wstkL hql_len v0 v1,
                              ha0, ha1, ha2]
                            simpa only [sep_assoc] using hm'
                          have hstep := unwatchShiftInv_step4 hinvL (by omega) (by omega) (by omega)
                          have hw2 : wstkL[(qL + 2#64).toNat]'(by omega) =
                              wstkL[qL.toNat + 2]'(by omega) := by congr 1
                          have hw3 : wstkL[(qL + 2#64).toNat + 1]'(by omega) =
                              wstkL[qL.toNat + 3]'(by omega) := by congr 1; omega
                          have hw4 : wstkL[(qL + 2#64).toNat + 2]'(by omega) =
                              wstkL[qL.toNat + 4]'(by omega) := by congr 1; omega
                          have hw5 : wstkL[(qL + 2#64).toNat + 3]'(by omega) =
                              wstkL[qL.toNat + 5]'(by omega) := by congr 1; omega
                          have hqp4' : (qL + 2#64) + 4#64 = (qL + 4#64) + 2#64 := by bv_omega
                          dsimp only at hstep
                          rw [hw2, hw3, hw4, hw5, hqp4'] at hstep
                          have hqp4 : (qL + 4#64) + 2#64 = qL + 2#64 + 4 := by bv_omega
                          rw [← hqp4]
                          refine hL (qL + 4#64, wstkNext) m' (by bv_omega) ?_
                          dsimp only
                          exact ⟨hstep, hm''⟩
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                            refine wp_join_state
                              (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                              (fun st mP2 =>
                                UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 (st.1 + 2#64)
                                  st.2 ∧
                                off + sz < (st.1 + 2#64).toNat + 2 ∧
                                (array (t := i32) h.watch_stk st.2 ⋆
                                  UnwShiftTail hp h vs R) mP2) ?_ ?_
                            · rintro Js₃ ⟨q₂, wstk₂⟩ m₂ ⟨hinv₂, hgt2, hm₂⟩
                              clear hmL
                              dsimp only at hinv₂ hgt2 hm₂
                              have hq2_le : (q₂ + 2#64).toNat ≤ off + sz := hinv₂.2.2.2.1
                              have hq2_p : (q₂ + 2#64).toNat = q₂.toNat + 2 := hinv₂.2.2.1
                              have hws2_len : wstk₂.length = vs.watch_stk.length := hinv₂.2.2.2.2.1
                              rw [Blocks.get_here]; dsimp only
                              refine wp_join0
                                (fun mF => ∃ qF wstkF,
                                  UnwatchShiftInv vs.watch_stk off sz
                                    q0.toNat qF (qF + 2#64) wstkF ∧
                                  (qF + 2#64).toNat = off + sz ∧
                                  (array (t := i32) h.watch_stk wstkF ⋆
                                    UnwShiftTail hp h vs R) mF) ?_ ?_
                              · rintro Js₄ mF ⟨qF, wstkF, hinvF, hpF, hmF⟩
                                clear hm₂
                                unfold UnwShiftTail at hmF
                                rw [Blocks.get_here]
                                have hwsF : wstkF.length = h.wcap.toNat :=
                                  hinvF.2.2.2.2.1.trans hws_len
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _m1 pk1 hpk1 _l1 _a _m2 pk2 hpk2 _l2 _b _m3 pk3 hpk3
                                      _l3 _hm3 m_end hm_end
                                    exact unwatchLarge_tail_end_post (m := m) hb hlen hlay hlit_lt
                                      h2l h2l1 rfl rfl hoff_eq hsz_eq (by omega)
                                      ⟨rfl, hq0_ge, hq0_le, hq0_fn, hq0_cr⟩ hq0_lt hinvF hpF
                                      hpk1 hpk2 hpk3 (by framecalc using hm_end) hQ
                              · intro Js₄ hJ₄
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i m' pk hpk _hpk_l hm'
                                      have hp_lt_w : (q₂ + 2#64).toNat < off + sz := by
                                        have hc : q₂.toNat + 2 < vs.watch_vec[2 * lit.toNat].toNat +
                                            vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                                        rw [hoff_eq, hsz_eq] at hc; omega
                                      have hstep := unwatchShiftInv_step1 hinv₂ hp_lt_w
                                        (by omega) (by omega)
                                      have hp1 : (q₂ + 1#64) + 2#64 = (q₂ + 2#64) + 1#64 := by
                                        bv_omega
                                      rw [← hp1] at hstep
                                      have hstep' : UnwatchShiftInv vs.watch_stk off sz q0.toNat
                                          (q₂ + 1#64) ((q₂ + 1#64) + 2#64)
                                          (wstk₂.set q₂.toNat
                                            (wstk₂[q₂.toNat + 2]'(by omega))) := by
                                        simpa only [hq2_p] using hstep
                                      refine ⟨q₂ + 1#64, pk, hpk ▸ hstep', ?_,
                                        by simpa only [sep_assoc] using hm'⟩
                                      have hp_add : ((q₂ + 1#64) + 2#64).toNat =
                                          (q₂ + 2#64).toNat + 1 := by bv_omega
                                      omega
                                  · ftactic =>
                                      have hge_w : off + sz ≤ (q₂ + 2#64).toNat := by
                                        have hc : vs.watch_vec[2 * lit.toNat].toNat +
                                            vs.watch_vec[2 * lit.toNat + 1].toNat ≤
                                            q₂.toNat + 2 := by assumption
                                        rw [hoff_eq, hsz_eq] at hc; omega
                                      exact ⟨q₂, wstk₂, hinv₂, by omega, hm₂⟩
                            · intro Js₃ hJ₃
                              by_cases hlt2 : (qL + 2#64).toNat + 2 ≤ off + sz
                              · have hql_len : qL.toNat + 3 < wstkL.length := by omega
                                have ha0 : h.watch_stk + BitVec.ofNat 64 (4 * qL.toNat) =
                                    h.watch_stk + qL * 4#64 := by
                                  congr 1; apply BitVec.eq_of_toNat_eq; simp; bv_omega
                                have ha1 : h.watch_stk + BitVec.ofNat 64 (4 * (qL.toNat + 2)) =
                                    h.watch_stk + (qL + 2#64) * 4#64 := by
                                  congr 1; apply BitVec.eq_of_toNat_eq; simp; bv_omega
                                rw [wt_array32_focus_2pairs h.watch_stk wstkL hql_len,
                                  ha0, ha1] at hmL
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i m' hm'
                                    let v0 := u32PairToU64 (wstkL[qL.toNat + 2]'(by omega))
                                      (wstkL[qL.toNat + 3]'(by omega))
                                    let wstkNext := (wstkL.set qL.toNat (u64ToU32Lo v0)).set
                                      (qL.toNat + 1) (u64ToU32Hi v0)
                                    have hm'' : (array (t := i32) h.watch_stk wstkNext ⋆
                                        UnwShiftTail hp h vs R) m' := by
                                      rw [wt_array32_set_1of2_pairs_u64
                                        h.watch_stk wstkL hql_len v0,
                                        ha0, ha1]
                                      simpa only [sep_assoc] using hm'
                                    have hstep := unwatchShiftInv_step2 hinvL (by omega) (by omega)
                                      (by omega)
                                    have hstep' : UnwatchShiftInv vs.watch_stk off sz q0.toNat
                                        (qL + 2#64) ((qL + 2#64) + 2#64) wstkNext := by
                                      simpa only [hqL_p, Nat.add_assoc,
                                        show 2 + 1 = 3 from rfl] using hstep
                                    have hqp2 : (qL + 2#64) + 2#64 = qL + 2#64 + 2 := rfl
                                    rw [← hqp2]
                                    refine hJ₃ (qL + 2#64, wstkNext) m' ?_
                                    dsimp only
                                    exact ⟨hstep', by bv_omega, hm''⟩
                              · sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                      exact hJ₃ (qL, wstkL) mL
                                        (by dsimp only; exact ⟨hinvL, by bv_omega, hmL⟩)
                · intro Js₂ hJ₂
                  have hm_sh : (array (t := i32) h.watch_stk vs.watch_stk ⋆
                      UnwShiftTail hp h vs R) m := by
                    unfold UnwShiftTail; exact by framecalc using hm
                  clear hm hQ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i _hc _hc2 m' pk hpk _hpk_l hm'
                        have hp_lt_w : (q0 + 2#64).toNat < off + sz := by
                          have hc : q0.toNat + 2 < vs.watch_vec[2 * lit.toNat].toNat +
                              vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                          rw [hoff_eq, hsz_eq] at hc; bv_omega
                        have hstep := unwatchShiftInv_step1 hinv0 hp_lt_w (by omega)
                          (by omega)
                        have hp1 : (q0 + 1#64) + 2#64 = (q0 + 2#64) + 1#64 := by bv_omega
                        have hp1' : (q0 + 1#64) + 2#64 = q0 + 2 + 1 := by bv_omega
                        have hq0_p : (q0 + 2#64).toNat = q0.toNat + 2 := by bv_omega
                        rw [← hp1] at hstep
                        have hstep' : UnwatchShiftInv vs.watch_stk off sz q0.toNat
                            (q0 + 1#64) ((q0 + 1#64) + 2#64)
                            (vs.watch_stk.set q0.toNat
                              (vs.watch_stk[q0.toNat + 2]'(by omega))) := by
                          simpa only [hq0_p] using hstep
                        rw [← hp1']
                        refine hJ₂ (q0 + 1#64, pk) m' ?_
                        dsimp only
                        exact ⟨hpk ▸ hstep', by simpa only [sep_assoc] using hm'⟩
                    · ftactic =>
                        exact hJ₂ (q0, vs.watch_stk) m (by dsimp only; exact ⟨hinv0, hm_sh⟩)
                    · ftactic =>
                        exact hJ₂ (q0, vs.watch_stk) m (by dsimp only; exact ⟨hinv0, hm_sh⟩)
        · intro Js hJ
          obtain ⟨R_stk, hm_stk⟩ : ∃ R_stk : Mem 64 → Prop,
              (array (t := i32) h.watch_stk vs.watch_stk ⋆ R_stk) m :=
            ⟨_, by framecalc using hm⟩
          clear hm hQ
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_while_break_state
                  (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                  (fun st m' => UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode
                    vs.watch_vec vs.watch_stk lit cref off sz m st.1 m')
                  (fun pf : BitVec 64 => (pf, ()))
                  (fun pf => off + sz - pf.toNat)
                  (fun pf m' => m' = m ∧ off + 1 ≤ pf.toNat ∧ pf.toNat ≤ off + sz)
                  ?_ ?_ ?_
                · rintro B ⟨q, k⟩ m' hbrk
                  sym => fsteps_nogrp; ftactic => exact hbrk
                · rintro B L pf m' hB hL ⟨hm'_eq, hpf_ge, hpf_le⟩
                  rw [hm'_eq]; clear hm'_eq m'
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i _hc
                        refine wp_join_group (fun _ m₂ => m₂ = m) ?_ ?_
                        · rintro Js₂ _ m₂ hm₂
                          rw [hm₂]; clear hm₂ m₂
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hpf_lt : pf.toNat < off + sz := by
                                  have hc : pf.toNat < vs.watch_vec[2 * lit.toNat].toNat +
                                      vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                                  rw [hoff_eq, hsz_eq] at hc; exact hc
                                bv_omega
                            · ftactic =>
                                have hpf_lt : pf.toNat < off + sz := by
                                  have hc : pf.toNat < vs.watch_vec[2 * lit.toNat].toNat +
                                      vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                                  rw [hoff_eq, hsz_eq] at hc; exact hc
                                exact ⟨rfl, by bv_omega, by bv_omega⟩
                        · intro Js₂ hJ₂
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hpf_lt : pf.toNat < off + sz := by
                                  have hc : pf.toNat < vs.watch_vec[2 * lit.toNat].toNat +
                                      vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                                  rw [hoff_eq, hsz_eq] at hc; exact hc
                                have hc_w1 : vs.watch_stk[pf.toNat]'(by omega) =
                                    (cref &&& 0x3FFFFFFF#32) := by assumption
                                have hc_w0 : ((vs.watch_stk[pf.toNat - 1]'(by omega)) &&&
                                    0xC0000000#32) = 0x40000000#32 := by assumption
                                have hfast : (cref &&& 0x40000000#32) ≠ 0#32 := by assumption
                                exact hB (pf - 1#64, pf) m
                                  (unwatchLarge_scan_occ_hit hfast hpf_ge hpf_lt (by omega)
                                    rfl rfl hc_w0 hc_w1)
                            · ftactic => rfl
                            · ftactic => rfl
                    · ftactic =>
                        rw [hend_eq]
                        have hfast : (cref &&& 0x40000000#32) ≠ 0#32 := by assumption
                        exact hB (BitVec.ofNat 64 (off + sz), pf) m
                          ⟨rfl, by rw [wt_bv64_ofNat (by omega)]; omega,
                            by rw [wt_bv64_ofNat (by omega)]; omega,
                            fun hlt => by rw [wt_bv64_ofNat (by omega)] at hlt; omega,
                            fun hcr => absurd hcr hfast⟩
                · intro B L hB hL
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hoff1_eq]
                      exact ⟨rfl, by rw [wt_bv64_ofNat (by omega)]; omega,
                        by rw [wt_bv64_ofNat (by omega)]; omega⟩
            · ftactic =>
                refine wp_while_break_state
                  (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                  (fun st m' => UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode
                    vs.watch_vec vs.watch_stk lit cref off sz m st.1 m')
                  (fun pb : BitVec 64 => (pb, ()))
                  (fun pb => pb.toNat)
                  (fun pb m' => m' = m ∧ off ≤ pb.toNat ∧ pb.toNat ≤ off + sz ∧
                    (∀ F_cur alen ar,
                      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
                        vs.watch_vec vs.watch_stk →
                      WatchBoundary vs.watch_stk off sz pb.toNat) ∧
                    (∀ F_cur alen ar, h.dense_mode = 0#64 →
                      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
                        vs.watch_vec vs.watch_stk →
                      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs vs.watch_stk pb.toNat
                        (off + sz - pb.toNat), pr.2 ≠ cref))
                  ?_ ?_ ?_
                · rintro B ⟨q, k⟩ m' hbrk
                  sym => fsteps_nogrp; ftactic => exact hbrk
                · rintro B L pb m' hB hL ⟨hm'_eq, hpb_ge, hpb_le, hbd_fn, hpost_p⟩
                  rw [hm'_eq]; clear hm'_eq m'
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpb_ge2 : off + 2 ≤ pb.toNat := by
                          have hc : vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by
                            assumption
                          rw [hoff_eq] at hc; exact hc
                        have hc_eq : vs.watch_stk[pb.toNat - 1]'(by omega) = cref := by assumption
                        exact hB (pb - 2#64, pb) m
                          (unwatchLarge_scan_bwd_hit hpb_ge2 hpb_le (by omega) hcref_nb
                            hc_eq hbd_fn)
                    · ftactic =>
                        have hc : vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by
                          assumption
                        rw [hoff_eq] at hc
                        obtain ⟨hsh_le, haddr, haddr'⟩ := unwatchLarge_bwd_addr pb off sz
                          (vs.watch_stk[pb.toNat - 1]'(by omega))
                          (by rw [← hoff_eq]; exact BitVec.isLt _)
                          (by rw [← hsz_eq]; exact BitVec.isLt _) hc hpb_le
                        first | (rw [haddr]; omega) | (rw [haddr']; omega)
                    · ftactic =>
                        have hc : vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by
                          assumption
                        rw [hoff_eq] at hc
                        have hne_w : vs.watch_stk[pb.toNat - 1]'(by omega) ≠ cref := by assumption
                        have hst := unwatchLarge_bwd_step_inv (m := m)
                          (_hpb_ge := hpb_ge) (hpb_le := hpb_le) (hsz_le := by omega)
                          (hoff_lt := by rw [← hoff_eq]; exact BitVec.isLt _)
                          (hsz_lt := by rw [← hsz_eq]; exact BitVec.isLt _) hc hne_w hbd_fn hpost_p
                        first | exact hst.1 | exact hst.2
                    · ftactic =>
                        rw [hend_eq]
                        have hnot_lt : ¬ off + 2 ≤ pb.toNat := by
                          have hnot : ¬ vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by
                            omega
                          rw [← hoff_eq]; exact hnot
                        exact hB (BitVec.ofNat 64 (off + sz), pb) m
                          (unwatchLarge_end_qinv (by omega) hpb_ge hnot_lt hbd_fn hpost_p)
                · intro B L hB hL
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hend_eq]
                      exact ⟨rfl, unwatchLarge_bwd_init hlit_lt (by omega) rfl rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch