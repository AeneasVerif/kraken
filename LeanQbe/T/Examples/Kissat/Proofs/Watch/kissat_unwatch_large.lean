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

/-!
# WP Soundness Proof for `kissat_unwatch_large` (`Proofs.Watch.kissat_unwatch_large`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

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
    (off sz : Nat) (m0 : Mem 64) (q : BitVec 64) (m : Mem 64) : Prop :=
  m = m0 ∧ off ≤ q.toNat ∧ q.toNat ≤ off + sz ∧
  (q.toNat < off + sz →
    q.toNat + 2 ≤ off + sz ∧
    ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
      ∃ w0 w1 : BitVec 32,
        wstk[q.toNat]? = some w0 ∧ wstk[q.toNat + 1]? = some w1 ∧
        (w0 &&& 0x80000000#32) = 0#32 ∧ (w1 &&& 0x80000000#32) = 0#32)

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

private theorem unwatchLarge_noop {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post []} {m : Mem 64}
    (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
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
    hlay (fun _ _ _ hmw => hmw) ?_
  rw [wt_arrSet_watchBaseArrs, hself]
  exact hm

private theorem unwatchLarge_scan_occ_hit {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {off sz : Nat} {m : Mem 64} {pf : BitVec 64} {cref : BitVec 32}
    (hpf_ge : off + 1 ≤ pf.toNat) (hpf_lt : pf.toNat < off + sz) (hsz_le : off + sz ≤ wstk.length)
    (hw0 : ((wstk[pf.toNat - 1]'(by omega)) &&& 0xC0000000#32) = 0x40000000#32)
    (hw1 : wstk[pf.toNat]'(by omega) = (cref &&& 0x3FFFFFFF#32)) :
    UnwatchQInv cv wlen dm wvec wstk off sz m (pf - 1#64) m := by
  have hpf1 : (pf - 1#64).toNat = pf.toNat - 1 := by bv_omega
  refine ⟨rfl, by omega, by omega, fun _ => ⟨by omega, fun _ _ _ _ => ?_⟩⟩
  refine ⟨wstk[pf.toNat - 1]'(by omega), cref &&& 0x3FFFFFFF#32, ?_, ?_,
    wt_bv32_and_8000_of_4000 hw0, wt_bv32_and_3fff_nonbin cref⟩
  · rw [hpf1, List.getElem?_eq_getElem (by omega)]
  · rw [hpf1, show pf.toNat - 1 + 1 = pf.toNat by omega, List.getElem?_eq_getElem (by omega), hw1]

private theorem unwatchLarge_scan_bwd_hit {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {off sz : Nat} {m : Mem 64} {pb : BitVec 64} {cref : BitVec 32}
    (hpb_ge : off + 2 ≤ pb.toNat) (hpb_le : pb.toNat ≤ off + sz) (hsz_le : off + sz ≤ wstk.length)
    (hcref_nb : (cref &&& 0x80000000#32) = 0#32)
    (hw1 : wstk[pb.toNat - 1]'(by omega) = cref)
    (hbd : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat) :
    UnwatchQInv cv wlen dm wvec wstk off sz m (pb - 2#64) m := by
  have hpb2 : (pb - 2#64).toNat = pb.toNat - 2 := by bv_omega
  refine ⟨rfl, by omega, by omega, fun _ => ⟨by omega, fun F_cur alen ar hmw => ?_⟩⟩
  rcases watchBoundary_prev (hbd F_cur alen ar hmw) (by omega) with
    ⟨w0, hw0, hbin, _⟩ | ⟨w0, cr, _, hw0, hw1', h0nb, hlt, _⟩
  · rw [List.getElem?_eq_getElem (by omega), hw1] at hw0; cases hw0
    exact absurd hcref_nb hbin
  · exact ⟨w0, cr, by rwa [hpb2], by rwa [hpb2, show pb.toNat - 2 + 1 = pb.toNat - 1 by omega],
      h0nb, wt_bv32_and_8000_of_lt hlt⟩

private theorem unwatchLarge_post_shift {hp : BitVec 64} {lit : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post []}
    {q0 q p : BitVec 64} {wstk wstk' wvec' : List (BitVec 32)} {m m' : Mem 64}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hqinv : UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode vs.watch_vec vs.watch_stk
      (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) m q0 m)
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
  obtain ⟨hq0_2, hq0_mw⟩ := hqinv.2.2.2 hq0_lt
  rcases hsh_inv with ⟨_, _, _, _, hlen_s, hpre_s, hsh_s, hpost_s⟩
  have hws'_len : wstk'.length = h.wcap.toNat := by simp [hwstk'_eq, hlen_s, hws_len]
  have hwv'_len : wvec'.length = 4 * h.max_vars.toNat := by simp [hwvec'_eq, hwv_len]
  let h' := h.set_wusable (h.wusable + 2#64)
  have hcfg : h.CfgEq h' := rfl
  have hlen' : ArrLensOk h' watchBaseArrs ((vs.set .watch_vec wvec').set .watch_stk wstk') :=
    wt_arrLensOk_set
      (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
        (by rw [expectedArrLen_congr_hdr hcfg .watch_vec]
            simpa [expectedArrLen, ArrayFieldTag.elemTy, Val] using hwv'_len))
      (by rw [expectedArrLen_congr_hdr hcfg .watch_stk]
          simpa [expectedArrLen, ArrayFieldTag.elemTy, Val] using hws'_len)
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
  refine hQ wvec' wstk' (h.wusable + 2#64) m' hlen' (by rw [hwvec'_eq]; exact hlay_fn hlay)
    (fun F_cur alen ar hmw => ?_) ?_
  · obtain ⟨w0, w1, hw0, hw1, hw0_nb, hw1_nb⟩ := hq0_mw F_cur alen ar hmw
    rw [hwvec'_eq]
    exact wt_modeWatchesInv_erase_slice hlit h2l1 hbd_lit (by omega) hout hlay_fn
      (fun _ _ _ hs => watchSliceOk_erase2 hq0_ge hq0_2 hw0 hw0_nb hw1 hw1_nb
        (fun i h1 h2 => hpre' i h1 h2) (fun i h1 h2 => hsh' i h1 h2) hs)
      (fun _ _ _ hds => denseWatchSliceOk_erase2 hq0_ge hq0_2 hw0 hw0_nb hw1 hw1_nb
        (fun i h1 h2 => hpre' i h1 h2) (fun i h1 h2 => hsh' i h1 h2) hds)
      hmw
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
    · ftactic => exact unwatchLarge_noop hlen hlay hm hQ
    · ftactic => exact unwatchLarge_noop hlen hlay hm hQ
    · ftactic => exact unwatchLarge_noop hlen hlay hm hQ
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
            vs.watch_vec vs.watch_stk off sz m)
          ?_ ?_
        · rintro Js q0 m' ⟨hm'_eq, hq0_ge, hq0_le, hq0_fn⟩
          rw [hm'_eq]; clear hm'_eq m'
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => exact unwatchLarge_noop hlen hlay hm hQ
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
                    (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                      array (t := i32) h.watch_stk st.2 ⋆ R) mL) ?_ ?_
                · rintro Js₂ ⟨q₁, wstk₁⟩ m₁ ⟨hinv₁, hm₁⟩
                  dsimp only at hinv₁ hm₁
                  rw [Blocks.get_here]; dsimp only
                  refine wp_while_state
                    (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                    (fun st => off + sz - (st.1 + 2#64).toNat)
                    (fun st mL =>
                      UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 (st.1 + 2#64) st.2 ∧
                      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                        array (t := i32) h.watch_stk st.2 ⋆ R) mL) ?_ ?_
                  · intro L hL
                    exact hL (q₁, wstk₁) m₁ ⟨hinv₁, hm₁⟩
                  · rintro L ⟨qL, wstkL⟩ mL ⟨hinvL, hmL⟩ hL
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
                          have hm'' : (Eq (h.toBytes.At hp) ⋆
                              array (t := i32) h.watch_vec vs.watch_vec ⋆
                              array (t := i32) h.watch_stk wstkNext ⋆ R) m' := by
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
                                (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                                  array (t := i32) h.watch_stk st.2 ⋆ R) mP2) ?_ ?_
                            · rintro Js₃ ⟨q₂, wstk₂⟩ m₂ ⟨hinv₂, hgt2, hm₂⟩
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
                                  (Eq (h.toBytes.At hp) ⋆
                                    array (t := i32) h.watch_vec vs.watch_vec ⋆
                                    array (t := i32) h.watch_stk wstkF ⋆ R) mF) ?_ ?_
                              · rintro Js₄ mF ⟨qF, wstkF, hinvF, hpF, hmF⟩
                                rw [Blocks.get_here]
                                have hwsF : wstkF.length = h.wcap.toNat :=
                                  hinvF.2.2.2.2.1.trans hws_len
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _m1 pk1 hpk1 _l1 _a _m2 pk2 hpk2 _l2 _b _m3 pk3 hpk3
                                      _l3 _hm3 m_end hm_end
                                    have hidx2 : vs.watch_vec[2 * lit.toNat + 1].toNat +
                                        vs.watch_vec[2 * lit.toNat].toNat - 2 =
                                        (qF + 2#64).toNat - 2 := by
                                      rw [hoff_eq, hsz_eq, hpF]; omega
                                    have hidx1 : vs.watch_vec[2 * lit.toNat + 1].toNat +
                                        vs.watch_vec[2 * lit.toNat].toNat - 1 =
                                        (qF + 2#64).toNat - 1 := by
                                      rw [hoff_eq, hsz_eq, hpF]; omega
                                    have hsz2 : BitVec.setWidth 32
                                        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) -
                                          2#64) = BitVec.ofNat 32 (sz - 2) := by
                                      apply BitVec.eq_of_toNat_eq
                                      have hlt32 : sz - 2 < 2 ^ 32 := by
                                        have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega
                                      rw [wt_bv32_ofNat hlt32]; bv_omega
                                    have hpk2_eq : pk2 = (wstkF.set ((qF + 2#64).toNat - 2)
                                        0xFFFFFFFF#32).set
                                          ((qF + 2#64).toNat - 1) 0xFFFFFFFF#32 := by
                                      rw [hpk2, hpk1, hidx2, hidx1]
                                    have hpk3_eq : pk3 = vs.watch_vec.set (2 * lit.toNat + 1)
                                        (BitVec.ofNat 32 (sz - 2)) := by
                                      rw [hpk3, hsz2]
                                    exact unwatchLarge_post_shift (m := m) hb hlen hlay hlit_lt
                                      ⟨rfl, hq0_ge, hq0_le, hq0_fn⟩ hq0_lt hinvF hpF
                                      hpk2_eq hpk3_eq
                                      (by simpa only [sep_assoc] using hm_end) hQ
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
                                    have hm'' : (Eq (h.toBytes.At hp) ⋆
                                        array (t := i32) h.watch_vec vs.watch_vec ⋆
                                        array (t := i32) h.watch_stk wstkNext ⋆ R) m' := by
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
                        exact hJ₂ (q0, vs.watch_stk) m
                          (by dsimp only; exact ⟨hinv0, by simpa only [sep_assoc] using hm⟩)
                    · ftactic =>
                        exact hJ₂ (q0, vs.watch_stk) m
                          (by dsimp only; exact ⟨hinv0, by simpa only [sep_assoc] using hm⟩)
        · intro Js hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_while_break_state
                  (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                  (fun st m' => UnwatchQInv h.cur_vars.toNat h.wlen.toNat h.dense_mode
                    vs.watch_vec vs.watch_stk off sz m st.1 m')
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
                                exact hB (pf - 1#64, pf) m
                                  (unwatchLarge_scan_occ_hit hpf_ge hpf_lt (by omega) hc_w0 hc_w1)
                            · ftactic => rfl
                            · ftactic => rfl
                    · ftactic =>
                        rw [hend_eq]
                        exact hB (BitVec.ofNat 64 (off + sz), pf) m
                          ⟨rfl, by rw [wt_bv64_ofNat (by omega)]; omega,
                            by rw [wt_bv64_ofNat (by omega)]; omega,
                            fun hlt => by rw [wt_bv64_ofNat (by omega)] at hlt; omega⟩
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
                    vs.watch_vec vs.watch_stk off sz m st.1 m')
                  (fun pb : BitVec 64 => (pb, ()))
                  (fun pb => pb.toNat)
                  (fun pb m' => m' = m ∧ off ≤ pb.toNat ∧ pb.toNat ≤ off + sz ∧
                    ∀ F_cur alen ar,
                      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
                        vs.watch_vec vs.watch_stk →
                      WatchBoundary vs.watch_stk off sz pb.toNat)
                  ?_ ?_ ?_
                · rintro B ⟨q, k⟩ m' hbrk
                  sym => fsteps_nogrp; ftactic => exact hbrk
                · rintro B L pb m' hB hL ⟨hm'_eq, hpb_ge, hpb_le, hbd_fn⟩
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
                        obtain ⟨hsh_le, haddr, haddr'⟩ := unwatchLarge_bwd_addr pb off sz
                          (vs.watch_stk[pb.toNat - 1]'(by omega))
                          (by rw [← hoff_eq]; exact BitVec.isLt _)
                          (by rw [← hsz_eq]; exact BitVec.isLt _) hc hpb_le
                        have hnat_eq : ∀ x : BitVec 64, x = pb - 2 →
                            (x + BitVec.setWidth 64
                              ((vs.watch_stk[pb.toNat - 1]'(by omega)) >>> (31 : Nat))).toNat =
                            pb.toNat - 2 + ((vs.watch_stk[pb.toNat - 1]'(by omega)) >>>
                              31#32).toNat := fun x hx => by subst hx; exact haddr
                        refine ⟨rfl, ?_, ?_, fun F_cur alen ar hmw => ?_⟩
                        · rw [hnat_eq _ (by bv_omega)]; omega
                        · rw [hnat_eq _ (by bv_omega)]; omega
                        · rw [hnat_eq _ (by bv_omega)]
                          exact watchBoundary_bwd_step (off := off) (sz := sz) hc (by omega)
                            (hbd_fn F_cur alen ar hmw)
                    · ftactic =>
                        rw [hend_eq]
                        exact hB (BitVec.ofNat 64 (off + sz), pb) m
                          ⟨rfl, by rw [wt_bv64_ofNat (by omega)]; omega,
                            by rw [wt_bv64_ofNat (by omega)]; omega,
                            fun hlt => by rw [wt_bv64_ofNat (by omega)] at hlt; omega⟩
                · intro B L hB hL
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hend_eq]
                      refine ⟨rfl, by rw [wt_bv64_ofNat (by omega)]; omega,
                        by rw [wt_bv64_ofNat (by omega)]; omega, fun F_cur alen ar hmw => ?_⟩
                      rw [wt_bv64_ofNat (by omega)]
                      by_cases hdm : h.dense_mode = 0#64 <;>
                        simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
                      · simpa only [off, sz] using
                          watchSliceOk_boundary_end (hmw.slices lit.toNat hlit_lt)
                      · simpa only [off, sz] using
                          denseWatchSliceOk_boundary_end (hmw.slices lit.toNat hlit_lt)

end LeanQbe.T.Examples.Kissat.Proofs.Watch