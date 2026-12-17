/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc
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

/-! ## 0. Pure `Nat` & `BitVec` Micro-Kit -/

private theorem unw_not_lt_of_le {a b : Nat} (h : b ≤ a) : ¬ a < b :=
  fun hlt => Nat.lt_irrefl a (Nat.lt_of_lt_of_le hlt h)

private theorem unw_lt_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b < a :=
  match Nat.lt_or_ge b a with | .inl hlt => hlt | .inr hle => False.elim (h hle)

private theorem unw_lt_succ_or_eq {a b : Nat} (h : a < b + 1) : a < b ∨ a = b :=
  match Nat.lt_or_ge a b with
  | .inl hlt => .inl hlt
  | .inr hge => .inr (Nat.le_antisymm (Nat.le_of_lt_succ h) hge)

private theorem unw_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  have hs := Nat.sub_le_sub_right h b; rwa [Nat.add_sub_cancel] at hs

private theorem unw_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  match Nat.lt_or_ge (n - b) (n - a) with
  | .inl h => h
  | .inr h => False.elim (Nat.lt_irrefl n (by
      have h1 := Nat.add_lt_add_of_le_of_lt h hab
      rwa [Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_lt_of_le hab hbn)),
        Nat.sub_add_cancel hbn] at h1))

private theorem unw_bv64_add_k {q : BitVec 64} (k : Nat) {lim : Nat}
    (hle : q.toNat + k ≤ lim) (hlim : lim < 2 ^ 64) :
    (q + BitVec.ofNat 64 k).toNat = q.toNat + k := by
  have hlt := Nat.lt_of_le_of_lt hle hlim
  have hk := Nat.lt_of_le_of_lt (Nat.le_add_left k q.toNat) hlt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hlt]

private theorem unw_bv64_add1 {q : BitVec 64} {lim : Nat}
    (hle : q.toNat + 1 ≤ lim) (hlim : lim < 2 ^ 64) : (q + 1).toNat = q.toNat + 1 :=
  unw_bv64_add_k 1 hle hlim

private theorem unw_bv64_sub_k {q : BitVec 64} (k : Nat) (hk : k < 2 ^ 64) (hle : k ≤ q.toNat) :
    (q - BitVec.ofNat 64 k).toNat = q.toNat - k := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [wt_bv64_ofNat hk]; exact hle)),
    wt_bv64_ofNat hk]

private theorem unw_and_80_of_c0 {x : BitVec 32} (h : (x &&& 0xC0000000#32) = 0#32) :
    (x &&& 0x80000000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x80000000#32) h
  rwa [BitVec.and_assoc, show (0xC0000000#32 &&& 0x80000000#32) = 0x80000000#32 by decide,
    BitVec.zero_and] at h1

private theorem unw_and_40_of_c0 {x : BitVec 32} (h : (x &&& 0xC0000000#32) = 0#32) :
    (x &&& 0x40000000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x40000000#32) h
  rwa [BitVec.and_assoc, show (0xC0000000#32 &&& 0x40000000#32) = 0x40000000#32 by decide,
    BitVec.zero_and] at h1

private theorem unw_wvec_bounds {h : FullHdr} {vs : ArrVals} {lit : Nat}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchBaseArrs vs)
    (hlit : lit < 2 * h.cur_vars.toNat) :
    2 * lit < vs.watch_vec.length ∧ 2 * lit + 1 < vs.watch_vec.length := by
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hlt := Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have h1 : 2 * (lit + 1) ≤ 2 * (2 * h.max_vars.toNat) :=
    Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_add, ← Nat.mul_assoc] at h1
  have h2 := hwv.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * lit + 1)) h1
  exact ⟨Nat.lt_trans (Nat.lt_succ_self _) h2, h2⟩

private theorem unw_vec_end_eqs {x y : BitVec 32} {off sz : Nat}
    (hx : x.toNat = off) (hy : y.toNat = sz) :
    BitVec.setWidth 64 x + BitVec.setWidth 64 y = BitVec.ofNat 64 (off + sz) ∧
    BitVec.setWidth 64 x + 1 = BitVec.ofNat 64 (off + 1) ∧ off + 1 < 2 ^ 64 := by
  have hx32 : off < 2 ^ 32 := hx ▸ x.isLt
  have hsum64 := Nat.lt_trans (Nat.add_lt_add hx32 (hy ▸ y.isLt))
    (by decide : 2 ^ 32 + 2 ^ 32 < 2 ^ 64)
  have ho1 := Nat.lt_trans (Nat.add_lt_add_right hx32 1) (by decide : 2 ^ 32 + 1 < 2 ^ 64)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ho1⟩
  · rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64, hx, hy,
      Nat.mod_eq_of_lt hsum64, wt_bv64_ofNat hsum64]
  · rw [BitVec.toNat_add, wt_bv32_setWidth64, hx, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt ho1, wt_bv64_ofNat ho1]

private theorem unw_mul4_eq (x : BitVec 64) : BitVec.ofNat 64 (4 * x.toNat) = x * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mul_comm]

private theorem unw_wstk_addrs (base : BitVec 64) {q : BitVec 64}
    (hp : (q + 2#64).toNat = q.toNat + 2) :
    base + BitVec.ofNat 64 (4 * q.toNat) = base + q * 4#64 ∧
    base + BitVec.ofNat 64 (4 * (q.toNat + 2)) = base + (q + 2#64) * 4#64 ∧
    base + BitVec.ofNat 64 (4 * (q.toNat + 4)) = base + ((q + 2#64) * 4#64 + 8#64) := by
  refine ⟨congrArg (base + ·) (unw_mul4_eq q),
    congrArg (base + ·) (by rw [← hp]; exact unw_mul4_eq (q + 2#64)), congrArg (base + ·) ?_⟩
  change BitVec.ofNat 64 (4 * ((q.toNat + 2) + 2)) = (q + 2#64) * 4#64 + 8#64
  rw [Nat.mul_add, ← hp, BitVec.ofNat_add, unw_mul4_eq (q + 2#64)]

private theorem unw_sub2_bounds {off sz p : Nat} (hp2 : off + 2 ≤ p) (hle : p ≤ off + sz) :
    2 ≤ p ∧ off ≤ p - 2 ∧ p - 2 ≤ off + sz ∧ (p - 2) + 2 = p ∧
    (p - 2) + 1 = p - 1 ∧ (p - 1) + 1 = p ∧ off < p ∧ p - 1 < off + sz := by
  have h2 := Nat.le_trans (Nat.le_add_left 2 off) hp2
  have hm2 := Nat.sub_add_cancel h2
  have hm1 := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) h2)
  have hm21 : (p - 2) + 1 = p - 1 := by
    have hc := congrArg (· - 1) hm2
    rwa [show (p - 2) + 2 = ((p - 2) + 1) + 1 from rfl, Nat.add_sub_cancel] at hc
  exact ⟨h2, unw_le_sub_of_add_le hp2, Nat.le_trans (Nat.sub_le p 2) hle, hm2, hm21, hm1,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.zero_lt_two) hp2,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (p - 1)) (hm1.symm ▸ hle)⟩

private theorem unw_idx4 {q len : Nat} (h5 : q + 5 < len) :
    q + 2 < len ∧ q + 3 < len ∧ q + 4 < len :=
  have h4 := Nat.lt_trans (Nat.lt_succ_self _) h5
  have h3 := Nat.lt_trans (Nat.lt_succ_self _) h4
  ⟨Nat.lt_trans (Nat.lt_succ_self _) h3, h3, h4⟩

/-! ## 1. Loop Invariants & Step Lemmas -/

private def UnwatchQPure (cv wlen : Nat) (dm : BitVec 64) (wvec wstk : List (BitVec 32))
    (lit cref : BitVec 32) (off sz : Nat) (q : BitVec 64) : Prop :=
  off ≤ q.toNat ∧ q.toNat ≤ off + sz ∧
  (q.toNat < off + sz →
    q.toNat + 2 ≤ off + sz ∧
    ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
      (∃ w0 w1 : BitVec 32,
        wstk[q.toNat]? = some w0 ∧ wstk[q.toNat + 1]? = some w1 ∧
        (w0 &&& 0x80000000#32) = 0#32 ∧ (w1 &&& 0x80000000#32) = 0#32) ∧
      (dm = 0#64 → alen < 2 ^ 30 → lit.toNat < 2 * cv → WatchBoundary wstk off sz q.toNat)) ∧
  ((cref &&& 0x40000000#32) = 0#32 → dm = 0#64 → lit.toNat < 2 * cv →
    (q.toNat < off + sz → wstk[q.toNat + 1]? = some cref) ∧
    (q.toNat = off + sz → ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk off sz, pr.2 ≠ cref))

private def UnwatchShiftInv (wstk0 : List (BitVec 32)) (off sz q0 : Nat)
    (q : BitVec 64) (wstk : List (BitVec 32)) : Prop :=
  off ≤ q0 ∧ q0 ≤ q.toNat ∧ (q + 2#64).toNat = q.toNat + 2 ∧ q.toNat + 2 ≤ off + sz ∧
  wstk.length = wstk0.length ∧
  (∀ idx, idx < q0 → wstk[idx]? = wstk0[idx]?) ∧
  (∀ idx, q0 ≤ idx → idx < q.toNat → wstk[idx]? = wstk0[idx + 2]?) ∧
  (∀ idx, q.toNat + 2 ≤ idx → idx < wstk0.length → wstk[idx]? = wstk0[idx]?)

private theorem unwatchShiftInv_init_bv (wstk0 : List (BitVec 32)) {off sz : Nat} {q0 : BitVec 64}
    (hq0 : off ≤ q0.toNat) (hq2 : q0.toNat + 2 ≤ off + sz) (hsz : off + sz ≤ wstk0.length)
    (hwc : wstk0.length < 2 ^ 64) :
    UnwatchShiftInv wstk0 off sz q0.toNat q0 wstk0 :=
  ⟨hq0, Nat.le_refl _, unw_bv64_add_k 2 (Nat.le_trans hq2 hsz) hwc, hq2, rfl,
    fun _ _ => rfl, fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
    fun _ _ _ => rfl⟩

private theorem unwatchShiftInv_step1 {wstk0 wstk : List (BitVec 32)} {off sz q0 : Nat}
    {q : BitVec 64} (hinv : UnwatchShiftInv wstk0 off sz q0 q wstk)
    (hlt : q.toNat + 2 < off + sz) (hsz : off + sz ≤ wstk0.length) (hwc : wstk0.length < 2 ^ 64) :
    UnwatchShiftInv wstk0 off sz q0 (q + 1#64)
      (wstk.set q.toNat
        (wstk[q.toNat + 2]'(hinv.2.2.2.2.1.symm ▸ Nat.lt_of_lt_of_le hlt hsz))) := by
  have hpl : q.toNat + 2 < wstk.length := hinv.2.2.2.2.1.symm ▸ Nat.lt_of_lt_of_le hlt hsz
  rcases hinv with ⟨h0, h1, _, _, hlen, hpre, hsh, hpost⟩
  have hql := Nat.lt_trans (Nat.lt_add_of_pos_right Nat.zero_lt_two) hpl
  have hq3_le : (q.toNat + 1) + 2 ≤ off + sz := Nat.succ_le_of_lt hlt
  have hq1 := unw_bv64_add_k 1
    (Nat.le_trans (Nat.le_add_right (q.toNat + 1) 2) (Nat.le_trans hq3_le hsz)) hwc
  have hp1 := unw_bv64_add_k 2 (hq1.symm ▸ Nat.le_trans hq3_le hsz) hwc
  have hwp := hpost (q.toNat + 2) (Nat.le_refl _) (Nat.lt_of_lt_of_le hlt hsz)
  refine ⟨h0, hq1.symm ▸ Nat.le_succ_of_le h1, hp1, hq1.symm ▸ hq3_le,
    (List.length_set ..).trans hlen,
    fun idx hi => by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h1)), hpre idx hi],
    fun idx hi1 hi2 => ?_, fun idx hi1 hi2 => ?_⟩
  · rw [hq1] at hi2
    rcases unw_lt_succ_or_eq hi2 with hlt_q | rfl
    · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt_q), hsh idx hi1 hlt_q]
    · rw [List.getElem?_set_self hql, ← List.getElem?_eq_getElem hpl, hwp]
  · rw [hq1] at hi1
    rw [List.getElem?_set_ne (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hi1)),
      hpost idx (Nat.le_trans (Nat.le_succ (q.toNat + 2)) hi1) hi2]

private theorem unwatchShiftInv_step2 {wstk0 wstk : List (BitVec 32)} {off sz q0 : Nat}
    {q : BitVec 64} (hinv : UnwatchShiftInv wstk0 off sz q0 q wstk)
    (hlt : q.toNat + 4 ≤ off + sz) (hsz : off + sz ≤ wstk0.length) (hwc : wstk0.length < 2 ^ 64)
    (hpl0 : q.toNat + 2 < wstk.length) (hpl1 : q.toNat + 3 < wstk.length) :
    let v0 := u32PairToU64 (wstk[q.toNat + 2]'hpl0) (wstk[q.toNat + 3]'hpl1)
    UnwatchShiftInv wstk0 off sz q0 (q + 2#64)
      ((wstk.set q.toNat (u64ToU32Lo v0)).set (q.toNat + 1) (u64ToU32Hi v0)) := by
  intro v0
  have s1 := unwatchShiftInv_step1 hinv
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.zero_lt_two) hlt) hsz hwc
  have hq1 : (q + 1#64).toNat = q.toNat + 1 := unw_bv64_add_k 1
    (Nat.le_trans (Nat.le_add_right (q.toNat + 1) 3) (Nat.le_trans hlt hsz)) hwc
  have s2 := unwatchShiftInv_step1 s1
    (by rw [hq1]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (q.toNat + 3)) hlt) hsz hwc
  have hq12 : (q + 1#64) + 1#64 = q + 2#64 := by rw [BitVec.add_assoc]; rfl
  have hne : q.toNat ≠ q.toNat + 1 + 2 :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3))
  simp only [hq12, hq1] at s2
  simp only [List.getElem_set_ne hne, v0, u64ToU32Lo_u32PairToU64,
    u64ToU32Hi_u32PairToU64] at s2 ⊢
  exact s2

private theorem unwatchShiftInv_step4 {wstk0 wstk : List (BitVec 32)} {off sz q0 : Nat}
    {q : BitVec 64} (hinv : UnwatchShiftInv wstk0 off sz q0 q wstk)
    (hlt : q.toNat + 6 ≤ off + sz) (hsz : off + sz ≤ wstk0.length) (hwc : wstk0.length < 2 ^ 64)
    (hpl3 : q.toNat + 5 < wstk.length) :
    let hidx := unw_idx4 hpl3
    let v0 := u32PairToU64 (wstk[q.toNat + 2]'hidx.1) (wstk[q.toNat + 3]'hidx.2.1)
    let v1 := u32PairToU64 (wstk[q.toNat + 4]'hidx.2.2) (wstk[q.toNat + 5]'hpl3)
    UnwatchShiftInv wstk0 off sz q0 (q + 4#64)
      ((((wstk.set q.toNat (u64ToU32Lo v0)).set (q.toNat + 1) (u64ToU32Hi v0)).set
        (q.toNat + 2) (u64ToU32Lo v1)).set (q.toNat + 3) (u64ToU32Hi v1)) := by
  intro hidx v0 v1
  have s1 := unwatchShiftInv_step2 hinv
    (Nat.le_trans (Nat.le_add_right (q.toNat + 4) 2) hlt) hsz hwc hidx.1 hidx.2.1
  have hq2 : (q + 2#64).toNat = q.toNat + 2 := hinv.2.2.1
  let wstk1 := (wstk.set q.toNat (u64ToU32Lo v0)).set (q.toNat + 1) (u64ToU32Hi v0)
  have hl1 : wstk1.length = wstk.length := by simp only [wstk1, List.length_set]
  have s2 := unwatchShiftInv_step2 (wstk := wstk1) s1 (by rw [hq2]; exact hlt) hsz hwc
    (by rw [hq2, hl1]; exact hidx.2.2) (by rw [hq2, hl1]; exact hpl3)
  have hq24 : (q + 2#64) + 2#64 = q + 4#64 := by rw [BitVec.add_assoc]; rfl
  have hne14 : q.toNat + 1 ≠ q.toNat + 2 + 2 :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3))
  have hne04 : q.toNat ≠ q.toNat + 2 + 2 :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 4))
  have hne15 : q.toNat + 1 ≠ q.toNat + 2 + 3 :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 4))
  have hne05 : q.toNat ≠ q.toNat + 2 + 3 :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 5))
  dsimp only [wstk1] at s2
  simp only [hq24, hq2] at s2
  simp only [List.getElem_set_ne hne14, List.getElem_set_ne hne04, List.getElem_set_ne hne15,
    List.getElem_set_ne hne05, v0, v1, u64ToU32Lo_u32PairToU64, u64ToU32Hi_u32PairToU64] at s2 ⊢
  exact s2

/-! ## 2. Postcondition & Scan Helpers -/

private def UnwatchLargePost (hp : BitVec 64) (lit cref : BitVec 32) (h : FullHdr)
    (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post []) : Prop :=
  ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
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
    (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' → Q () m'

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
    (hQ : UnwatchLargePost hp lit cref h vs R Q) : Q () m := by
  have hcfg : h.CfgEq (h.set_wusable h.wusable) := rfl
  have hself : h.set_wusable h.wusable = h := rfl
  refine hQ vs.watch_vec vs.watch_stk h.wusable m
    (wt_arrLensOk_set (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
      (by rw [expectedArrLen_congr_hdr hcfg .watch_vec]
          exact wt_arrLensOk_get hlen (a := .watch_vec) (by decide)))
      (by rw [expectedArrLen_congr_hdr hcfg .watch_stk]
          exact wt_arrLensOk_get hlen (a := .watch_stk) (by decide)))
    hlay (fun _ _ _ hmw => hmw) (fun _ _ _ _ _ _ _ _ => .refl _) hnoop_cr ?_
  rwa [wt_arrSet_watchBaseArrs, hself]

private theorem unwatchLarge_scan_occ_hit {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {off sz : Nat} {pf : BitVec 64} {lit cref : BitVec 32}
    (hfast : (cref &&& 0x40000000#32) ≠ 0#32)
    (hpf_ge : off + 1 ≤ pf.toNat) (hpf_lt : pf.toNat < off + sz)
    (hpf_w : pf.toNat < wstk.length) (hpf1_w : pf.toNat - 1 < wstk.length)
    (hoff_eq : off = watchOff wvec lit.toNat) (hsz_eq : sz = watchSize wvec lit.toNat)
    (hw0 : ((wstk[pf.toNat - 1]'hpf1_w) &&& 0xC0000000#32) = 0x40000000#32)
    (hw1 : wstk[pf.toNat]'hpf_w = (cref &&& 0x3FFFFFFF#32)) :
    UnwatchQPure cv wlen dm wvec wstk lit cref off sz (pf - 1#64) := by
  have h1_le := Nat.le_trans (Nat.le_add_left 1 off) hpf_ge
  have hpf1 := unw_bv64_sub_k 1 (by decide) h1_le
  have hm1_add1 := Nat.sub_add_cancel h1_le
  have hoff_le := unw_le_sub_of_add_le hpf_ge
  have hm1_lt := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpf_lt
  have hw0_at : wstk[(pf - 1#64).toNat]? = some (wstk[pf.toNat - 1]'hpf1_w) := by
    rw [hpf1, List.getElem?_eq_getElem hpf1_w]
  refine ⟨hpf1.symm ▸ hoff_le, hpf1.symm ▸ Nat.le_of_lt hm1_lt,
    fun _ => ⟨by rw [hpf1, show pf.toNat - 1 + 2 = (pf.toNat - 1 + 1) + 1 from rfl, hm1_add1]
                 exact Nat.succ_le_of_lt hpf_lt,
      fun F_cur alen ar hmw => ⟨?_, ?_⟩⟩,
    fun hcr => absurd hcr hfast⟩
  · refine ⟨wstk[pf.toNat - 1]'hpf1_w, cref &&& 0x3FFFFFFF#32, hw0_at, ?_,
      wt_bv32_and_8000_of_4000 hw0, wt_bv32_and_3fff_nonbin cref⟩
    rw [hpf1, hm1_add1, List.getElem?_eq_getElem hpf_w, hw1]
  · intro hdm hal_lt hlit_lt
    simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
    subst hoff_eq hsz_eq
    exact watchSliceOk_boundary_of_bit30 (arenaClauseRefs_lt_of_lt hal_lt)
      (hmw.slices lit.toNat hlit_lt) (hpf1.symm ▸ hoff_le) (hpf1.symm ▸ hm1_lt) hw0_at hw0

private theorem unwatchLarge_scan_bwd_hit {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {off sz : Nat} {pb : BitVec 64} {lit cref : BitVec 32}
    (hpb_ge : off + 2 ≤ pb.toNat) (hpb_le : pb.toNat ≤ off + sz)
    (hpb1_w : pb.toNat - 1 < wstk.length) (hcref_nb : (cref &&& 0x80000000#32) = 0#32)
    (hw1 : wstk[pb.toNat - 1]'hpb1_w = cref)
    (hbd : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat) :
    UnwatchQPure cv wlen dm wvec wstk lit cref off sz (pb - 2#64) := by
  obtain ⟨h2, hoff_le, hm2_le, hm2_add2, hm2_add1, _, hoff_lt, _⟩ := unw_sub2_bounds hpb_ge hpb_le
  have hpb2 := unw_bv64_sub_k 2 (by decide) h2
  have hq1 : wstk[(pb - 2#64).toNat + 1]? = some cref := by
    rw [hpb2, hm2_add1, List.getElem?_eq_getElem hpb1_w, hw1]
  have hm2_lt :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.zero_lt_two) (hm2_add2.symm ▸ hpb_le)
  refine ⟨hpb2.symm ▸ hoff_le, hpb2.symm ▸ hm2_le,
    fun _ => ⟨by rw [hpb2, hm2_add2]; exact hpb_le, fun F_cur alen ar hmw => ?_⟩,
    fun _ _ _ => ⟨fun _ => hq1, fun h => absurd (hpb2 ▸ h ▸ hm2_lt) (Nat.lt_irrefl _)⟩⟩
  rcases watchBoundary_prev (hbd F_cur alen ar hmw) hoff_lt with
    ⟨w0, hw0, hbin, _⟩ | ⟨w0, cr, _, hw0, hw1', h0nb, hlt, _⟩
  · rw [List.getElem?_eq_getElem hpb1_w, hw1] at hw0; cases hw0; exact absurd hcref_nb hbin
  · exact ⟨⟨w0, cr, by rwa [hpb2], by rwa [hpb2, hm2_add1],
      h0nb, wt_bv32_and_8000_of_lt hlt⟩, fun _ _ _ => by rwa [hpb2]⟩

private theorem unwatchLarge_bwd_step_pairs {wstk : List (BitVec 32)} {off sz p : Nat}
    {cref : BitVec 32} (hp2 : off + 2 ≤ p) (hp_le : p ≤ off + sz)
    (hwidx : p - 1 < wstk.length) (hne : wstk[p - 1]'hwidx ≠ cref)
    (hbd : WatchBoundary wstk off sz p)
    (hpost : ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk p (off + sz - p), pr.2 ≠ cref) :
    ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk (p - 2 + ((wstk[p - 1]'hwidx) >>> 31#32).toNat)
      (off + sz - (p - 2 + ((wstk[p - 1]'hwidx) >>> 31#32).toNat)), pr.2 ≠ cref := by
  obtain ⟨_, _, _, hm2_add2, hm2_add1, hm1_add1, hoff_lt, _⟩ := unw_sub2_bounds hp2 hp_le
  rcases watchBoundary_prev hbd hoff_lt with
    ⟨w0, hw0, hbin, _⟩ | ⟨w0, cref', _, hw0, hw1, hlg, hlt', _⟩
  · have hweq : w0 = wstk[p - 1]'hwidx := by
      have hs := List.getElem?_eq_getElem hwidx; rw [hw0] at hs; cases hs; rfl
    have hrem1 : off + sz - (p - 1) = (off + sz - p) + 1 := by
      have heq : (p - 1) + ((off + sz - p) + 1) = off + sz := by
        rw [← Nat.add_assoc, Nat.add_right_comm (p - 1) _ 1, hm1_add1, Nat.add_comm,
          Nat.sub_add_cancel hp_le]
      have hr := Nat.add_sub_cancel_left (p - 1) ((off + sz - p) + 1); rwa [heq] at hr
    rw [wt_bv32_ushr31_of_bin (hweq ▸ hbin), show (1#32 : BitVec 32).toNat = 1 from rfl,
      hm2_add1, hrem1, arenaWatchLargePairs_succ]
    simp only [hw0, Option.getD_some, hbin, ↓reduceIte, hm1_add1]; exact hpost
  · have hweq : cref' = wstk[p - 1]'hwidx := by
      have hs := List.getElem?_eq_getElem hwidx; rw [hw1] at hs; cases hs; rfl
    have hrem2 : off + sz - (p - 2) = (off + sz - p + 1) + 1 := by
      have heq : (p - 2) + ((off + sz - p + 1) + 1) = off + sz := by
        change (p - 2) + ((off + sz - p) + 2) = off + sz
        rw [← Nat.add_assoc, Nat.add_right_comm (p - 2) _ 2, hm2_add2, Nat.add_comm,
          Nat.sub_add_cancel hp_le]
      have hr := Nat.add_sub_cancel_left (p - 2) ((off + sz - p + 1) + 1); rwa [heq] at hr
    rw [wt_bv32_ushr31_of_nonbin (hweq ▸ wt_bv32_and_8000_of_lt hlt'),
      show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, hrem2, arenaWatchLargePairs_succ]
    simp only [hm2_add1, hw0, Option.getD_some, hlg, ↓reduceIte, hw1, List.mem_cons]
    rintro pr (rfl | hm)
    · exact hweq ▸ hne
    · rw [hm2_add2] at hm; exact hpost pr hm

private theorem unwatchLarge_end_pairs {wstk : List (BitVec 32)} {off sz p : Nat}
    {cref : BitVec 32} (hp_ge : off ≤ p) (hlt : ¬ off + 2 ≤ p)
    (hbd : WatchBoundary wstk off sz p)
    (hpost : ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk p (off + sz - p), pr.2 ≠ cref) :
    ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk off sz, pr.2 ≠ cref := by
  have hble := watchBoundary_le hbd
  rcases Nat.eq_or_lt_of_le hp_ge with rfl | hgt
  · simpa using hpost
  · rcases watchBoundary_prev hbd hgt with ⟨w0, hw0, hbin, _⟩ | ⟨_, _, hge2, _⟩
    · have hp1 := Nat.le_antisymm (Nat.le_of_lt_succ (unw_lt_of_not_le hlt)) (Nat.succ_le_of_lt hgt)
      subst hp1
      have hw0' : wstk[off]? = some w0 := by simpa using hw0
      cases hsz : sz with
      | zero => rw [hsz, Nat.add_zero] at hble; exact absurd hble.2 (Nat.not_succ_le_self off)
      | succ r' =>
        rw [arenaWatchLargePairs_succ, hw0', Option.getD_some, ite_eq_right hbin]
        have hsub : off + (r' + 1) - (off + 1) = r' := by
          rw [Nat.add_comm r' 1, ← Nat.add_assoc, Nat.add_sub_cancel_left]
        simpa only [hsz, hsub] using hpost
    · exact absurd hge2 hlt

private theorem unwatchLarge_bwd_addr (pb : BitVec 64) (off sz : Nat) (w : BitVec 32)
    (hpb_ge2 : off + 2 ≤ pb.toNat) (hpb_le : pb.toNat ≤ off + sz) :
    ((pb - 2) + BitVec.setWidth 64 (w >>> (31 : Nat))).toNat =
      pb.toNat - 2 + (w >>> 31#32).toNat ∧
    ((pb - 2) + BitVec.setWidth 64 (w >>> (31 : BitVec 32))).toNat =
      pb.toNat - 2 + (w >>> 31#32).toNat ∧
    pb.toNat - 2 + (w >>> 31#32).toNat < pb.toNat ∧
    off ≤ pb.toNat - 2 + (w >>> 31#32).toNat ∧
    pb.toNat - 2 + (w >>> 31#32).toNat ≤ off + sz := by
  obtain ⟨h2, hoff_le, _, hm2_add2, _, _, _, _⟩ := unw_sub2_bounds hpb_ge2 hpb_le
  have hsh : w >>> (31 : Nat) = w >>> 31#32 := (BitVec.ushiftRight_eq' w 31#32).symm
  have hlt_pb : pb.toNat - 2 + (w >>> 31#32).toNat < pb.toNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (wt_bv32_ushr31_le1 w) _)
      (hm2_add2 ▸ Nat.lt_succ_self (pb.toNat - 2 + 1))
  have hlt64 := Nat.lt_trans hlt_pb pb.isLt
  have hsub2 : (pb - 2 : BitVec 64).toNat = pb.toNat - 2 := unw_bv64_sub_k 2 (by decide) h2
  have ha2 : ((pb - 2) + BitVec.setWidth 64 (w >>> (31 : BitVec 32))).toNat =
      pb.toNat - 2 + (w >>> 31#32).toNat := by
    rw [BitVec.toNat_add, hsub2, wt_bv32_setWidth64,
      show w >>> (31 : BitVec 32) = w >>> 31#32 from rfl, Nat.mod_eq_of_lt hlt64]
  exact ⟨by rw [hsh]; exact ha2, ha2, hlt_pb, Nat.le_trans hoff_le (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_of_lt hlt_pb) hpb_le⟩

private theorem unwatchLarge_end_qinv {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {lit cref : BitVec 32} {off sz : Nat} {pb : BitVec 64}
    (hsz_lt : off + sz < 2 ^ 64) (hpb_ge : off ≤ pb.toNat) (hnot_lt : ¬ off + 2 ≤ pb.toNat)
    (hbd_fn : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat)
    (hpost_p : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk pb.toNat (off + sz - pb.toNat), pr.2 ≠ cref) :
    UnwatchQPure cv wlen dm wvec wstk lit cref off sz (BitVec.ofNat 64 (off + sz)) := by
  have hof := wt_bv64_ofNat hsz_lt
  refine ⟨hof.symm ▸ Nat.le_add_right off sz, hof.symm ▸ Nat.le_refl _,
    fun hlt => absurd (hof ▸ hlt) (Nat.lt_irrefl _),
    fun _ hdm _ => ⟨fun h => absurd (hof ▸ h) (Nat.lt_irrefl _), fun _ F_cur alen ar hw => by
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
  have hof := wt_bv64_ofNat hsz_lt
  refine ⟨hof.symm ▸ Nat.le_add_right off sz, hof.symm ▸ Nat.le_refl _,
    fun F_cur alen ar hmw => ?_,
    fun _ _ _ _ _ pr hm => by
      rw [hof, Nat.sub_self] at hm; simp [Spec.Arena.arenaWatchLargePairs] at hm⟩
  rw [hof]
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
  · simpa only [hoff, hsz] using watchSliceOk_boundary_end (hmw.slices lit.toNat hlit_lt)
  · simpa only [hoff, hsz] using denseWatchSliceOk_boundary_end (hmw.slices lit.toNat hlit_lt)

private theorem unwatchLarge_bwd_step_inv {cv wlen : Nat} {dm : BitVec 64}
    {wvec wstk : List (BitVec 32)} {cref : BitVec 32} {off sz : Nat} {pb : BitVec 64}
    (hpb_le : pb.toNat ≤ off + sz) (hpb1_w : pb.toNat - 1 < wstk.length)
    (hc : off + 2 ≤ pb.toNat) (hne_w : wstk[pb.toNat - 1]'hpb1_w ≠ cref)
    (hbd_fn : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk → WatchBoundary wstk off sz pb.toNat)
    (hpost_p : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk pb.toNat (off + sz - pb.toNat), pr.2 ≠ cref) :
    let w := wstk[pb.toNat - 1]'hpb1_w
    let x1 := (pb - 2 + BitVec.setWidth 64 (w >>> (31 : Nat))).toNat
    let x2 := (pb - 2 + BitVec.setWidth 64 (w >>> (31 : BitVec 32))).toNat
    (off ≤ x1 ∧ x1 ≤ off + sz ∧
      (∀ F_cur alen ar, ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
        WatchBoundary wstk off sz x1) ∧
      (∀ F_cur alen ar, dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
        ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk x1 (off + sz - x1), pr.2 ≠ cref)) ∧
    (off ≤ x2 ∧ x2 ≤ off + sz ∧
      (∀ F_cur alen ar, ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
        WatchBoundary wstk off sz x2) ∧
      (∀ F_cur alen ar, dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
        ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk x2 (off + sz - x2), pr.2 ≠ cref)) := by
  intro w x1 x2
  obtain ⟨haddr1, haddr2, _, hx_ge, hx_le⟩ := unwatchLarge_bwd_addr pb off sz w hc hpb_le
  have hx_eq : x1 = x2 := haddr1.trans haddr2.symm
  have h2 : off ≤ x2 ∧ x2 ≤ off + sz ∧
      (∀ F_cur alen ar, ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk →
        WatchBoundary wstk off sz x2) ∧
      (∀ F_cur alen ar, dm = 0#64 → WatchesInv F_cur cv alen wlen ar wvec wstk →
        ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk x2 (off + sz - x2), pr.2 ≠ cref) := by
    refine ⟨by dsimp only [x2]; rwa [haddr2], by dsimp only [x2]; rwa [haddr2], ?_, ?_⟩
    · intro F_cur alen ar hmw; dsimp only [x2]; rw [haddr2]
      exact watchBoundary_bwd_step hc hpb1_w (hbd_fn F_cur alen ar hmw)
    · intro F_cur alen ar hdm hw; dsimp only [x2]; rw [haddr2]
      have hmw : ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk := by
        simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
      exact unwatchLarge_bwd_step_pairs hc hpb_le hpb1_w hne_w (hbd_fn F_cur alen ar hmw)
        (hpost_p F_cur alen ar hdm hw)
  exact ⟨hx_eq ▸ h2, h2⟩

private theorem unwatchLarge_small_slice_no_large {h : FullHdr} {vs : ArrVals}
    {lit cref : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length)
    (hc : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat < 2) :
    ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
        (watchSize vs.watch_vec lit.toNat), pr.2 ≠ cref := by
  intro F_cur alen ar hw
  have hsz1 : watchSize vs.watch_vec lit.toNat < 2 := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]; exact hc
  obtain ⟨sz_n, hsz_eq, hws⟩ : ∃ sz_n, watchSize vs.watch_vec lit.toNat = sz_n ∧
      WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
        (watchOff vs.watch_vec lit.toNat) sz_n := ⟨_, rfl, hw.slices lit.toNat hlit⟩
  cases hws with
  | empty => rw [hsz_eq]; rintro _ hmem; simp [Spec.Arena.arenaWatchLargePairs] at hmem
  | @bin _ rem1 w0' hw0' hfl' =>
    rw [hsz_eq] at hsz1 ⊢
    have hr0 : rem1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hsz1))
    subst hr0
    rw [show (0 + 1 : Nat) = 1 from rfl, arenaWatchLargePairs_succ, hw0',
      Option.getD_some, ite_eq_right hfl']
    rintro _ hmem; simp [Spec.Arena.arenaWatchLargePairs] at hmem
  | @large _ rem1 =>
    rw [hsz_eq] at hsz1
    exact False.elim (unw_not_lt_of_le (Nat.le_add_left 2 rem1) hsz1)

private theorem unwatchLarge_tail_end_post {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post []} {hp : BitVec 64} {lit cref : BitVec 32}
    {m_end : Mem 64} {q0 qF : BitVec 64} {wstkF pk1 pk2 pk3 : List (BitVec 32)}
    (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (h2l : 2 * lit.toNat < vs.watch_vec.length) (h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length)
    (hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = watchOff vs.watch_vec lit.toNat)
    (hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = watchSize vs.watch_vec lit.toNat)
    (hsz_ge2 : 2 ≤ watchSize vs.watch_vec lit.toNat)
    (hqinv : UnwatchQPure h.cur_vars.toNat h.wlen.toNat h.dense_mode
      vs.watch_vec vs.watch_stk lit cref
      (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) q0)
    (hq0_lt : q0.toNat < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hinvF : UnwatchShiftInv vs.watch_stk (watchOff vs.watch_vec lit.toNat)
      (watchSize vs.watch_vec lit.toNat) q0.toNat qF wstkF)
    (hpF : (qF + 2#64).toNat = watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hpk1 : pk1 = wstkF.set (vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 2) 0xFFFFFFFF#32)
    (hpk2 : pk2 = pk1.set (vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 1) 0xFFFFFFFF#32)
    (hpk3 : pk3 = vs.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.setWidth 32 (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 2#64)))
    (hm_end : (Eq ((h.set_wusable (h.wusable + 2#64)).toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec pk3 ⋆ array (t := i32) h.watch_stk pk2) ⋆ R) m_end)
    (hQ : UnwatchLargePost hp lit cref h vs R Q) : Q () m_end := by
  let off := watchOff vs.watch_vec lit.toNat
  let sz := watchSize vs.watch_vec lit.toNat
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  have hbd_lit := hlay.bounds lit.toNat hlit
  have hq0_ge : off ≤ q0.toNat := hqinv.1
  obtain ⟨hq0_2, hq0_mw⟩ := hqinv.2.2.1 hq0_lt
  rcases hinvF with ⟨_, hq0_qF, hqF_p, _, hlen_s, hpre_s, hsh_s, hpost_s⟩
  have hqF_end : qF.toNat + 2 = off + sz := hqF_p.symm.trans hpF
  have hidx2 : vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 2 = qF.toNat := by
    rw [hoff_eq, hsz_eq, Nat.add_comm sz off]; change off + sz - 2 = qF.toNat
    rw [← hqF_end, Nat.add_sub_cancel]
  have hidx1 : vs.watch_vec[2 * lit.toNat + 1].toNat +
      vs.watch_vec[2 * lit.toNat].toNat - 1 = qF.toNat + 1 := by
    rw [hoff_eq, hsz_eq, Nat.add_comm sz off]; change off + sz - 1 = qF.toNat + 1
    rw [← hqF_end]; exact Nat.add_sub_cancel (qF.toNat + 1) 1
  have hsz32 : sz < 2 ^ 32 := by dsimp only [sz]; rw [← hsz_eq]; exact BitVec.isLt _
  have hsz_lt32 : sz - 2 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le sz 2) hsz32
  have hsz2 : BitVec.setWidth 32
      (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 2#64) =
      BitVec.ofNat 32 (sz - 2) := by
    have hsub64 : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 2#64).toNat =
        sz - 2 := by
      rw [unw_bv64_sub_k 2 (by decide) (by rw [wt_bv32_setWidth64, hsz_eq]; exact hsz_ge2),
        wt_bv32_setWidth64, hsz_eq]
    apply BitVec.eq_of_toNat_eq
    rw [wt_bv64_setWidth32 (hsub64.symm ▸ hsz_lt32), hsub64, wt_bv32_ofNat hsz_lt32]
  have hwstk'_eq : pk2 = (wstkF.set qF.toNat 0xFFFFFFFF#32).set (qF.toNat + 1) 0xFFFFFFFF#32 := by
    rw [hpk2, hpk1, hidx2, hidx1]
  have hwvec'_eq : pk3 = vs.watch_vec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 2)) := by
    rw [hpk3, hsz2]
  have hws'_len : pk2.length = h.wcap.toNat := by simp [hwstk'_eq, hlen_s, hws_len]
  have hwv'_len : pk3.length = 4 * h.max_vars.toNat := by simp [hwvec'_eq, hwv_len]
  let h' := h.set_wusable (h.wusable + 2#64)
  have hcfg : h.CfgEq h' := rfl
  have hlen' : ArrLensOk h' watchBaseArrs ((vs.set .watch_vec pk3).set .watch_stk pk2) :=
    wt_arrLensOk_set
      (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
        (by rw [expectedArrLen_congr_hdr hcfg .watch_vec]
            simpa [arrset_simp, Val] using hwv'_len))
      (by rw [expectedArrLen_congr_hdr hcfg .watch_stk]
          simpa [arrset_simp, Val] using hws'_len)
  have hout : ∀ idx, idx < off ∨ off + sz ≤ idx → pk2[idx]? = vs.watch_stk[idx]? :=
      fun idx hidx => by
    rcases hidx with hi | hi
    · have hi0 := Nat.lt_of_lt_of_le hi hq0_ge
      have hiq := Nat.lt_of_lt_of_le hi0 hq0_qF
      rw [hwstk'_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hiq)),
        List.getElem?_set_ne (Nat.ne_of_gt hiq)]
      exact hpre_s idx hi0
    · have hge2 : qF.toNat + 2 ≤ idx := hqF_end.symm ▸ hi
      have hgt1 := Nat.lt_of_succ_le hge2
      rw [hwstk'_eq, List.getElem?_set_ne (Nat.ne_of_lt hgt1),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) hgt1))]
      match Nat.lt_or_ge idx vs.watch_stk.length with
      | .inl hlt => exact hpost_s idx hge2 hlt
      | .inr hge => rw [List.getElem?_eq_none (hlen_s.symm ▸ hge), List.getElem?_eq_none hge]
  have hpre' : ∀ idx, off ≤ idx → idx < q0.toNat → pk2[idx]? = vs.watch_stk[idx]? :=
      fun idx _ hi2 => by
    have hiq := Nat.lt_of_lt_of_le hi2 hq0_qF
    rw [hwstk'_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hiq)),
      List.getElem?_set_ne (Nat.ne_of_gt hiq), hpre_s idx hi2]
  have hsh' : ∀ idx, q0.toNat ≤ idx → idx < off + sz - 2 → pk2[idx]? = vs.watch_stk[idx + 2]? :=
      fun idx hi1 hi2 => by
    have hiq : idx < qF.toNat := by rwa [← hqF_end, Nat.add_sub_cancel] at hi2
    rw [hwstk'_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hiq)),
      List.getElem?_set_ne (Nat.ne_of_gt hiq), hsh_s idx hi1 hiq]
  have hlay_fn : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat
        (vs.watch_vec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 2))) pk2 := fun hlay_in =>
    wt_watchStackLayout_erase_slice hlay_in hlit h2l1 hsz_ge2 hq0_ge hq0_2 hout hpre' hsh'
  have hoff_self : watchOff pk3 lit.toNat = off := by
    rw [hwvec'_eq]; exact watchOff_set_size_self _
  have hsz_self : watchSize pk3 lit.toNat = sz - 2 := by
    rw [hwvec'_eq, watchSize_set_size_self h2l1, wt_bv32_ofNat hsz_lt32]
  refine hQ pk3 pk2 (h.wusable + 2#64) m_end hlen' (by rw [hwvec'_eq]; exact hlay_fn hlay)
    (fun F_cur alen ar hmw => ?_) (fun hdm F_cur alen ar hal_lt hw l hl => ?_)
    (fun _ hcr hdm F_cur alen ar hal_lt hw hnd pr hmem => ?_) ?_
  · obtain ⟨⟨w0, w1, hw0, hw1, hw0_nb, hw1_nb⟩, _⟩ := hq0_mw F_cur alen ar hmw
    rw [hwvec'_eq]
    exact wt_modeWatchesInv_erase_slice hlit h2l1 hbd_lit hsz_ge2 hout hlay_fn
      (fun _ _ _ hs => watchSliceOk_erase2 hq0_ge hq0_2 hw0 hw0_nb hw1 hw1_nb hpre' hsh' hs)
      (fun _ _ _ hds => denseWatchSliceOk_erase2 hq0_ge hq0_2 hw0 hw0_nb hw1 hw1_nb hpre' hsh' hds)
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
      · have hd := hw.layout.disjoint l lit.toNat hl hlit hle (Nat.pos_of_ne_zero hszl)
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hsz_ge2)
        rw [arenaWatchLargePairs_congr_slice (w2 := vs.watch_stk) fun k hk =>
          hout (watchOff vs.watch_vec l + k) (by
            rcases hd with h1 | h2
            · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h1)
            · exact Or.inr (Nat.le_trans h2 (Nat.le_add_right _ k)))]
        exact .refl _
  · have hmw : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk := by simp only [ModeWatchesInv, hdm, ↓reduceIte]; exact hw
    obtain ⟨⟨w0, w1, hw0, hw1, hw0_nb, _⟩, hbd_q⟩ := hq0_mw F_cur alen ar hmw
    have h1_cref := (hqinv.2.2.2 (unw_and_40_of_c0 hcr) hdm hlit).1 hq0_lt
    rw [hw1] at h1_cref; cases h1_cref
    obtain ⟨pre, post, h_orig, h_new⟩ := arenaWatchLargePairs_erase2 (hw.slices lit.toNat hlit)
      (hbd_q hdm hal_lt hlit) hq0_2 hw0 hw1 hw0_nb hpre' hsh'
    rw [hoff_self, hsz_self, h_new] at hmem; rw [h_orig] at hnd
    simp only [List.map_append, List.map_cons, List.nodup_append] at hnd
    intro heq
    have hin : cref.toNat ∈ (pre ++ post).map (·.2.toNat) :=
      List.mem_map.mpr ⟨pr, hmem, congrArg BitVec.toNat heq⟩
    rw [List.map_append, List.mem_append] at hin
    rcases hin with hpre_in | hpost_in
    · exact hnd.2.2 _ hpre_in _ (by simp) rfl
    · exact (List.nodup_cons.mp hnd.2.1).1 hpost_in
  · rw [wt_arrSet_watchBaseArrs]
    have h1 : h'.watch_vec = h.watch_vec := rfl
    have h2 : h'.watch_stk = h.watch_stk := rfl
    have h3 : ((vs.set .watch_vec pk3).set .watch_stk pk2).watch_vec = pk3 := rfl
    have h4 : ((vs.set .watch_vec pk3).set .watch_stk pk2).watch_stk = pk2 := rfl
    rw [h1, h2, h3, h4]; simpa only [sep_assoc] using hm_end

private def UnwShiftTail (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆ R

/-! ## 3. Top-Level WP Theorem -/

/-- WP soundness proof for `kissat_unwatch_large` against `Spec.Watch.unwatchLargeSpec`. -/
public theorem kissat_unwatch_large_wp (Γ : Env) :
    ∀ a m Q X, unwatchLargeSpec a m Q X → Func.wp Γ kissat_unwatch_large_body a m Q X := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm, hQ⟩
  change UnwatchLargePost hp lit cref h vs R Q at hQ
  rw [wt_arrSet_watchBaseArrs] at hm
  have hmv := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmv hwc
  have hcv := hb.cur_vars_le; have hwl := hb.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact unwatchLarge_noop hlen hlay
          (fun hlt => absurd hlt (unw_not_lt_of_le (by assumption))) hm hQ
    · ftactic =>
        exact unwatchLarge_noop hlen hlay
          (fun _ hcr => absurd (unw_and_80_of_c0 hcr) (by assumption)) hm hQ
    · ftactic =>
        refine unwatchLarge_noop hlen hlay (fun hlit' _ _ _ _ _ _ hw _ =>
          unwatchLarge_small_slice_no_large hlit' (unw_wvec_bounds hb hlen hlit').2
            (by assumption) _ _ _ hw) hm hQ
    · ftactic =>
        rename_i hlit_lt hcref_nb
        obtain ⟨h2l, h2l1⟩ := unw_wvec_bounds hb hlen hlit_lt
        have hsz_ge2 : 2 ≤ (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by assumption
        let off := watchOff vs.watch_vec lit.toNat
        let sz := watchSize vs.watch_vec lit.toNat
        have hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off := by
          unfold off watchOff; rw [List.getElem?_eq_getElem h2l, Option.getD_some]
        have hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz := by
          unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
        have hsz_ge2' : 2 ≤ sz := hsz_eq ▸ hsz_ge2
        have hbd : off + sz ≤ h.wlen.toNat := hlay.bounds lit.toNat hlit_lt
        have hsz_le : off + sz ≤ vs.watch_stk.length := hws_len ▸ Nat.le_trans hbd hwl
        have hws_lt64 : vs.watch_stk.length < 2 ^ 64 :=
          Nat.lt_trans (hws_len ▸ wt_watchHdrBounds_wcap_lt32 hb) (by decide)
        have hend_lt64 : off + sz < 2 ^ 64 := Nat.lt_of_le_of_lt hsz_le hws_lt64
        obtain ⟨hend_eq, hoff1_eq, hoff1_lt64⟩ := unw_vec_end_eqs hoff_eq hsz_eq
        refine wp_join_state1 (fun q : BitVec 64 => q)
          (fun q m' => m' = m ∧ UnwatchQPure h.cur_vars.toNat h.wlen.toNat h.dense_mode
            vs.watch_vec vs.watch_stk lit cref off sz q) ?_ ?_
        · rintro Js q0 m' ⟨hm'_eq, hqinv⟩
          rw [hm'_eq]; clear hm'_eq m'; rw [Blocks.get_here]; dsimp only; clear Js
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine unwatchLarge_noop hlen hlay (fun _ hcr hdm F_cur alen ar _ hw _ => by
                  have hc : vs.watch_vec[2 * lit.toNat].toNat +
                      vs.watch_vec[2 * lit.toNat + 1].toNat ≤ q0.toNat := by assumption
                  rw [hoff_eq, hsz_eq] at hc
                  exact (hqinv.2.2.2 (unw_and_40_of_c0 hcr) hdm hlit_lt).2
                    (Nat.le_antisymm hqinv.2.1 hc) F_cur alen ar hw) hm hQ
            · ftactic =>
                clear hend_eq hoff1_eq hoff1_lt64 hend_lt64 hcref_nb hb
                have hc_q0 : q0.toNat < vs.watch_vec[2 * lit.toNat].toNat +
                    vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                have hq0_lt : q0.toNat < off + sz := by rwa [hoff_eq, hsz_eq] at hc_q0
                clear hc_q0
                have hinv0 := unwatchShiftInv_init_bv vs.watch_stk hqinv.1
                  (hqinv.2.2.1 hq0_lt).1 hsz_le hws_lt64
                refine wp_join_state
                  (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                  (fun st mL => UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 st.2 ∧
                    (array (t := i32) h.watch_stk st.2 ⋆ UnwShiftTail hp h vs R) mL) ?_ ?_
                · rintro Js₂ ⟨q₁, wstk₁⟩ m₁ ⟨hinv₁, hm₁⟩
                  clear hm hinv0; dsimp only at hinv₁ hm₁
                  rw [Blocks.get_here]; dsimp only; clear Js₂
                  refine wp_while_state (ts := [i64, i64])
                    (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                    (fun st => off + sz - (st.1 + 2#64).toNat)
                    (fun st mL => UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 st.2 ∧
                      (array (t := i32) h.watch_stk st.2 ⋆ UnwShiftTail hp h vs R) mL)
                    (fun _ hL => hL (q₁, wstk₁) m₁ ⟨hinv₁, hm₁⟩) ?_
                  clear q₁ wstk₁ m₁ hinv₁ hm₁
                  rintro L ⟨qL, wstkL⟩ mL ⟨hinvL, hmL⟩ hL
                  dsimp only at hinvL hmL
                  have hqL_p : (qL + 2#64).toNat = qL.toNat + 2 := hinvL.2.2.1
                  have hqL_le : (qL + 2#64).toNat ≤ off + sz := hqL_p.symm ▸ hinvL.2.2.2.1
                  have hwsL_len : wstkL.length = vs.watch_stk.length := hinvL.2.2.2.2.1
                  rw [Blocks.get_here]; dsimp only
                  by_cases hlt4 : (qL + 2#64).toNat + 4 ≤ off + sz
                  · clear hQ hqinv hq0_lt hlen hlay hwl hbd hsz_ge2 hsz_ge2'
                    have hlt6 : qL.toNat + 6 ≤ off + sz := by rwa [hqL_p] at hlt4
                    have hql5 : qL.toNat + 5 < wstkL.length :=
                      hwsL_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                        (Nat.le_trans hlt6 hsz_le)
                    obtain ⟨hql2, hql3, hql4⟩ := unw_idx4 hql5
                    obtain ⟨ha0, ha1, ha2⟩ := unw_wstk_addrs h.watch_stk hqL_p
                    rw [wt_array32_focus_3pairs h.watch_stk wstkL hql5, ha0, ha1, ha2] at hmL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m' hm'
                        let v0 := u32PairToU64 (wstkL[qL.toNat + 2]'hql2) (wstkL[qL.toNat + 3]'hql3)
                        let v1 := u32PairToU64 (wstkL[qL.toNat + 4]'hql4) (wstkL[qL.toNat + 5]'hql5)
                        let wstkNext := (((wstkL.set qL.toNat (u64ToU32Lo v0)).set
                          (qL.toNat + 1) (u64ToU32Hi v0)).set (qL.toNat + 2)
                          (u64ToU32Lo v1)).set (qL.toNat + 3) (u64ToU32Hi v1)
                        have hm'' : (array (t := i32) h.watch_stk wstkNext ⋆
                            UnwShiftTail hp h vs R) m' := by
                          rw [wt_array32_set_2of3_pairs_u64 h.watch_stk wstkL hql5 v0 v1,
                            ha0, ha1, ha2]
                          simpa only [sep_assoc] using hm'
                        have hstep := unwatchShiftInv_step4 hinvL hlt6 hsz_le hws_lt64 hql5
                        have hqp4 : (qL + 4#64) + 2#64 = qL + 2#64 + 4 := by
                          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
                        have hq4_toNat : ((qL + 4#64) + 2#64).toNat = qL.toNat + 6 := by
                          rw [hstep.2.2.1, unw_bv64_add_k 4
                            (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans hlt6 hsz_le))
                            hws_lt64]
                        rw [← hqp4]
                        refine hL (qL + 4#64, wstkNext) m' ?_ ⟨hstep, hm''⟩
                        dsimp only; rw [hq4_toNat, hqL_p]
                        exact unw_sub_lt_sub (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hlt6
                  · clear hL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear L
                        refine wp_join_state
                          (fun st : BitVec 64 × List (BitVec 32) => (st.1, st.1 + 2#64, ()))
                          (fun st mP2 => UnwatchShiftInv vs.watch_stk off sz q0.toNat st.1 st.2 ∧
                            off + sz < (st.1 + 2#64).toNat + 2 ∧
                            (array (t := i32) h.watch_stk st.2 ⋆
                              UnwShiftTail hp h vs R) mP2) ?_ ?_
                        · rintro Js₃ ⟨q₂, wstk₂⟩ m₂ ⟨hinv₂, hgt2, hm₂⟩
                          clear hmL wstkL mL hinvL hqL_p hqL_le hwsL_len hlt4
                          dsimp only at hinv₂ hgt2 hm₂
                          have hq2_p : (q₂ + 2#64).toNat = q₂.toNat + 2 := hinv₂.2.2.1
                          have hq2_le : q₂.toNat + 2 ≤ off + sz := hinv₂.2.2.2.1
                          have hws2_len : wstk₂.length = vs.watch_stk.length := hinv₂.2.2.2.2.1
                          rw [Blocks.get_here]; dsimp only; clear Js₃
                          refine wp_join0
                            (fun mF => ∃ qF wstkF,
                              UnwatchShiftInv vs.watch_stk off sz q0.toNat qF wstkF ∧
                              (qF + 2#64).toNat = off + sz ∧
                              (array (t := i32) h.watch_stk wstkF ⋆
                                UnwShiftTail hp h vs R) mF) ?_ ?_
                          · rintro Js₄ mF ⟨qF, wstkF, hinvF, hpF, hmF⟩
                            clear hm₂ wstk₂ m₂ hinv₂ hgt2 hq2_p hq2_le hws2_len
                            unfold UnwShiftTail at hmF; rw [Blocks.get_here]; clear Js₄
                            have hwsF : wstkF.length = h.wcap.toNat :=
                              hinvF.2.2.2.2.1.trans hws_len
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i _m1 pk1 hpk1 _l1 _a _m2 pk2 hpk2 _l2 _b _m3 pk3 hpk3
                                  _l3 _hm3 m_end hm_end
                                exact unwatchLarge_tail_end_post hlen hlay hlit_lt
                                  h2l h2l1 hoff_eq hsz_eq hsz_ge2' hqinv hq0_lt hinvF hpF
                                  hpk1 hpk2 hpk3 (fperm% hm_end) hQ
                          · intro Js₄ hJ₄
                            clear hQ hqinv hq0_lt hlen hlay hwl hbd hsz_ge2 hsz_ge2'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i m' pk hpk _hpk_l hm'
                                  have hc : q₂.toNat + 2 < vs.watch_vec[2 * lit.toNat].toNat +
                                      vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                                  rw [hoff_eq, hsz_eq] at hc
                                  have hstep := unwatchShiftInv_step1 hinv₂ hc hsz_le hws_lt64
                                  have hq2_1 := unw_bv64_add_k 1
                                    (Nat.le_trans (Nat.le_succ _)
                                      (Nat.le_trans (Nat.le_of_lt hc) hsz_le)) hws_lt64
                                  have hlt_s : off + sz < (q₂.toNat + 3) + 1 := by
                                    rwa [hq2_p] at hgt2
                                  refine ⟨q₂ + 1#64, pk, hpk ▸ hstep, ?_,
                                    by simpa only [sep_assoc] using hm'⟩
                                  rw [hstep.2.2.1, hq2_1]
                                  exact Nat.le_antisymm (Nat.succ_le_of_lt hc)
                                    (Nat.le_of_lt_succ hlt_s)
                              · ftactic =>
                                  have hc : vs.watch_vec[2 * lit.toNat].toNat +
                                      vs.watch_vec[2 * lit.toNat + 1].toNat ≤
                                      q₂.toNat + 2 := by assumption
                                  rw [hoff_eq, hsz_eq] at hc
                                  exact ⟨q₂, wstk₂, hinv₂,
                                    hq2_p.trans (Nat.le_antisymm hq2_le hc), hm₂⟩
                        · intro Js₃ hJ₃
                          clear hQ hqinv hq0_lt hlen hlay hwl hbd hsz_ge2 hsz_ge2'
                          by_cases hlt2 : (qL + 2#64).toNat + 2 ≤ off + sz
                          · have hlt2' : qL.toNat + 4 ≤ off + sz := by rwa [hqL_p] at hlt2
                            have hql3 : qL.toNat + 3 < wstkL.length :=
                              hwsL_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                                (Nat.le_trans hlt2' hsz_le)
                            have hql2 := Nat.lt_trans (Nat.lt_succ_self _) hql3
                            obtain ⟨ha0, ha1, _⟩ := unw_wstk_addrs h.watch_stk hqL_p
                            rw [wt_array32_focus_2pairs h.watch_stk wstkL hql3, ha0, ha1] at hmL
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i m' hm'
                                let v0 := u32PairToU64 (wstkL[qL.toNat + 2]'hql2)
                                  (wstkL[qL.toNat + 3]'hql3)
                                let wstkNext := (wstkL.set qL.toNat (u64ToU32Lo v0)).set
                                  (qL.toNat + 1) (u64ToU32Hi v0)
                                have hm'' : (array (t := i32) h.watch_stk wstkNext ⋆
                                    UnwShiftTail hp h vs R) m' := by
                                  rw [wt_array32_set_1of2_pairs_u64 h.watch_stk wstkL hql3 v0,
                                    ha0, ha1]
                                  simpa only [sep_assoc] using hm'
                                have hstep := unwatchShiftInv_step2 hinvL hlt2' hsz_le hws_lt64
                                  hql2 hql3
                                have hqp2 : (qL + 2#64) + 2#64 = qL + 2#64 + 2 := rfl
                                rw [← hqp2]
                                refine hJ₃ (qL + 2#64, wstkNext) m' ⟨hstep, ?_, hm''⟩
                                dsimp only; rw [hstep.2.2.1]; exact unw_lt_of_not_le hlt4
                          · sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hJ₃ (qL, wstkL) mL ⟨hinvL, unw_lt_of_not_le hlt2, hmL⟩
                · intro Js₂ hJ₂
                  have hm_sh : (array (t := i32) h.watch_stk vs.watch_stk ⋆
                      UnwShiftTail hp h vs R) m := by unfold UnwShiftTail; fperm hm
                  clear hm hQ hqinv hq0_lt hlen hlay hwl hbd hsz_ge2 hsz_ge2'
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i _hc _hc2 m' pk hpk _hpk_l hm'
                        have hc : q0.toNat + 2 < vs.watch_vec[2 * lit.toNat].toNat +
                            vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                        rw [hoff_eq, hsz_eq] at hc
                        have hstep := unwatchShiftInv_step1 hinv0 hc hsz_le hws_lt64
                        have hp1' : (q0 + 1#64) + 2#64 = q0 + 2 + 1 := by
                          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
                        rw [← hp1']
                        exact hJ₂ (q0 + 1#64, pk) m'
                          ⟨hpk ▸ hstep, by simpa only [sep_assoc] using hm'⟩
                    · ftactic => exact hJ₂ (q0, vs.watch_stk) m ⟨hinv0, hm_sh⟩
                    · ftactic => exact hJ₂ (q0, vs.watch_stk) m ⟨hinv0, hm_sh⟩
        · intro Js hJ
          obtain ⟨R_stk, hm_stk⟩ : ∃ R_stk : Mem 64 → Prop,
              (array (t := i32) h.watch_stk vs.watch_stk ⋆ R_stk) m := ⟨_, fperm% hm⟩
          clear hm hQ hlay hlen hb hwl hbd hsz_ge2
          sym =>
            fsteps_nogrp
            · ftactic =>
                clear hcref_nb
                refine wp_while_break_state
                  (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                  (fun st m' => m' = m ∧ UnwatchQPure h.cur_vars.toNat h.wlen.toNat h.dense_mode
                    vs.watch_vec vs.watch_stk lit cref off sz st.1)
                  (fun pf : BitVec 64 => (pf, ())) (fun pf => off + sz - pf.toNat)
                  (fun pf m' => m' = m ∧ off + 1 ≤ pf.toNat ∧ pf.toNat ≤ off + sz) ?_ ?_ ?_
                · rintro B ⟨q, k⟩ m' hbrk
                  clear B; sym => fsteps_nogrp; ftactic => exact hbrk
                · rintro B L pf m' hB hL ⟨hm'_eq, hpf_ge, hpf_le⟩
                  clear Js hJ; rw [hm'_eq]; clear hm'_eq m' hoff1_eq hoff1_lt64 hsz_ge2'
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        clear hend_eq
                        have hpf_lt : pf.toNat < vs.watch_vec[2 * lit.toNat].toNat +
                            vs.watch_vec[2 * lit.toNat + 1].toNat := by assumption
                        rw [hoff_eq, hsz_eq] at hpf_lt
                        have hpf1 := unw_bv64_add1 (Nat.succ_le_of_lt hpf_lt) hend_lt64
                        refine wp_join_group (fun _ m₂ => m₂ = m) ?_ ?_
                        · rintro Js₂ _ m₂ hm₂
                          rw [hm₂]; clear hm₂ m₂ Js₂ B hB; rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [hpf1]
                                exact unw_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hpf_lt)
                            · ftactic =>
                                exact ⟨rfl, hpf1.symm ▸ Nat.le_succ_of_le hpf_ge,
                                  hpf1.symm ▸ Nat.succ_le_of_lt hpf_lt⟩
                        · intro Js₂ hJ₂
                          clear L hL
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hpf_w := Nat.lt_of_lt_of_le hpf_lt hsz_le
                                exact hB (pf - 1#64, pf) m ⟨rfl,
                                  unwatchLarge_scan_occ_hit (by assumption) hpf_ge hpf_lt hpf_w
                                    (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpf_w) rfl rfl
                                    (by assumption) (by assumption)⟩
                            · ftactic => rfl
                            · ftactic => rfl
                    · ftactic =>
                        clear L hL
                        rw [hend_eq]; have hof := wt_bv64_ofNat hend_lt64
                        exact hB (BitVec.ofNat 64 (off + sz), pf) m
                          ⟨rfl, hof.symm ▸ Nat.le_add_right off sz, hof.symm ▸ Nat.le_refl _,
                            fun hlt => absurd (hof ▸ hlt) (Nat.lt_irrefl _),
                            fun hcr => absurd hcr (by assumption)⟩
                · intro B L hB hL
                  clear Js hJ B hB hend_eq
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hoff1_eq]; have hof1 := wt_bv64_ofNat hoff1_lt64
                      exact ⟨rfl, hof1.symm ▸ Nat.le_refl _,
                        hof1.symm ▸ Nat.add_le_add_left
                          (Nat.le_trans (by decide : 1 ≤ 2) hsz_ge2') off⟩
            · ftactic =>
                clear hoff1_eq hoff1_lt64 hsz_ge2'
                refine wp_while_break_state
                  (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                  (fun st m' => m' = m ∧ UnwatchQPure h.cur_vars.toNat h.wlen.toNat h.dense_mode
                    vs.watch_vec vs.watch_stk lit cref off sz st.1)
                  (fun pb : BitVec 64 => (pb, ())) (fun pb => pb.toNat)
                  (fun pb m' => m' = m ∧ off ≤ pb.toNat ∧ pb.toNat ≤ off + sz ∧
                    (∀ F_cur alen ar,
                      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
                        vs.watch_vec vs.watch_stk →
                      WatchBoundary vs.watch_stk off sz pb.toNat) ∧
                    (∀ F_cur alen ar, h.dense_mode = 0#64 →
                      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
                        vs.watch_vec vs.watch_stk →
                      ∀ pr ∈ Spec.Arena.arenaWatchLargePairs vs.watch_stk pb.toNat
                        (off + sz - pb.toNat), pr.2 ≠ cref)) ?_ ?_ ?_
                · rintro B ⟨q, k⟩ m' hbrk
                  clear B; sym => fsteps_nogrp; ftactic => exact hbrk
                · rintro B L pb m' hB hL ⟨hm'_eq, hpb_ge, hpb_le, hbd_fn, hpost_p⟩
                  clear Js hJ; rw [hm'_eq]; clear hm'_eq m'; rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hc : vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by assumption
                        rw [hoff_eq] at hc
                        have hpb1_w := Nat.lt_of_lt_of_le
                          (unw_sub2_bounds hc hpb_le).2.2.2.2.2.2.2 hsz_le
                        exact hB (pb - 2#64, pb) m ⟨rfl,
                          unwatchLarge_scan_bwd_hit hc hpb_le hpb1_w hcref_nb
                            (by assumption) hbd_fn⟩
                    · ftactic =>
                        have hc : vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by assumption
                        rw [hoff_eq] at hc
                        have hpb1_w := Nat.lt_of_lt_of_le
                          (unw_sub2_bounds hc hpb_le).2.2.2.2.2.2.2 hsz_le
                        obtain ⟨haddr, haddr', hlt_pb, _, _⟩ := unwatchLarge_bwd_addr pb off sz
                          (vs.watch_stk[pb.toNat - 1]'hpb1_w) hc hpb_le
                        first | (rw [haddr]; exact hlt_pb) | (rw [haddr']; exact hlt_pb)
                    · ftactic =>
                        have hc : vs.watch_vec[2 * lit.toNat].toNat + 2 ≤ pb.toNat := by assumption
                        rw [hoff_eq] at hc
                        have hpb1_w := Nat.lt_of_lt_of_le
                          (unw_sub2_bounds hc hpb_le).2.2.2.2.2.2.2 hsz_le
                        have hst := unwatchLarge_bwd_step_inv hpb_le hpb1_w hc
                          (by assumption) hbd_fn hpost_p
                        first | exact ⟨rfl, hst.1⟩ | exact ⟨rfl, hst.2⟩
                    · ftactic =>
                        rw [hend_eq]
                        have hlt_pb : pb.toNat < vs.watch_vec[2 * lit.toNat].toNat + 2 := by
                          assumption
                        rw [hoff_eq] at hlt_pb
                        exact hB (BitVec.ofNat 64 (off + sz), pb) m ⟨rfl,
                          unwatchLarge_end_qinv hend_lt64 hpb_ge
                            (fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt_pb hle))
                            hbd_fn hpost_p⟩
                · intro B L hB hL
                  clear Js hJ B hB
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hend_eq]
                      exact ⟨rfl, unwatchLarge_bwd_init hlit_lt hend_lt64 rfl rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
