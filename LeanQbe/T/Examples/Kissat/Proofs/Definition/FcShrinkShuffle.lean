/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkCompact
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Watch-Shuffle & Tail Phases of `kissat_def_kitten_shrink_and_shuffle`
(`Proofs.Definition.FcShrinkShuffle`)

Proves `shrink_wshuffle_wp` (per-literal watch-list collect/Fisher-Yates shuffle/relink) and
`shrink_tail_wp` (unit shuffle, `kissat_def_kitten_solve`, `kissat_def_kitten_core`, core mask
rebuild) over `ShrinkInv` and `FidK6BufOk`, using `KittenScrOff` direct scratch combinators.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 0. Pure `Nat` & Small Local List/Mem Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_2lt8 {w nc mv : Nat} (hw : w < 2 * nc) (hnc : nc ≤ 4 * mv) : w < 8 * mv := by
  have h := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left 2 hnc); rwa [← Nat.mul_assoc] at h
private theorem n_le_u32 {a len : Nat} (ha : a ≤ len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hl) (d_true rfl)
private theorem n_ne_lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a ≠ c :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (d_true hd))
private theorem n_mul_u32 (c : Nat) {mv : Nat} (hmv : mv ≤ 8192)
    (hc : decide (c * 8192 < 2 ^ 32) = true) : c * mv < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hmv) (d_true hc)
private theorem n_succ_lt_u32 (c : Nat) {a mv : Nat} (ha : a < c * mv) (hmv : mv ≤ 8192)
    (hc : decide (c * 8192 < 2 ^ 32) = true) : a + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left c hmv)))
    (d_true hc)
private theorem k_ble (k1 k2 : Nat) {mv : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv := Nat.add_le_add_left (Nat.mul_le_mul_right mv (d_true hk)) _
private theorem k_rlt (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (d_true hk); rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_rlen (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len :=
  Nat.lt_of_lt_of_le (k_rlt k c 47 hx hk) (Nat.le_trans (Nat.le_add_right _ _) hfit)
private theorem k_ar2_lt {mv x y acap len : Nat} (hxy : x + y < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y < len :=
  Nat.add_assoc (4224 + 47 * mv) x y ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hxy _) hfit
private theorem k_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (d_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))
private theorem k_hdr_ne {i a b : Nat} (hi : decide (i < 4224) = true) : 4224 + a + b ≠ i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true hi) scr_ge4224)
private theorem k_hdr_ne2 {i a b c : Nat} (hi : decide (i < 4224) = true) :
    4224 + a + b + c ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true hi) scr_ge4224_2)
private theorem k_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem k_rne_ar (k c : Nat) {mv x y z : Nat} (hx : x < c * mv)
    (hk : decide (k + c ≤ 47) = true) : 4224 + k * mv + x ≠ 4224 + 47 * mv + y + z :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_rlt k c 47 hx hk)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
private theorem k_rne (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_rlt k1 c1 k2 hx hk) (Nat.le_add_right _ _))
private theorem dk6_off_add_lt {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend

private theorem widx_lt_of_mask {pm eid : BitVec 32}
    (hpm : pm = 4002#32 ∨ pm = 4066#32) :
    let widx := pm + ((eid &&& 2047#32) >>> (5 : Nat))
    4002 ≤ widx.toNat ∧ widx.toNat < 4130 := by
  have hmask : (eid &&& 2047#32).toNat ≤ 2047 := by
    rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2047 from rfl]; exact Nat.and_le_right
  have hshr : ((eid &&& 2047#32) >>> (5 : Nat)).toNat < 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt hmask (d_true rfl))
  dsimp only
  rcases hpm with rfl | rfl
  · rw [BitVec.toNat_add, show (4002#32 : BitVec 32).toNat = 4002 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hshr 4002) (d_true rfl))]
    exact ⟨Nat.le_add_right _ _, Nat.lt_trans (Nat.add_lt_add_left hshr 4002) (d_true rfl)⟩
  · rw [BitVec.toNat_add, show (4066#32 : BitVec 32).toNat = 4066 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hshr 4066) (d_true rfl))]
    exact ⟨Nat.le_trans (d_true rfl) (Nat.le_add_right _ _), Nat.add_lt_add_left hshr 4066⟩

private theorem arena_widx_lt_swap {scr : List (BitVec 32)} {base cnt mc2 k j : Nat}
    (hw : ∀ q < cnt, (scr[base + q]?.getD 0#32).toNat < mc2)
    (hk : k < cnt) (hj : j < cnt) (hle : base + cnt ≤ scr.length) :
    let scr' := (scr.set (base + k)
      (scr[base + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hle))).set
      (base + j) (scr[base + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hle))
    ∀ q < cnt, (scr'[base + q]?.getD 0#32).toNat < mc2 := by
  intro scr' q hq; dsimp only [scr']
  have hk_l := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hle
  have hj_l := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hle
  by_cases hqj : base + j = base + q
  · rw [← hqj, List.getElem?_set_self (scr_len_set_lt hj_l), Option.getD_some,
      scr_getElem_getD hk_l]; exact hw k hk
  · rw [List.getElem?_set_ne hqj]
    by_cases hqk : base + k = base + q
    · rw [← hqk, List.getElem?_set_self hk_l, Option.getD_some, scr_getElem_getD hj_l]
      exact hw j hj
    · rw [List.getElem?_set_ne hqk]; exact hw q hq

/-- Injectivity of `getElem` on a `Nodup` list. -/
private theorem nodup_getElem_inj {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j := by
  intro xs; induction xs with
  | nil => intro _ i _ hi; cases hi
  | cons a rest ih =>
    intro hnd i j hi hj heq; rw [List.nodup_cons] at hnd
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) hnd.1
    | succ i' => cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simpa using hi) (by simpa using hj) heq)

/-- Building `Nodup` from injectivity of `getElem`. -/
private theorem nodup_of_getElem_inj {α : Type _} :
    ∀ {xs : List α}, (∀ {i j} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j) → xs.Nodup := by
  intro xs; induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hinj; rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih fun hi hj heq => ?_⟩
    · rcases List.mem_iff_getElem.mp hm with ⟨j, hj, rfl⟩
      exact absurd (hinj (i := 0) (j := j + 1) (by simp) (by simp; exact hj) (by simp))
        (Nat.zero_ne_add_one _)
    · exact Nat.succ.inj (hinj (i := _ + 1) (j := _ + 1) (by simp; exact hi) (by simp; exact hj)
        (by simpa using heq))

/-- Every sublist of a `Nodup` flattened list is `Nodup`. -/
private theorem nodup_mem_of_flatten {α : Type _} :
    ∀ {xss : List (List α)}, xss.flatten.Nodup → ∀ xs ∈ xss, xs.Nodup := by
  intro xss; induction xss with
  | nil => intro _ _ h; cases h
  | cons a rest ih =>
    intro hnd xs hxs; rw [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hxs with rfl | hm
    · exact hnd.1
    · exact ih hnd.2.1 xs hm

/-- Swapping two indices `k, j < ws.length` in a `Nodup` list preserves `length`, `Nodup`,
and element membership. -/
private theorem list_swap_ok {ws : List Nat} {k j : Nat}
    (hnd : ws.Nodup) (hk : k < ws.length) (hj : j < ws.length) :
    let ws' := (ws.set k (ws[j]'hj)).set j (ws[k]'hk)
    ws'.length = ws.length ∧ ws'.Nodup ∧ ∀ x ∈ ws', x ∈ ws := by
  intro ws'
  have hlen : ws'.length = ws.length := by simp [ws']
  have hmem : ∀ x ∈ ws', x ∈ ws := by
    intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨q, hq, rfl⟩
    by_cases hqj : q = j
    · subst hqj; simp [ws']
    · by_cases hqk : q = k
      · subst hqk; dsimp only [ws']; rw [List.getElem_set_ne (Ne.symm hqj), List.getElem_set_self]
        exact List.getElem_mem hj
      · dsimp only [ws']; rw [List.getElem_set_ne (Ne.symm hqj), List.getElem_set_ne (Ne.symm hqk)]
        exact List.getElem_mem (hlen ▸ hq)
  have hnd' : ws'.Nodup := by
    refine nodup_of_getElem_inj fun {a b} ha hb heq => ?_
    let perm : Nat → Nat := fun i => if i = j then k else if i = k then j else i
    have hperm_lt : ∀ i < ws.length, perm i < ws.length := fun i hi => by
      dsimp only [perm]; split
      · exact hk
      · split
        · exact hj
        · exact hi
    have hget : ∀ i (hi : i < ws'.length), ws'[i]'hi = ws[perm i]'(hperm_lt i (hlen ▸ hi)) := by
      intro i hi; dsimp only [ws', perm]; split
      · subst ‹i = j›; rw [List.getElem_set_self]
      · split
        · subst ‹i = k›; rw [List.getElem_set_ne (Ne.symm ‹_›), List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm ‹_›), List.getElem_set_ne (Ne.symm ‹_›)]
    rw [hget a ha, hget b hb] at heq
    have hpeq := nodup_getElem_inj hnd (hperm_lt a (hlen ▸ ha)) (hperm_lt b (hlen ▸ hb)) heq
    have hinv : ∀ i, perm (perm i) = i := fun i => by
      dsimp only [perm]; by_cases h1 : i = j
      · rw [h1]; by_cases h2 : k = j <;> simp [h2]
      · by_cases h2 : i = k
        · rw [h2]; simp
        · simp [h1, h2]
    rw [← hinv a, ← hinv b, hpeq]
  exact ⟨hlen, hnd', hmem⟩

/-- Unrolling one step of `DefK6WChain` when `w < 8 * mv` (hence `w ≠ 0xFFFFFFFF`). -/
private theorem dk6_wchain_step_of_lt {scr : List (BitVec 32)} {mv : Nat} {w : BitVec 32}
    {ws : List Nat} (hmv : mv ≤ 8192) (hw : w.toNat < 8 * mv) (hc : DefK6WChain scr mv w ws) :
    ∃ ws', ws = w.toNat :: ws' ∧
      DefK6WChain scr mv (scr[4224 + 13 * mv + w.toNat]?.getD 0xFFFFFFFF#32) ws' := by
  cases hc with
  | nil => exact absurd (Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left 8 hmv)) (d_true rfl)
  | @cons w0 rest hlt hrest =>
    have hw_eq : (BitVec.ofNat 32 w0).toNat = w0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (n_mul_u32 8 hmv rfl))]
    exact ⟨rest, by rw [hw_eq], by rw [hw_eq]; exact hrest⟩

/-- `DefK6WatchesOkWith` is preserved when modifying only `idx` outside watch/clause/header fields
(specifically `idx ≥ 4224 + 47 * mv + alen`). -/
private theorem dk6_watchesWith_set_ar_hi {scr : List (BitVec 32)} {chains : List (List Nat)}
    {mv idx : Nat} {v : BitVec 32} (hinv : DefK6Inv scr) (hch : DefK6WatchesOkWith scr chains)
    (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (hidx : 4224 + 47 * mv + (scr[fkhAlen]?.getD 0#32).toNat ≤ idx) :
    DefK6WatchesOkWith (scr.set idx v) chains := by
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have hidx47 : 4224 + 47 * mv ≤ idx := Nat.le_trans (Nat.le_add_right _ _) hidx
  have hne : ∀ j, j ≠ idx → (scr.set idx v)[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hlt_ne : ∀ j, j < 4224 + 47 * mv → (scr.set idx v)[j]? = scr[j]? := fun _ hj =>
    hne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hidx47))
  have hhdr : ∀ i, decide (i < 4224) = true → (scr.set idx v)[i]? = scr[i]? := fun _ hi =>
    hlt_ne _ (Nat.lt_of_lt_of_le (d_true hi) (Nat.le_add_right _ _))
  have hmv' := hhdr fkhMaxV rfl; have hnv' := hhdr fkhNv rfl; have hnc' := hhdr fkhNc rfl
  refine dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
    (fun _ hl => by
      rw [hmv]; have hl2 := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv_le)
      exact ⟨hlt_ne _ (k_rlt 11 2 47 hl2 rfl), hlt_ne _ (k_rlt 45 2 47 hl2 rfl)⟩)
    (fun _ hw => by
      rw [hmv]; have hw8 := n_2lt8 hw hnc_le
      exact ⟨hlt_ne _ (k_rlt 13 8 47 hw8 rfl), hlt_ne _ (k_rlt 21 8 47 hw8 rfl)⟩)
    (fun c hc => ?_) hch
  have hc4 := Nat.lt_of_lt_of_le hc hnc_le
  have hoff : dk6Off (scr.set idx v) c = dk6Off scr c := by
    dsimp only [dk6Off]; rw [hmv', hmv, hlt_ne _ (k_rlt 29 4 47 hc4 rfl)]
  have hmeta : dk6Meta (scr.set idx v) c = dk6Meta scr c := by
    dsimp only [dk6Meta]; rw [hmv', hmv, hlt_ne _ (k_rlt 33 4 47 hc4 rfl)]
  have hsz : dk6Sz (scr.set idx v) c = dk6Sz scr c := by dsimp only [dk6Sz]; rw [hmeta]
  refine ⟨hsz, fun h2 => ?_⟩
  have hka : ∀ k < 2, 4224 + 47 * mv + dk6Off scr c + k ≠ idx := fun k hk =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_assoc (4224 + 47 * mv) _ k ▸ Nat.add_lt_add_left
      (dk6_off_add_lt (hinv.2.1.2.2.1 c hc).1 (Nat.lt_of_lt_of_le hk h2)) _) hidx)
  exact ⟨by dsimp only [dk6Lit]; rw [hmv', hmv, hoff, hne _ (hka 0 (d_true rfl))],
    by dsimp only [dk6Lit]; rw [hmv', hmv, hoff, hne _ (hka 1 (d_true rfl))]⟩

/-- `DefK6WatchesOkWith` is preserved across `kissat_def_pick_random`. -/
private theorem dk6_watchesWith_of_pickRandom {scr scr' : List (BitVec 32)}
    {chains : List (List Nat)} (hinv : DefK6Inv scr) (hch : DefK6WatchesOkWith scr chains)
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) :
    DefK6WatchesOkWith scr' chains := by
  have hfit := fidK6BufOk_fit hinv.1; have hnv_le := hinv.2.1.1
  have hnc_le := hinv.1.2.2.2.2.1; have hal_le := hinv.1.2.2.2.2.2.1
  have hgt : ∀ j < scr.length, fkhGenHi < j → scr'[j]? = scr[j]? :=
    fun j hj h => hpres j hj (Or.inr h)
  have hge4 : ∀ j < scr.length, 4224 ≤ j → scr'[j]? = scr[j]? := fun j hj h =>
    hgt j hj (Nat.lt_of_lt_of_le (d_true rfl) h)
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := hgt fkhMaxV (k_hdr_lt hfit rfl) (d_true rfl)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hgt fkhNv (k_hdr_lt hfit rfl) (d_true rfl)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := hgt fkhNc (k_hdr_lt hfit rfl) (d_true rfl)
  refine dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
    (fun _ hl => have hl2 := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv_le)
      ⟨hge4 _ (k_rlen 11 2 hl2 hfit rfl) scr_ge4224, hge4 _ (k_rlen 45 2 hl2 hfit rfl) scr_ge4224⟩)
    (fun _ hw => have hw8 := n_2lt8 hw hnc_le
      ⟨hge4 _ (k_rlen 13 8 hw8 hfit rfl) scr_ge4224, hge4 _ (k_rlen 21 8 hw8 hfit rfl) scr_ge4224⟩)
    (fun c hc => ?_) hch
  have hc4 := Nat.lt_of_lt_of_le hc hnc_le
  have hoff : dk6Off scr' c = dk6Off scr c := by
    dsimp only [dk6Off]; rw [hmv', hge4 _ (k_rlen 29 4 hc4 hfit rfl) scr_ge4224]
  have hmeta : dk6Meta scr' c = dk6Meta scr c := by
    dsimp only [dk6Meta]; rw [hmv', hge4 _ (k_rlen 33 4 hc4 hfit rfl) scr_ge4224]
  have hsz : dk6Sz scr' c = dk6Sz scr c := by dsimp only [dk6Sz]; rw [hmeta]
  refine ⟨hsz, fun h2 => ?_⟩
  have hka : ∀ k < 2, 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + dk6Off scr c + k < scr.length :=
    fun k hk => k_ar2_lt (Nat.lt_of_lt_of_le
      (dk6_off_add_lt (hinv.2.1.2.2.1 c hc).1 (Nat.lt_of_lt_of_le hk h2)) hal_le) hfit
  exact ⟨by dsimp only [dk6Lit]; rw [hmv', hoff, hge4 _ (hka 0 (d_true rfl)) scr_ge4224_2],
    by dsimp only [dk6Lit]; rw [hmv', hoff, hge4 _ (hka 1 (d_true rfl)) scr_ge4224_2]⟩

/-- Semantic witness for a collected prefix `ws` of `chains[lit]` stored in the scratch arena
at `[4224 + 47 * mv + dst_off .. + cnt)`. -/
private def WShuffleBufSem (scr0 scr : List (BitVec 32)) (mv lit dst_off cnt : Nat) : Prop :=
  DefK6Inv scr ∧ DefK6OrigSubset scr0 scr ∧
  ∃ chains, DefK6WatchesOkWith scr chains ∧
    ∃ (ws : List Nat) (hwl : ws.length = cnt), ws.Nodup ∧
      (∀ w ∈ ws, w ∈ chains[lit]?.getD []) ∧
      ∀ q (hq : q < cnt),
        (scr[4224 + 47 * mv + dst_off + q]?.getD 0#32).toNat = ws[q]'(hwl.symm ▸ hq)

/-! ## 1. C0 Expression Abbreviations -/

public noncomputable abbrev shrinkWShuffleSwapExpr (hp scrPtr : BitVec 64)
    (dst_off o_arena cnt : BitVec 32) (cont : Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js_4 : Tup Cont [[i32]] => Blocks.cons (fun pk : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pk.fst, Arg.var cnt, ()))
      fun p_klt =>
    Expr.jnz (Arg.var p_klt.fst)
      (Expr.call (as := [i64, i32]) (bs := [i32])
        "kissat_def_pick_random" (Arg.var hp, Arg.var pk.fst, ()) fun rj =>
      Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pk.fst, Arg.imm 1, ())) fun pk1 =>
        Expr.jump Js_4.fst (Arg.var pk1.fst, ())) Blocks.nil)
      fun Js_5 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
        (Arg.var rj.fst, Arg.var pk.fst, ())) fun p_ne =>
      Expr.jnz (Arg.var p_ne.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa0 =>
        shrinkScrAddPtr scrPtr (Arg.var pa0.fst) (Arg.var pk.fst) fun p_ak =>
        Expr.load i32 p_ak fun tk =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa1 =>
        shrinkScrAddPtr scrPtr (Arg.var pa1.fst) (Arg.var pk.fst) fun p_ak2 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa2 =>
        shrinkScrAddPtr scrPtr (Arg.var pa2.fst) (Arg.var rj.fst) fun p_aj =>
        Expr.load i32 p_aj fun tj =>
        Expr.store (t := i32) (Arg.var tj) p_ak2
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa3 =>
          shrinkScrAddPtr scrPtr (Arg.var pa3.fst) (Arg.var rj.fst) fun p_aj2 =>
          Expr.store (t := i32) (Arg.var tk) p_aj2 (Expr.jump Js_5.fst ())))
        (Expr.jump Js_5.fst ()))
      cont) Blocks.nil)
  fun Js_4 => Expr.jump Js_4.fst (Arg.imm 0, ())

public noncomputable abbrev shrinkWShuffleRelinkExpr (scrPtr : BitVec 64)
    (lit dst_off o_whead o_wnext o_wtail o_arena cnt : BitVec 32)
    (Js_3 : Cont []) : Expr Val Cont [Ty.bool] :=
  shrinkScrAddPtr scrPtr (Arg.var o_arena) (Arg.var dst_off) fun p_f =>
  Expr.load i32 p_f fun first_w =>
  shrinkScrAddPtr scrPtr (Arg.var o_whead) (Arg.var lit) fun p_wh2 =>
  Expr.store (t := i32) (Arg.var first_w) p_wh2
    (Expr.group (fun Js_4 : Tup Cont [[i32, i32]] => Blocks.cons
      (fun pkp : Tup Val [i32, i32] =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl)
        (Arg.var pkp.fst, Arg.var cnt, ())) fun p_klt =>
      Expr.jnz (Arg.var p_klt.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ()))
          fun pa0 =>
        shrinkScrAddPtr scrPtr (Arg.var pa0.fst) (Arg.var pkp.fst) fun p_ac =>
        Expr.load i32 p_ac fun cur_w =>
        shrinkScrAddPtr scrPtr (Arg.var o_wnext) (Arg.var pkp.snd.fst) fun p_wn =>
        Expr.store (t := i32) (Arg.var cur_w) p_wn
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pkp.fst, Arg.imm 1, ()))
            fun pk1 =>
          Expr.jump Js_4.fst (Arg.var pk1.fst, Arg.var cur_w, ())))
        (shrinkScrAddPtr scrPtr (Arg.var o_wnext) (Arg.var pkp.snd.fst) fun p_wn =>
        Expr.store (t := i32) (Arg.imm 4294967295) p_wn
          (shrinkScrAddPtr scrPtr (Arg.var o_wtail) (Arg.var lit) fun p_wt =>
          Expr.store (t := i32) (Arg.var pkp.snd.fst) p_wt (Expr.jump Js_3 ()))))
      Blocks.nil)
    fun Js_4 => Expr.jump Js_4.fst (Arg.imm 1, Arg.var first_w, ()))

public noncomputable abbrev shrinkWShuffleExpr (hp scrPtr : BitVec 64)
    (nv mc acap dst_off o_whead o_wnext o_wtail o_arena : BitVec 32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p_nl =>
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p_lit : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p_lit.fst, Arg.var p_nl.fst, ()))
      fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst)
      (shrinkScrAddPtr scrPtr (Arg.var o_whead) (Arg.var p_lit.fst) fun p_wh =>
      Expr.load i32 p_wh fun w0 =>
      Expr.group (fun Js_1 : Tup Cont [[i32, i32]] => Blocks.cons (fun pw : Tup Val [i32, i32] =>
        let w := pw.fst; let cnt := pw.snd.fst
        Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
          Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_lit.fst, Arg.imm 1, ())) fun p_l1 =>
            Expr.jump Js.fst (Arg.var p_l1.fst, ())) Blocks.nil)
          fun Js_3 =>
          Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var cnt, Arg.imm 1, ()))
            fun p_gt1 =>
          Expr.jnz (Arg.var p_gt1.fst)
            (shrinkWShuffleSwapExpr hp scrPtr dst_off o_arena cnt
              (shrinkWShuffleRelinkExpr scrPtr p_lit.fst dst_off o_whead o_wnext o_wtail o_arena
                cnt Js_3.fst))
            (Expr.jump Js_3.fst ())) Blocks.nil)
        fun Js_2 =>
        Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var mc, Arg.imm 1, ())) fun p_mc2 =>
        Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var w, Arg.var p_mc2.fst, ()))
          fun p_wlt =>
        Expr.jnz (Arg.var p_wlt.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var dst_off, Arg.var cnt, ())) fun p_dc =>
          Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p_dc.fst, Arg.var acap, ()))
            fun p_fit =>
          Expr.jnz (Arg.var p_fit.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa0 =>
            shrinkScrAddPtr scrPtr (Arg.var pa0.fst) (Arg.var cnt) fun p_ac =>
            Expr.store (t := i32) (Arg.var w) p_ac
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var cnt, Arg.imm 1, ())) fun pc1 =>
              shrinkScrAddPtr scrPtr (Arg.var o_wnext) (Arg.var w) fun p_wn =>
              Expr.load i32 p_wn fun w_next =>
              Expr.jump Js_1.fst (Arg.var w_next, Arg.var pc1.fst, ())))
            (Expr.jump Js_2.fst ()))
          (Expr.jump Js_2.fst ())) Blocks.nil)
      fun Js_1 => Expr.jump Js_1.fst (Arg.var w0, Arg.imm 0, ()))
      cont) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public noncomputable abbrev shrinkTailCoreScanExpr (scrPtr : BitVec 64)
    (o_cl_meta o_cl_aux : BitVec 32) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js_z : Tup Cont [[i32]] => Blocks.cons (fun pz : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pz.fst, Arg.imm 128, ()))
      fun p_ltz =>
    Expr.jnz (Arg.var p_ltz.fst)
      (shrinkScrAddPtr scrPtr (Arg.imm 4002) (Arg.var pz.fst) fun p_mz =>
      Expr.store (t := i32) (Arg.imm 0) p_mz
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pz.fst, Arg.imm 1, ())) fun pz1 =>
        Expr.jump Js_z.fst (Arg.var pz1.fst, ())))
      (shrinkScrImmPtr scrPtr 4194 fun p_onc =>
      Expr.load i32 p_onc fun onc2 =>
      Expr.group (fun Js_i : Tup Cont [[i32, Ty.bool]] => Blocks.cons
        (fun pia : Tup Val [i32, Ty.bool] =>
        let i := pia.fst; let any := pia.snd.fst
        Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var i, Arg.var onc2, ()))
          fun p_lti =>
        Expr.jnz (Arg.var p_lti.fst)
          (Expr.group (fun _ : Tup Cont [[Ty.bool]] => Blocks.cons
            (fun p_any : Tup Val [Ty.bool] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var i, Arg.imm 1, ())) fun pi1 =>
            Expr.jump Js_i.fst (Arg.var pi1.fst, Arg.var p_any.fst, ())) Blocks.nil)
          fun Js_step =>
          shrinkScrAddPtr scrPtr (Arg.var o_cl_meta) (Arg.var i) fun p_mt =>
          Expr.load i32 p_mt fun cm =>
          Expr.let_ (Op.mk (OpCode.and i32) (Arg.var cm, Arg.imm 2147483648, ())) fun p_b =>
          Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_b.fst, Arg.imm 0, ()))
            fun p_core =>
          Expr.jnz (Arg.var p_core.fst)
            (shrinkScrAddPtr scrPtr (Arg.var o_cl_aux) (Arg.var i) fun p_ax =>
            Expr.load i32 p_ax fun eid =>
            Expr.let_ (Op.mk (OpCode.and i32) (Arg.var eid, Arg.imm 2047, ())) fun p_idx =>
            Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons
              (fun p_mb : Tup Val [i32] =>
              Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p_idx.fst, Arg.imm 5, ()))
                fun p_shr =>
              Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_mb.fst, Arg.var p_shr.fst, ()))
                fun p_wi =>
              shrinkScrOffPtr scrPtr (Arg.var p_wi.fst) fun p_w1 =>
              shrinkScrOffPtr scrPtr (Arg.var p_wi.fst) fun p_w2 =>
              Expr.load i32 p_w2 fun wold =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_idx.fst, Arg.imm 31, ()))
                fun p_bit =>
              Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p_bit.fst, ()))
                fun p_shl =>
              Expr.let_ (Op.mk (OpCode.or i32) (Arg.var wold, Arg.var p_shl.fst, ()))
                fun p_or =>
              Expr.store (t := i32) (Arg.var p_or.fst) p_w1
                (Expr.jump Js_step.fst (Arg.imm true, ()))) Blocks.nil)
            fun Js_mb =>
            Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var eid, Arg.imm 11, ())) fun p_pol =>
            Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_pol.fst, Arg.imm 0, ()))
              fun p_pos =>
            Expr.jnz (Arg.var p_pos.fst)
              (Expr.jump Js_mb.fst (Arg.imm 4002, ()))
              (Expr.jump Js_mb.fst (Arg.imm 4066, ())))
            (Expr.jump Js_step.fst (Arg.var any, ())))
          (Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
            Expr.ret (Arg.var any, ())) Blocks.nil)
          fun Js_done =>
          Expr.jnz (Arg.var any)
            (shrinkScrImmPtr scrPtr 4130 fun p_gf =>
            Expr.store (t := i32) (Arg.imm 1) p_gf
              (shrinkScrImmPtr scrPtr 4131 fun p_rg =>
              Expr.store (t := i32) (Arg.imm 1) p_rg (Expr.jump Js_done.fst ())))
            (Expr.jump Js_done.fst ()))) Blocks.nil)
        fun Js_i => Expr.jump Js_i.fst (Arg.imm 0, Arg.imm false, ()))) Blocks.nil)
  fun Js_z => Expr.jump Js_z.fst (Arg.imm 0, ())

public noncomputable abbrev shrinkTailExpr (hp : BitVec 64) (tick_lim : BitVec 32)
    (scrPtr : BitVec 64) (nunits o_units o_cl_meta o_cl_aux : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun pu : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pu.fst, Arg.var nunits, ()))
      fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst)
      (Expr.call (as := [i64, i32]) (bs := [i32])
        "kissat_def_pick_random" (Arg.var hp, Arg.var pu.fst, ()) fun rj =>
      Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pu.fst, Arg.imm 1, ())) fun pu1 =>
        Expr.jump Js.fst (Arg.var pu1.fst, ())) Blocks.nil)
      fun Js_1 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var rj.fst, Arg.var pu.fst, ()))
        fun p_ne =>
      Expr.jnz (Arg.var p_ne.fst)
        (shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var pu.fst) fun p_ui =>
        Expr.load i32 p_ui fun tu =>
        shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var pu.fst) fun p_ui2 =>
        shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var rj.fst) fun p_uj =>
        Expr.load i32 p_uj fun tj =>
        Expr.store (t := i32) (Arg.var tj) p_ui2
          (shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var rj.fst) fun p_uj2 =>
          Expr.store (t := i32) (Arg.var tu) p_uj2 (Expr.jump Js_1.fst ())))
        (Expr.jump Js_1.fst ()))
      (Expr.call (as := [i64, i32]) (bs := [i64])
        "kissat_def_kitten_solve" (Arg.var hp, Arg.var tick_lim, ()) fun sr =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (Arg.var sr.fst, Arg.imm 20, ()))
        fun p_n20 =>
      Expr.jnz (Arg.var p_n20.fst) (Expr.ret (Arg.imm false, ()))
        (Expr.call (as := [i64]) (bs := []) "kissat_def_kitten_core" (Arg.var hp, ()) fun _ =>
        shrinkTailCoreScanExpr scrPtr o_cl_meta o_cl_aux))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-! ## 2. Watch-Shuffle Phase WP (`shrink_wshuffle_wp`) -/

private theorem shrink_wshuffle_swap_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap lit dst_off o_arena cnt : BitVec 32} {cont : Expr Val Cont [Ty.bool]}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hdst_fit : dst_off.toNat + cnt.toNat ≤ acap.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hal_in : scr_in[fkhAlen]? = some dst_off)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hw_in : ∀ q < cnt.toNat,
      (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat)
    (hsem_in : DefK6Inv scr0 →
      WShuffleBufSem scr0 scr_in mv.toNat lit.toNat dst_off.toNat cnt.toNat)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hCont : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv → scr'[fkhAcap]? = some acap →
      scr'[fkhNc]? = scr_in[fkhNc]? → scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      scr'[fkhNv]? = scr_in[fkhNv]? → scr'[fkhAlen]? = some dst_off →
      scr'[fkhNunits]? = scr_in[fkhNunits]? →
      ShrinkInv scr0 scr' mv acap →
      (∀ q < cnt.toNat,
        (scr'[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) →
      (DefK6Inv scr0 → WShuffleBufSem scr0 scr' mv.toNat lit.toNat dst_off.toNat cnt.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (shrinkWShuffleSwapExpr hp h.scratch_buf dst_off o_arena cnt cont) m_in := by
  let SwapSt (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidK6BufOk scr ∧ scr[fkhMaxV]? = some mv ∧ scr[fkhAcap]? = some acap ∧
    scr[fkhNc]? = scr_in[fkhNc]? ∧ scr[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
    scr[fkhNv]? = scr_in[fkhNv]? ∧ scr[fkhAlen]? = some dst_off ∧
    scr[fkhNunits]? = scr_in[fkhNunits]? ∧ ShrinkInv scr0 scr mv acap ∧
    (∀ q < cnt.toNat,
      (scr[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
    (DefK6Inv scr0 → WShuffleBufSem scr0 scr mv.toNat lit.toNat dst_off.toNat cnt.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  refine wp_while_state (fun k : BitVec 32 => (k, ())) (fun k => cnt.toNat - k.toNat)
    (fun k m1 => ∃ scr1 : List (BitVec 32), k.toNat ≤ cnt.toNat ∧ SwapSt scr1 m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      hsok_in.2.2.2.2, rfl, rfl, rfl, hal_in, rfl, hsok_in, hw_in, hsem_in, hm_in⟩)) ?_
  rintro _ k m1
    ⟨scr1, hk_le, hok1, hmv1, hac1, hnc1, honc1, hnv1, hal1, hnu1, hs1, hw1, hsem1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1; have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hk_lt => ?_)
    (fun _ => hCont scr1 m1 hok1 hmv1 hac1 hnc1 honc1 hnv1 hal1 hnu1 hs1 hw1 hsem1 hm1)
  have hbase1 : fidK6Base ≤ scr1.length := Nat.le_trans (d_true rfl)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit1))
  refine wp_call_of_spec _ _ (hRand (hp, k, ()) m1 _ X
    ⟨h, scr1, R, hbase1, hm1, fun rj scr2 m2 hl2 hpres2 hrj0 hrj_lt hm2 => ?_⟩)
  dsimp only
  have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
  have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2
    (hs1.1 ▸ Nat.le_of_lt (k_hdr_lt hfit1 (i := 4215) rfl))
  have hnv2 : scr2[fkhNv]? = scr_in[fkhNv]? := by
    rw [hpres2 fkhNv (k_hdr_lt hfit1 rfl) (Or.inr (d_true rfl)), hnv1]
  have hal2 : scr2[fkhAlen]? = some dst_off := by
    rw [hpres2 fkhAlen (k_hdr_lt hfit1 rfl) (Or.inr (d_true rfl)), hal1]
  have hnu2 : scr2[fkhNunits]? = scr_in[fkhNunits]? := by
    rw [hpres2 fkhNunits (k_hdr_lt hfit1 rfl) (Or.inr (d_true rfl)), hnu1]
  have har_eq2 : ∀ q < cnt.toNat,
      scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]? =
        scr1[4224 + 47 * mv.toNat + dst_off.toNat + q]? := fun _ hq =>
    hpres2 _ (k_ar2_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) hdst_fit) hfit1)
      (Or.inr (Nat.lt_of_lt_of_le (d_true rfl) scr_ge4224_2))
  have hw2 : ∀ q < cnt.toNat,
      (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat :=
    fun q hq => by rw [har_eq2 q hq]; exact hw1 q hq
  have hsem2 : DefK6Inv scr0 →
      WShuffleBufSem scr0 scr2 mv.toNat lit.toNat dst_off.toNat cnt.toNat := fun hinv0 => by
    obtain ⟨hi1, hsub1, chs, hch1, ws, hwl, hwnd, hwsub, hwget⟩ := hsem1 hinv0
    have ⟨hi2, hsub2⟩ := dk6_inv_origSubset_of_pickRandom hi1 hsub1 hb2.1 hpres2
    exact ⟨hi2, hsub2, chs, dk6_watchesWith_of_pickRandom hi1 hch1 hpres2, ws, hwl, hwnd, hwsub,
      fun q hq => by rw [har_eq2 q hq]; exact hwget q hq⟩
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := scr_bv32_add1 (n_le_u32
    (Nat.le_trans (Nat.le_trans (Nat.succ_le_of_lt hk_lt) (Nat.le_trans (Nat.le_add_left _ _)
      hdst_fit)) (Nat.le_trans (Nat.le_add_left _ _) hfit1)) hlt1)
  refine wp_join0 (fun m3 => ∃ scr3 : List (BitVec 32), SwapSt scr3 m3)
    (fun _ m3 h3 => Exists.elim h3 fun scr3 hs => by
      rw [Blocks.get_here]; refine head_wp_add (va := k) (vb := 1#32) rfl rfl ?_; dsimp only
      exact head_wp_jump rfl rfl (ih (k + 1#32) m3
        (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
        ⟨scr3, hk1 ▸ Nat.succ_le_of_lt hk_lt, hs⟩))
    (fun _ hJs5 => ?_)
  have hfit2 := fidK6BufOk_fit hb2.1; have hlt2 := fidK6BufOk_len_lt hb2.1
  rw [hb2.2.1, hb2.2.2.1, hac1, Option.getD_some, Option.getD_some] at hfit2
  refine scr_jnz_ne (fun hrj_ne => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs5 m2 ⟨scr2, hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1],
      by rw [hb2.2.2.2.1, hnc1], by rw [hb2.2.2.2.2, honc1], hnv2, hal2, hnu2,
      hs2, hw2, hsem2, hm2⟩))
  have hrj_nv : rj.toNat < k.toNat := by
    by_cases hkz : k = 0#32
    · exact absurd ((hrj0 hkz).trans hkz.symm) hrj_ne
    · exact hrj_lt (Nat.pos_of_ne_zero fun h => hkz (BitVec.eq_of_toNat_eq h))
  have hrj_cnt := Nat.lt_trans hrj_nv hk_lt
  have hi_k : 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat < scr2.length :=
    k_ar2_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hdst_fit) hfit2
  have hi_j : 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat < scr2.length :=
    k_ar2_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrj_cnt _) hdst_fit) hfit2
  refine scr_add2_swap_wp (scr_base_add2_lt ho_ar hi_k hlt2) (scr_base_add2_lt ho_ar hi_j hlt2)
    hi_k hi_j hm2 fun m3 hm3 => ?_
  have hb3a := shrink_bufOk_set_outside (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]'hi_j)
    hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (scr_ge41_2 47)))
  have hb3b := shrink_bufOk_set_outside (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_k)
    hb3a.1 hb3a.2.1 rfl (Or.inr (Or.inr (scr_ge41_2 47)))
  have hs3a := shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]'hi_j) hs2 hi_k scr_ge4224_2
  have hs3b := shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_k)
    hs3a (scr_len_set_lt hi_j) scr_ge4224_2
  have hw3 := arena_widx_lt_swap (base := 4224 + 47 * mv.toNat + dst_off.toNat)
    hw2 hk_lt hrj_cnt (Nat.add_assoc (4224 + 47 * mv.toNat) dst_off.toNat cnt.toNat ▸
      Nat.le_trans (Nat.add_le_add_left hdst_fit _) hfit2)
  let scr3a := scr2.set (4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
    (scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]'hi_j)
  let scr3b := scr3a.set (4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
    (scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_k)
  have hsem3 : DefK6Inv scr0 →
      WShuffleBufSem scr0 scr3b mv.toNat lit.toNat dst_off.toNat cnt.toNat := fun hinv0 => by
    obtain ⟨hi2, hsub2, chs, hch2, ws, hwl, hwnd, hwsub, hwget⟩ := hsem2 hinv0
    have hmv2_n : (scr2[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hb2.2.1, Option.getD_some]
    have hal2_n : (scr2[fkhAlen]?.getD 0#32).toNat = dst_off.toNat := by rw [hal2, Option.getD_some]
    have ⟨hi3a, hsub3a⟩ := dk6_inv_origSubset_of_set_irrel hi2 hsub2 hb3a.1
      (Or.inr (Or.inr (Or.inr (by rw [hmv2_n, hal2_n]; exact Nat.le_add_right _ _))))
    have hch3a := dk6_watchesWith_set_ar_hi
      (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
      (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]'hi_j)
      hi2 hch2 hmv2_n (by rw [hal2_n]; exact Nat.le_add_right _ _)
    have hal3a : scr3a[fkhAlen]? = some dst_off := by
      dsimp only [scr3a]; rw [List.getElem?_set_ne (k_hdr_ne2 rfl), hal2]
    have hmv3a_n : (scr3a[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hb3a.2.1, Option.getD_some]
    have hal3a_n : (scr3a[fkhAlen]?.getD 0#32).toNat = dst_off.toNat := by
      rw [hal3a, Option.getD_some]
    have ⟨hi3b, hsub3b⟩ := dk6_inv_origSubset_of_set_irrel hi3a hsub3a hb3b.1
      (Or.inr (Or.inr (Or.inr (by rw [hmv3a_n, hal3a_n]; exact Nat.le_add_right _ _))))
    have hch3b := dk6_watchesWith_set_ar_hi
      (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
      (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_k)
      hi3a hch3a hmv3a_n (by rw [hal3a_n]; exact Nat.le_add_right _ _)
    have hk_ws : k.toNat < ws.length := hwl.symm ▸ hk_lt
    have hj_ws : rj.toNat < ws.length := hwl.symm ▸ hrj_cnt
    have ⟨hwsl, hwsnd, hwsmem⟩ := list_swap_ok hwnd hk_ws hj_ws
    refine ⟨hi3b, hsub3b, chs, hch3b,
      (ws.set k.toNat (ws[rj.toNat]'hj_ws)).set rj.toNat (ws[k.toNat]'hk_ws),
      hwsl.trans hwl, hwsnd, fun w hw => hwsub w (hwsmem w hw), fun q hq => ?_⟩
    by_cases hqj : q = rj.toNat
    · subst hqj; dsimp only [scr3b, scr3a]
      rw [List.getElem?_set_self (scr_len_set_lt hi_j), Option.getD_some,
        List.getElem_set_self, scr_getElem_getD hi_k, hwget k.toNat hk_lt]
    · dsimp only [scr3b, scr3a]
      rw [List.getElem?_set_ne (k_same_ne (Ne.symm hqj)), List.getElem_set_ne (Ne.symm hqj)]
      by_cases hqk : q = k.toNat
      · subst hqk
        rw [List.getElem?_set_self hi_k, Option.getD_some, List.getElem_set_self,
          scr_getElem_getD hi_j, hwget rj.toNat hrj_cnt]
      · rw [List.getElem?_set_ne (k_same_ne (Ne.symm hqk)), List.getElem_set_ne (Ne.symm hqk),
          hwget q hq]
  exact head_wp_jump rfl rfl (hJs5 m3 ⟨_, hb3b.1, hb3b.2.1,
    by rw [hb3b.2.2.1, hb3a.2.2.1, hb2.2.2.1, hac1],
    by rw [hb3b.2.2.2.1, hb3a.2.2.2.1, hb2.2.2.2.1, hnc1],
    by rw [hb3b.2.2.2.2, hb3a.2.2.2.2, hb2.2.2.2.2, honc1],
    by rw [List.getElem?_set_ne (k_hdr_ne2 rfl), List.getElem?_set_ne (k_hdr_ne2 rfl), hnv2],
    by rw [List.getElem?_set_ne (k_hdr_ne2 rfl), List.getElem?_set_ne (k_hdr_ne2 rfl), hal2],
    by rw [List.getElem?_set_ne (k_hdr_ne2 rfl), List.getElem?_set_ne (k_hdr_ne2 rfl), hnu2],
    hs3b, hw3, hsem3, hm3⟩)

private theorem shrink_wshuffle_relink_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap nv lit dst_off o_whead o_wnext o_wtail o_arena cnt : BitVec 32}
    {Js_3 : Cont []}
    (_hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hlit_nv : lit.toNat < 2 * nv.toNat) (hcnt : 1 < cnt.toNat)
    (hdst_fit : dst_off.toNat + cnt.toNat ≤ acap.toNat)
    (ho_wh : o_whead.toNat = 4224 + 11 * mv.toNat)
    (ho_wn : o_wnext.toNat = 4224 + 13 * mv.toNat)
    (ho_wt : o_wtail.toNat = 4224 + 45 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hnv_in : scr_in[fkhNv]? = some nv) (hal_in : scr_in[fkhAlen]? = some dst_off)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hw_in : ∀ q < cnt.toNat,
      (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat)
    (hsem_in : DefK6Inv scr0 →
      WShuffleBufSem scr0 scr_in mv.toNat lit.toNat dst_off.toNat cnt.toNat)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hDone : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv → scr'[fkhAcap]? = some acap →
      scr'[fkhNc]? = scr_in[fkhNc]? → scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      scr'[fkhNv]? = some nv → scr'[fkhAlen]? = some dst_off →
      scr'[fkhNunits]? = scr_in[fkhNunits]? →
      ShrinkInv scr0 scr' mv acap →
      (DefK6Inv scr0 → DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Js_3 () m') :
    wp Γ Q X (shrinkWShuffleRelinkExpr h.scratch_buf lit dst_off
      o_whead o_wnext o_wtail o_arena cnt Js_3) m_in := by
  have hac_in : scr_in[fkhAcap]? = some acap := hsok_in.2.2.2.2
  have hlit : lit.toNat < 2 * mv.toNat :=
    Nat.lt_of_lt_of_le hlit_nv (Nat.mul_le_mul_left 2 hnv_le)
  have hcnt_pos : 0 < cnt.toNat := Nat.lt_trans (d_true rfl) hcnt
  have hfit_in := fidK6BufOk_fit hok_in; have hlt_in := fidK6BufOk_len_lt hok_in
  rw [hmv_in, hac_in, Option.getD_some, Option.getD_some] at hfit_in
  have hi_f : 4224 + 47 * mv.toNat + dst_off.toNat < scr_in.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hcnt_pos) hdst_fit) _) hfit_in
  have hi_wh : 4224 + 11 * mv.toNat + lit.toNat < scr_in.length := k_rlen 11 2 hlit hfit_in rfl
  refine scr_off_load_wp (scr_base_add_lt ho_ar hi_f hlt_in) hi_f hm_in ?_
  generalize hfw : scr_in[4224 + 47 * mv.toNat + dst_off.toNat]'hi_f = first_w
  have hfw_lt : first_w.toNat < 8 * mv.toNat := by
    rw [← hfw, scr_getElem_getD hi_f]; simpa only [Nat.add_zero] using hw_in 0 hcnt_pos
  refine scr_off_store_wp (scr_base_add_lt ho_wh hi_wh hlt_in) hi_wh hm_in fun m0 hm0 => ?_
  have hb0 := shrink_bufOk_set_outside (idx := 4224 + 11 * mv.toNat + lit.toNat) (v := first_w)
    hok_in hmv_in rfl (Or.inr (Or.inl (scr_in_lo29 11 2 hlit)))
  have hs0 := shrinkInv_k_ge (idx := 4224 + 11 * mv.toNat + lit.toNat) (v := first_w)
    hsok_in hi_wh scr_ge4224
  have hw0 : ∀ q < cnt.toNat,
      ((scr_in.set (4224 + 11 * mv.toNat + lit.toNat) first_w)[
        4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat :=
    fun q hq => by rw [List.getElem?_set_ne (k_rne_ar 11 2 hlit rfl)]; exact hw_in q hq
  let RelinkOk : BitVec 32 → BitVec 32 → List (BitVec 32) → Prop := fun k prev_w scr1 =>
    (∀ q < cnt.toNat,
      scr1[4224 + 47 * mv.toNat + dst_off.toNat + q]? =
        scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?) ∧
    (∀ idx, idx ≠ 4224 + 11 * mv.toNat + lit.toNat →
      (∀ q (hq : q + 1 < k.toNat),
        idx ≠ 4224 + 13 * mv.toNat +
          (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat) →
      scr1[idx]? = scr_in[idx]?) ∧
    scr1[4224 + 11 * mv.toNat + lit.toNat]?.getD 0xFFFFFFFF#32 = first_w ∧
    prev_w = scr_in[4224 + 47 * mv.toNat + dst_off.toNat + (k.toNat - 1)]?.getD 0#32 ∧
    (∀ q (hq : q + 1 < k.toNat),
      (∀ a b, a < cnt.toNat → b < cnt.toNat → a ≠ b →
        (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + a]?.getD 0#32).toNat ≠
          (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + b]?.getD 0#32).toNat) →
      scr1[4224 + 13 * mv.toNat +
        (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
        scr_in[4224 + 47 * mv.toNat + dst_off.toNat + (q + 1)]?.getD 0#32)
  refine wp_while_state (ts := [i32, i32])
    (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ())) (fun st => cnt.toNat - st.1.toNat)
    (fun st m1 => ∃ scr1 : List (BitVec 32), 1 ≤ st.1.toNat ∧ st.1.toNat ≤ cnt.toNat ∧
      st.2.toNat < 8 * mv.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhNc]? = scr_in[fkhNc]? ∧ scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      scr1[fkhNv]? = some nv ∧ scr1[fkhAlen]? = some dst_off ∧
      scr1[fkhNunits]? = scr_in[fkhNunits]? ∧
      ShrinkInv scr0 scr1 mv acap ∧
      (∀ q < cnt.toNat,
        (scr1[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      RelinkOk st.1 st.2 scr1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL (1#32, first_w) m0
      ⟨_, Nat.le_refl 1, Nat.le_of_lt hcnt, hfw_lt, hb0.1, hb0.2.1,
        by rw [hb0.2.2.1, hac_in], hb0.2.2.2.1, hb0.2.2.2.2,
        by rw [List.getElem?_set_ne (k_hdr_ne rfl), hnv_in],
        by rw [List.getElem?_set_ne (k_hdr_ne rfl), hal_in],
        by rw [List.getElem?_set_ne (k_hdr_ne rfl)], hs0, hw0,
        ⟨fun _ _ => List.getElem?_set_ne (k_rne_ar 11 2 hlit rfl),
         fun _ hi _ => List.getElem?_set_ne hi.symm,
         by rw [List.getElem?_set_self hi_wh, Option.getD_some],
         by change first_w = scr_in[4224 + 47 * mv.toNat + dst_off.toNat + 0]?.getD 0#32
            rw [Nat.add_zero, ← hfw, scr_getElem_getD hi_f],
         fun _ hq => absurd hq (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))⟩, hm0⟩)) ?_
  rintro _ ⟨k, prev_w⟩ m1
    ⟨scr1, hk1_ge, hk1_le, hpw_lt, hok1, hmv1, hac1, hnc1, honc1, hnv1, hal1, hnu1,
      hs1, hw1, hrl1, hm1⟩ ih
  dsimp only at hk1_ge hk1_le hpw_lt hw1 hrl1 ih; rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1; have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  have hi_wn : 4224 + 13 * mv.toNat + prev_w.toNat < scr1.length := k_rlen 13 8 hpw_lt hfit1 rfl
  refine scr_jnz_ult (fun hk_lt => ?_) (fun hk_ge => ?_)
  · have hi_ac : 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat < scr1.length :=
      k_ar2_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hdst_fit) hfit1
    refine scr_add2_load_wp (scr_base_add2_lt ho_ar hi_ac hlt1) hi_ac hm1 ?_
    generalize hcw : scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_ac = cur_w
    have hcw_lt : cur_w.toNat < 8 * mv.toNat := by
      rw [← hcw, scr_getElem_getD hi_ac]; exact hw1 k.toNat hk_lt
    have hcw_in : cur_w = scr_in[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32 := by
      rw [← hcw, scr_getElem_getD hi_ac, hrl1.1 k.toNat hk_lt]
    refine scr_off_store_wp (scr_base_add_lt ho_wn hi_wn hlt1) hi_wn hm1 fun m2 hm2 => ?_
    have hk1 : (k + 1#32).toNat = k.toNat + 1 := scr_bv32_add1 (n_le_u32
      (Nat.le_trans (Nat.le_trans (Nat.succ_le_of_lt hk_lt) (Nat.le_trans (Nat.le_add_left _ _)
        hdst_fit)) (Nat.le_trans (Nat.le_add_left _ _) hfit1)) hlt1)
    refine head_wp_add (va := k) (vb := 1#32) rfl rfl ?_; dsimp only
    have hb2 := shrink_bufOk_set_outside (idx := 4224 + 13 * mv.toNat + prev_w.toNat) (v := cur_w)
      hok1 hmv1 rfl (Or.inr (Or.inl (scr_in_lo29 13 8 hpw_lt)))
    have hs2 := shrinkInv_k_ge (idx := 4224 + 13 * mv.toNat + prev_w.toNat) (v := cur_w)
      hs1 hi_wn scr_ge4224
    have hw2 : ∀ q < cnt.toNat,
        ((scr1.set (4224 + 13 * mv.toNat + prev_w.toNat) cur_w)[
          4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat :=
      fun q hq => by rw [List.getElem?_set_ne (k_rne_ar 13 8 hpw_lt rfl)]; exact hw1 q hq
    exact head_wp_jump rfl rfl (ih (k + 1#32, cur_w) m2
      (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
      ⟨_, hk1 ▸ Nat.le_trans hk1_ge (Nat.le_succ _), hk1 ▸ Nat.succ_le_of_lt hk_lt, hcw_lt,
        hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1], by rw [hb2.2.2.2.1, hnc1],
        by rw [hb2.2.2.2.2, honc1],
        by rw [List.getElem?_set_ne (k_hdr_ne rfl), hnv1],
        by rw [List.getElem?_set_ne (k_hdr_ne rfl), hal1],
        by rw [List.getElem?_set_ne (k_hdr_ne rfl), hnu1], hs2, hw2,
        ⟨fun q hq => by rw [List.getElem?_set_ne (k_rne_ar 13 8 hpw_lt rfl)]; exact hrl1.1 q hq,
         fun idx hi hq => by
           rw [List.getElem?_set_ne (by
             have := hq (k.toNat - 1) (hk1 ▸ Nat.sub_add_cancel hk1_ge ▸ Nat.lt_succ_self _)
             rw [hrl1.2.2.2.1]; exact this.symm)]
           exact hrl1.2.1 idx hi (fun q' hq' => hq q' (hk1 ▸ Nat.lt_succ_of_lt hq')),
         by rw [List.getElem?_set_ne (k_rne 11 2 13 hlit rfl).symm]; exact hrl1.2.2.1,
         by dsimp only; rw [hk1, Nat.add_sub_cancel]; exact hcw_in,
         fun q hq hinj => by
           dsimp only at hq; rw [hk1] at hq
           by_cases hqe : q = k.toNat - 1
           · subst hqe
             rw [← hrl1.2.2.2.1, List.getElem?_set_self hi_wn, Option.getD_some,
               Nat.sub_add_cancel hk1_ge, hcw_in]
           · have hlt_k : q + 1 < k.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq)
               (fun h => hqe (by rw [← h, Nat.add_sub_cancel]))
             have hne_pw : (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat ≠
                 prev_w.toNat := by
               rw [hrl1.2.2.2.1]; exact hinj q (k.toNat - 1)
                 (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) hlt_k) hk_lt)
                 (Nat.lt_trans (Nat.sub_lt hk1_ge (d_true rfl)) hk_lt) hqe
             rw [List.getElem?_set_ne (k_same_ne hne_pw).symm]
             exact hrl1.2.2.2.2 q hlt_k hinj⟩, hm2⟩)
  · have hk_eq : k.toNat = cnt.toNat := Nat.le_antisymm hk1_le hk_ge
    have hi_wt : 4224 + 45 * mv.toNat + lit.toNat < scr1.length := k_rlen 45 2 hlit hfit1 rfl
    refine scr_off_store_imm_wp (scr_base_add_lt ho_wn hi_wn hlt1) hi_wn hm1 fun _ hm2 =>
      scr_off_store_wp (scr_base_add_lt ho_wt hi_wt hlt1) (scr_len_set_lt hi_wt) hm2
        fun m3 hm3 => ?_
    have hb2 := shrink_bufOk_set_outside (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
      (v := (4294967295 : BitVec 32)) hok1 hmv1 rfl (Or.inr (Or.inl (scr_in_lo29 13 8 hpw_lt)))
    have hb3 := shrink_bufOk_set_outside (idx := 4224 + 45 * mv.toNat + lit.toNat) (v := prev_w)
      hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (scr_ge41 45)))
    have hs2 := shrinkInv_k_ge (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
      (v := (4294967295 : BitVec 32)) hs1 hi_wn scr_ge4224
    have hs3 := shrinkInv_k_ge (idx := 4224 + 45 * mv.toNat + lit.toNat) (v := prev_w)
      hs2 (scr_len_set_lt hi_wt) scr_ge4224
    refine head_wp_jump rfl rfl (hDone _ m3 hb3.1 hb3.2.1
      (by rw [hb3.2.2.1, hb2.2.2.1, hac1]) (by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1])
      (by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1])
      (by rw [List.getElem?_set_ne (k_hdr_ne rfl), List.getElem?_set_ne (k_hdr_ne rfl), hnv1])
      (by rw [List.getElem?_set_ne (k_hdr_ne rfl), List.getElem?_set_ne (k_hdr_ne rfl), hal1])
      (by rw [List.getElem?_set_ne (k_hdr_ne rfl), List.getElem?_set_ne (k_hdr_ne rfl), hnu1])
      hs3 (fun hinv0 => ?_) hm3)
    obtain ⟨hi_in, hsub_in, chs, hch_in, ws, hwl, hwnd, hwsub, hwget⟩ := hsem_in hinv0
    have hmv_n : (scr_in[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hmv_in, Option.getD_some]
    have hinj : ∀ a b, a < cnt.toNat → b < cnt.toNat → a ≠ b →
        (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + a]?.getD 0#32).toNat ≠
          (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + b]?.getD 0#32).toNat :=
      fun a b ha hb hne heq => by
        rw [hwget a ha, hwget b hb] at heq
        exact hne (nodup_getElem_inj hwnd (hwl.symm ▸ ha) (hwl.symm ▸ hb) heq)
    have hcm1_lt : cnt.toNat - 1 < cnt.toNat := Nat.sub_lt hcnt_pos (d_true rfl)
    have hcm1_ws : cnt.toNat - 1 < ws.length := hwl.symm ▸ hcm1_lt
    have hws_lt8 : ∀ q (hq : q < cnt.toNat), ws[q]'(hwl.symm ▸ hq) < 8 * mv.toNat :=
      fun q hq => hwget q hq ▸ hw_in q hq
    have hlast_ws : ws.getLast? = some (ws[cnt.toNat - 1]'hcm1_ws) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (hwl ▸ hcm1_ws)]; congr 2; rw [hwl]
    have hpw_n : prev_w.toNat = ws[cnt.toNat - 1]'hcm1_ws := by
      rw [hrl1.2.2.2.1, hk_eq, hwget (cnt.toNat - 1) hcm1_lt]
    have hpw_eq : prev_w = BitVec.ofNat 32 (ws[cnt.toNat - 1]'hcm1_ws) :=
      BitVec.eq_of_toNat_eq (by rw [hpw_n, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (hws_lt8 _ hcm1_lt) (n_mul_u32 8 hmv_hi rfl))])
    have hfw_eq : first_w = BitVec.ofNat 32 (ws[0]'(hwl.symm ▸ hcnt_pos)) :=
      BitVec.eq_of_toNat_eq (by
        rw [← hfw, scr_getElem_getD hi_f, ← Nat.add_zero (4224 + 47 * mv.toNat + dst_off.toNat),
          hwget 0 hcnt_pos, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (hws_lt8 0 hcnt_pos) (n_mul_u32 8 hmv_hi rfl))])
    cases ws with
    | nil => exact absurd hwl (Nat.ne_of_lt hcnt_pos)
    | cons w0 rest =>
      refine dk6_inv_origSubset_of_wshuffle_relink hi_in hsub_in hb3.1 hmv_n
        (by rw [hnv_in, Option.getD_some]; exact hlit_nv) hch_in hwnd hwsub ?_ ?_ ?_ ?_ ?_
      · intro idx h1 h2 h3
        rw [List.getElem?_set_ne h2.symm,
          List.getElem?_set_ne (by rw [hpw_n]; exact (h3 _ (List.getElem_mem hcm1_ws)).symm)]
        exact hrl1.2.1 idx h1 (fun q hq => by
          have hq_c : q < cnt.toNat := Nat.lt_trans (Nat.lt_succ_self _) (hk_eq ▸ hq)
          rw [hwget q hq_c]; exact h3 _ (List.getElem_mem (hwl.symm ▸ hq_c)))
      · dsimp only
        rw [List.getElem?_set_ne (k_rne 11 2 45 hlit rfl).symm,
          List.getElem?_set_ne (k_rne 11 2 13 hlit rfl).symm, hrl1.2.2.1, hfw_eq]; rfl
      · intro i hi
        have hi1_c : i + 1 < cnt.toNat := hwl ▸ hi
        have hi_c : i < cnt.toNat := Nat.lt_trans (Nat.lt_succ_self _) hi1_c
        have hwi_lt := hws_lt8 i hi_c
        have hne_last : (w0 :: rest)[i]'(hwl.symm ▸ hi_c) ≠ prev_w.toNat := by
          rw [hpw_n]; intro heq
          have he := nodup_getElem_inj hwnd (hwl.symm ▸ hi_c) hcm1_ws heq
          rw [he, Nat.sub_add_cancel hcnt_pos] at hi1_c; exact Nat.lt_irrefl _ hi1_c
        rw [List.getElem?_set_ne (k_rne 13 8 45 hwi_lt rfl).symm,
          List.getElem?_set_ne (k_same_ne hne_last).symm,
          ← hwget i hi_c, hrl1.2.2.2.2 i (hk_eq.symm ▸ hi1_c) hinj]
        exact BitVec.eq_of_toNat_eq (by
          rw [hwget (i + 1) hi1_c, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans (hws_lt8 (i + 1) hi1_c) (n_mul_u32 8 hmv_hi rfl))])
      · intro w hw; rw [hlast_ws] at hw; injection hw with hw; subst hw
        rw [List.getElem?_set_ne (k_rne 13 8 45 (hws_lt8 _ hcm1_lt) rfl).symm,
          ← hpw_n, List.getElem?_set_self hi_wn, Option.getD_some]; rfl
      · rw [hlast_ws, List.getElem?_set_self (scr_len_set_lt hi_wt), Option.getD_some]; exact hpw_eq

public theorem shrink_wshuffle_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv nv mc acap dst_off o_whead o_wnext o_wtail o_arena : BitVec 32}
    {cont : Expr Val Cont [Ty.bool]}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hmc : mc.toNat = 4 * mv.toNat)
    (hdst_le : dst_off.toNat ≤ acap.toNat)
    (ho_wh : o_whead.toNat = 4224 + 11 * mv.toNat)
    (ho_wn : o_wnext.toNat = 4224 + 13 * mv.toNat)
    (ho_wt : o_wtail.toNat = 4224 + 45 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hnv_in : scr_in[fkhNv]? = some nv) (hal_in : scr_in[fkhAlen]? = some dst_off)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hsem_in : DefK6Inv scr0 → DefK6Inv scr_in ∧ DefK6OrigSubset scr0 scr_in)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hCont : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv → scr'[fkhAcap]? = some acap →
      scr'[fkhNc]? = scr_in[fkhNc]? → scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      scr'[fkhNunits]? = scr_in[fkhNunits]? →
      ShrinkInv scr0 scr' mv acap →
      (DefK6Inv scr0 → DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (shrinkWShuffleExpr hp h.scratch_buf nv mc acap dst_off
      o_whead o_wnext o_wtail o_arena cont) m_in := by
  have hnl : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat :=
    scr_bv32_shl1_nat (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv_le) (n_mul_u32 2 hmv_hi rfl))
  have hmc2 : (mc <<< (1 : Nat)).toNat = 8 * mv.toNat := by
    rw [scr_bv32_shl1_nat (by rw [hmc, ← Nat.mul_assoc]; exact n_mul_u32 8 hmv_hi rfl), hmc,
      ← Nat.mul_assoc]
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
  let LitSt (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidK6BufOk scr ∧ scr[fkhMaxV]? = some mv ∧ scr[fkhAcap]? = some acap ∧
    scr[fkhNc]? = scr_in[fkhNc]? ∧ scr[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
    scr[fkhNv]? = some nv ∧ scr[fkhAlen]? = some dst_off ∧ scr[fkhNunits]? = scr_in[fkhNunits]? ∧
    ShrinkInv scr0 scr mv acap ∧ (DefK6Inv scr0 → DefK6Inv scr ∧ DefK6OrigSubset scr0 scr) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  refine wp_while_state (fun lit : BitVec 32 => (lit, ())) (fun lit => 2 * nv.toNat - lit.toNat)
    (fun lit m1 => ∃ scr1 : List (BitVec 32), lit.toNat ≤ 2 * nv.toNat ∧ LitSt scr1 m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      hsok_in.2.2.2.2, rfl, rfl, hnv_in, hal_in, rfl, hsok_in, hsem_in, hm_in⟩)) ?_
  rintro _ lit m1
    ⟨scr1, hlit_le, hok1, hmv1, hac1, hnc1, honc1, hnv1, hal1, hnu1, hs1, hsem1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1; have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hlit_sh => ?_)
    (fun _ => hCont scr1 m1 hok1 hmv1 hac1 hnc1 honc1 hnu1 hs1 hsem1 hm1)
  have hlit_lt : lit.toNat < 2 * nv.toNat := by rw [hnl] at hlit_sh; exact hlit_sh
  have hlit_mv : lit.toNat < 2 * mv.toNat :=
    Nat.lt_of_lt_of_le hlit_lt (Nat.mul_le_mul_left 2 hnv_le)
  have hi_wh1 : 4224 + 11 * mv.toNat + lit.toNat < scr1.length := k_rlen 11 2 hlit_mv hfit1 rfl
  refine scr_off_load_wp (scr_base_add_lt ho_wh hi_wh1 hlt1) hi_wh1 hm1 ?_
  generalize hw0_eq : scr1[4224 + 11 * mv.toNat + lit.toNat]'hi_wh1 = w0
  refine wp_while_state (ts := [i32, i32])
    (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
    (fun st => acap.toNat - (dst_off.toNat + st.2.toNat))
    (fun st m2 => ∃ scr2 : List (BitVec 32),
      dst_off.toNat + st.2.toNat ≤ acap.toNat ∧
      FidK6BufOk scr2 ∧ scr2[fkhMaxV]? = some mv ∧ scr2[fkhAcap]? = some acap ∧
      scr2[fkhNc]? = scr_in[fkhNc]? ∧ scr2[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      scr2[fkhNv]? = some nv ∧ scr2[fkhAlen]? = some dst_off ∧
      scr2[fkhNunits]? = scr_in[fkhNunits]? ∧
      ShrinkInv scr0 scr2 mv acap ∧
      (∀ q < st.2.toNat,
        (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (DefK6Inv scr0 → DefK6Inv scr2 ∧ DefK6OrigSubset scr0 scr2 ∧
        ∃ chains, DefK6WatchesOkWith scr2 chains ∧
          ∃ (ws_acc ws_rem : List Nat) (hlen_acc : ws_acc.length = st.2.toNat),
            ws_acc ++ ws_rem = chains[lit.toNat]?.getD [] ∧
            DefK6WChain scr2 mv.toNat st.1 ws_rem ∧
            ∀ q (hq : q < st.2.toNat),
              (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat =
                ws_acc[q]'(hlen_acc.symm ▸ hq)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
    (fun _ hL1 => head_wp_jump rfl rfl (hL1 (w0, 0#32) m1
      ⟨scr1, by change dst_off.toNat + 0 ≤ acap.toNat; rwa [Nat.add_zero],
        hok1, hmv1, hac1, hnc1, honc1, hnv1, hal1, hnu1, hs1,
        fun _ hq => absurd hq (Nat.not_lt_zero _),
        fun hinv0 => by
          have ⟨hi1, hsub1⟩ := hsem1 hinv0; obtain ⟨chs, hch1⟩ := hi1.2.2.2.1
          have hch_lit := (hch1.2.2.1 lit.toNat (by rw [hnv1, Option.getD_some]; exact hlit_lt)).1
          rw [hmv1, Option.getD_some, List.getElem?_eq_getElem hi_wh1,
            Option.getD_some, hw0_eq] at hch_lit
          exact ⟨hi1, hsub1, chs, hch1, [], chs[lit.toNat]?.getD [], rfl, rfl, hch_lit,
            fun _ hq => absurd hq (Nat.not_lt_zero _)⟩, hm1⟩)) ?_
  rintro _ ⟨w, cnt⟩ m2
    ⟨scr2, hdc_le, hok2, hmv2, hac2, hnc2, honc2, hnv2, hal2, hnu2, hs2, hw2, hsem2, hm2⟩ ih2
  dsimp only at hdc_le hw2 hsem2 ih2; rw [Blocks.get_here]; dsimp only
  have hfit2 := fidK6BufOk_fit hok2; have hlt2 := fidK6BufOk_len_lt hok2
  rw [hmv2, hac2, Option.getD_some, Option.getD_some] at hfit2
  have hsem2_buf : DefK6Inv scr0 →
      WShuffleBufSem scr0 scr2 mv.toNat lit.toNat dst_off.toNat cnt.toNat := fun hinv0 => by
    obtain ⟨hi2, hsub2, chs, hch2, ws_acc, ws_rem, hlen_acc, hcat, _, hget_acc⟩ := hsem2 hinv0
    have hlit_ch : lit.toNat < chs.length := by rw [hch2.1, hnv2, Option.getD_some]; exact hlit_lt
    have hch_nd : (chs[lit.toNat]?.getD []).Nodup := by
      rw [List.getElem?_eq_getElem hlit_ch, Option.getD_some]
      exact nodup_mem_of_flatten hch2.2.1 _ (List.getElem_mem hlit_ch)
    rw [← hcat] at hch_nd
    exact ⟨hi2, hsub2, chs, hch2, ws_acc, hlen_acc, (List.nodup_append.mp hch_nd).1,
      fun x hx => by rw [← hcat]; exact List.mem_append_left _ hx, hget_acc⟩
  refine wp_join0
    (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
      scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
      scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      scr3[fkhNv]? = some nv ∧ scr3[fkhAlen]? = some dst_off ∧
      scr3[fkhNunits]? = scr_in[fkhNunits]? ∧
      ShrinkInv scr0 scr3 mv acap ∧
      (∀ q < cnt.toNat,
        (scr3[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (DefK6Inv scr0 → WShuffleBufSem scr0 scr3 mv.toNat lit.toNat dst_off.toNat cnt.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
    (fun _ m3 h3 => Exists.elim h3 fun scr3 hs3' => by
      rcases hs3' with ⟨hok3, hmv3, hac3, hnc3, honc3, hnv3, hal3, hnu3, hs3, hw3, hsem3, hm3⟩
      rw [Blocks.get_here]
      refine wp_join0 (fun m4 => ∃ scr4 : List (BitVec 32), LitSt scr4 m4)
        (fun _ m4 h4 => Exists.elim h4 fun scr4 hs4' => by
          rw [Blocks.get_here]
          have hl1 := scr_bv32_add1 (n_succ_lt_u32 2 hlit_mv hmv_hi rfl)
          refine head_wp_add (va := lit) (vb := 1#32) rfl rfl ?_; dsimp only
          exact head_wp_jump rfl rfl (ih (lit + 1#32) m4
            (hl1 ▸ Nat.sub_lt_sub_left hlit_lt (Nat.lt_succ_self _))
            ⟨scr4, hl1 ▸ Nat.succ_le_of_lt hlit_lt, hs4'⟩))
        (fun _ hJs3 => ?_)
      refine scr_jnz_ugt_imm (fun hcnt_gt1 => ?_)
        (fun _ => head_wp_jump rfl rfl (hJs3 m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hnv3,
          hal3, hnu3, hs3, fun hinv0 => let h := hsem3 hinv0; ⟨h.1, h.2.1⟩, hm3⟩))
      change 1 < cnt.toNat at hcnt_gt1
      exact shrink_wshuffle_swap_wp (lit := lit) hRand hmv_lo hmv_hi ho_ar
        hdc_le hok3 hmv3 hal3 hs3 hw3 hsem3 hm3
        (fun scr4 m4 hok4 hmv4 hac4 hnc4 honc4 hnv4 hal4 hnu4 hs4 hw4 hsem4 hm4 =>
          shrink_wshuffle_relink_wp hmv_lo hmv_hi hnv_le hlit_lt hcnt_gt1
            hdc_le ho_wh ho_wn ho_wt ho_ar hok4 hmv4 (by rw [hnv4, hnv3]) hal4 hs4 hw4 hsem4 hm4
            (fun scr5 m5 hok5 hmv5 hac5 hnc5 honc5 hnv5 hal5 hnu5 hs5 hsem5 hm5 =>
              hJs3 m5 ⟨scr5, hok5, hmv5, hac5, hnc5.trans hnc4 |>.trans hnc3,
                honc5.trans honc4 |>.trans honc3, hnv5, hal5,
                hnu5.trans hnu4 |>.trans hnu3, hs5, hsem5, hm5⟩)))
    (fun _ hJs2 => ?_)
  refine head_wp_shl_imm (va := mc) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hw_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs2 m2 ⟨scr2, hok2, hmv2, hac2, hnc2, honc2, hnv2,
      hal2, hnu2, hs2, hw2, hsem2_buf, hm2⟩))
  have hw_mv : w.toNat < 8 * mv.toNat := by rw [hmc2] at hw_lt; exact hw_lt
  refine head_wp_add (va := dst_off) (vb := cnt) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hdc_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs2 m2 ⟨scr2, hok2, hmv2, hac2, hnc2, honc2, hnv2,
      hal2, hnu2, hs2, hw2, hsem2_buf, hm2⟩))
  have hdc_u32 : dst_off.toNat + cnt.toNat < 2 ^ 32 :=
    n_le_u32 (Nat.le_trans hdc_le (Nat.le_trans (Nat.le_add_left _ _) hfit2)) hlt2
  have hdc_sum : dst_off.toNat + cnt.toNat < acap.toNat := by
    rw [scr_bv32_add hdc_u32] at hdc_lt; exact hdc_lt
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := scr_bv32_add1 (n_le_u32
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.succ_le_of_lt hdc_sum))
      (Nat.le_trans (Nat.le_add_left _ _) hfit2)) hlt2)
  have hi_ac2 : 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat < scr2.length :=
    k_ar2_lt hdc_sum hfit2
  have hi_wn2 : 4224 + 13 * mv.toNat + w.toNat < scr2.length := k_rlen 13 8 hw_mv hfit2 rfl
  refine scr_add2_store_wp (scr_base_add2_lt ho_ar hi_ac2 hlt2) hi_ac2 hm2 fun m3 hm3 =>
    head_wp_add (va := cnt) (vb := 1#32) rfl rfl <|
    scr_off_load_wp (scr_base_add_lt ho_wn hi_wn2 hlt2) (scr_len_set_lt hi_wn2) hm3 ?_
  have hb3 := shrink_bufOk_set_outside (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat)
    (v := w) hok2 hmv2 rfl (Or.inr (Or.inr (scr_ge41_2 47)))
  have hs3 := shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) (v := w)
    hs2 hi_ac2 scr_ge4224_2
  have hw3 : ∀ q < (cnt + 1#32).toNat,
      ((scr2.set (4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) w)[
        4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
    rw [hcnt1]; intro q hq; by_cases hqc : q = cnt.toNat
    · subst hqc; rw [List.getElem?_set_self hi_ac2, Option.getD_some]; exact hw_mv
    · rw [List.getElem?_set_ne (k_same_ne (Ne.symm hqc))]
      exact hw2 q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hqc)
  exact head_wp_jump rfl rfl (ih2 (_, cnt + 1#32) m3 (by
      dsimp only; rw [hcnt1, ← Nat.add_assoc]
      exact Nat.sub_lt_sub_left hdc_sum (Nat.lt_succ_self _))
    ⟨_, by dsimp only; rw [hcnt1, ← Nat.add_assoc]; exact Nat.succ_le_of_lt hdc_sum,
      hb3.1, hb3.2.1, by rw [hb3.2.2.1, hac2], by rw [hb3.2.2.2.1, hnc2],
      by rw [hb3.2.2.2.2, honc2],
      by rw [List.getElem?_set_ne (k_hdr_ne2 rfl), hnv2],
      by rw [List.getElem?_set_ne (k_hdr_ne2 rfl), hal2],
      by rw [List.getElem?_set_ne (k_hdr_ne2 rfl), hnu2], hs3, hw3,
      fun hinv0 => by
        obtain ⟨hi2, hsub2, chs, hch2, ws_acc, ws_rem, hlen_acc, hcat, hwch, hget_acc⟩ :=
          hsem2 hinv0
        have hmv2_n : (scr2[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hmv2, Option.getD_some]
        have hal2_n : (scr2[fkhAlen]?.getD 0#32).toNat = dst_off.toNat := by
          rw [hal2, Option.getD_some]
        have ⟨hi3, hsub3⟩ := dk6_inv_origSubset_of_set_irrel hi2 hsub2 hb3.1
          (Or.inr (Or.inr (Or.inr (by rw [hmv2_n, hal2_n]; exact Nat.le_add_right _ _))))
        have hch3 := dk6_watchesWith_set_ar_hi
          (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) (v := w)
          hi2 hch2 hmv2_n (by rw [hal2_n]; exact Nat.le_add_right _ _)
        obtain ⟨ws_rem', hrem_eq, hwch'⟩ := dk6_wchain_step_of_lt hmv_hi hw_mv hwch
        have hw_next_eq :
            (scr2.set (4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) w)[
              4224 + 13 * mv.toNat + w.toNat]'(scr_len_set_lt hi_wn2) =
            scr2[4224 + 13 * mv.toNat + w.toNat]?.getD 0xFFFFFFFF#32 := by
          rw [List.getElem_set_ne (k_rne_ar 13 8 hw_mv rfl).symm,
            List.getElem?_eq_getElem hi_wn2, Option.getD_some]
        refine ⟨hi3, hsub3, chs, hch3, ws_acc ++ [w.toNat], ws_rem',
          by dsimp only; rw [List.length_append, hlen_acc, hcnt1]; rfl,
          by simp [← hcat, hrem_eq],
          by dsimp only; rw [hw_next_eq]
             refine dk6_wchain_congr (fun w' hw' => List.getElem?_set_ne (by
               have hmem : w' ∈ chs[lit.toNat]?.getD [] := by
                 rw [← hcat, hrem_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw')
               have hnc2_4 : (scr2[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
                 have := hok2.2.2.2.2.1; rwa [hmv2, Option.getD_some] at this
               exact (k_rne_ar 13 8 (n_2lt8 (hch2.2.2.2.1 lit.toNat
                 (by rw [hnv2, Option.getD_some]; exact hlit_lt) w' hmem).1 hnc2_4) rfl).symm))
               hwch',
          fun q hq => by
            dsimp only at hq; rw [hcnt1] at hq
            by_cases hqc : q = cnt.toNat
            · subst hqc
              rw [List.getElem?_set_self hi_ac2, Option.getD_some,
                List.getElem_append_right (hlen_acc ▸ Nat.le_refl _)]
              simp [hlen_acc]
            · have hq_c := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hqc
              rw [List.getElem?_set_ne (k_same_ne (Ne.symm hqc)),
                List.getElem_append_left (hlen_acc.symm ▸ hq_c)]
              exact hget_acc q hq_c⟩, hm3⟩)

/-! ## 3. Tail Phase WP (`shrink_tail_wp`) -/

private theorem shrink_tail_core_scan_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv onc o_cl_meta o_cl_aux : BitVec 32}
    (_hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (honc : onc.toNat ≤ 4 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (honc_in : scr_in[fkhOrigNc]? = some onc)
    (hpre_lo : ∀ i < m8PosMask, scr_in[i]? = scr0[i]?)
    (hpre_hi : ∀ i, 4132 ≤ i → i < fkhGenLo → scr_in[i]? = scr0[i]?)
    (hlen0 : scr_in.length = scr0.length)
    (hsem_in : DefK6Inv scr0 → DefK6CoreUnsat scr_in ∧ DefK6OrigSubset scr0 scr_in)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hRet : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr0.length →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr0[i]?) →
      (DefK6Inv scr0 → ok = true →
        DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (shrinkTailCoreScanExpr h.scratch_buf o_cl_meta o_cl_aux) m_in := by
  have hfit_in := fidK6BufOk_fit hok_in; have hlt_in := fidK6BufOk_len_lt hok_in
  rw [hmv_in, Option.getD_some] at hfit_in
  refine wp_while_state (fun z : BitVec 32 => (z, ())) (fun z => 128 - z.toNat)
    (fun z m1 => ∃ scr1 : List (BitVec 32), z.toNat ≤ 128 ∧ scr1.length = scr_in.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr0[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr1[i]? = scr0[i]?) ∧
      scr1[fkhMaxV]? = some mv ∧ scr1[fkhOrigNc]? = some onc ∧
      (DefK6Inv scr0 → DefK6CoreUnsat scr1 ∧ DefK6OrigSubset scr0 scr1) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hLz => head_wp_jump rfl rfl (hLz 0#32 m_in ⟨scr_in, Nat.zero_le _, rfl,
      hpre_lo, hpre_hi, hmv_in, honc_in, hsem_in, hm_in⟩)) ?_
  rintro _ z m1 ⟨scr1, hz_le, hl1, hlo1, hhi1, hmv1, honc1, hsem1, hm1⟩ ihz
  rw [Blocks.get_here]; dsimp only
  have hfit1 : 4224 + 47 * mv.toNat + (scr_in[fkhAcap]?.getD 0#32).toNat ≤ scr1.length :=
    hl1 ▸ hfit_in
  refine scr_jnz_ult_imm (fun hz_lt => ?_) (fun _ => ?_)
  · change z.toNat < 128 at hz_lt
    have hz1 : (z + 1#32).toNat = z.toNat + 1 :=
      scr_bv32_add1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hz_lt) (d_true rfl))
    have hz_lt4130 : 4002 + z.toNat < 4130 := Nat.add_lt_add_left hz_lt 4002
    have hz_len : 4002 + z.toNat < scr1.length :=
      Nat.lt_trans hz_lt4130 (k_hdr_lt hfit1 (i := 4130) rfl)
    refine scr_imm_off_store_imm_wp (scr_base_add (show (4002 : BitVec 32).toNat = 4002 from rfl)
      (Nat.lt_trans hz_lt4130 (d_true rfl))) hz_len hm1 fun m2 hm2 =>
      head_wp_add (va := z) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl (ihz (z + 1#32) m2
        (hz1 ▸ Nat.sub_lt_sub_left hz_lt (Nat.lt_succ_self _))
        ⟨_, hz1 ▸ Nat.succ_le_of_lt hz_lt, by rw [List.length_set, hl1],
          fun i hi => by
            rw [List.getElem?_set_ne
              (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right 4002 _))), hlo1 i hi],
          fun i hi1 hi2 => by
            rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans hz_lt4130
              (Nat.lt_of_lt_of_le (d_true rfl) hi1))), hhi1 i hi1 hi2],
          by rw [List.getElem?_set_ne (n_ne_lt_d hz_lt4130 rfl)]; exact hmv1,
          by rw [List.getElem?_set_ne (n_ne_lt_d hz_lt4130 rfl)]; exact honc1,
          fun hinv0 => have h := hsem1 hinv0
            dk6_coreUnsat_origSubset_of_set_lt4132 (Nat.lt_trans hz_lt4130 (d_true rfl)) h.1 h.2,
          hm2⟩)
  · have hl_4194 : 4194 < scr1.length := k_hdr_lt hfit1 rfl
    have honc1_val : scr1[4194]'hl_4194 = onc :=
      Option.some.inj ((List.getElem?_eq_getElem hl_4194).symm.trans honc1)
    refine scr_imm_load_wp (n := 4194) rfl hl_4194 hm1 ?_
    rw [honc1_val]
    let MaskCov : Nat → List (BitVec 32) → Prop := fun lim scr2 =>
      ∀ cid < lim, dk6IsCore scr2 cid →
        let eid := dk6Aux scr2 cid
        let idx := eid % 2048
        let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
        idx < 2048 ∧ (scr2[mbase + idx / 32]?.getD 0#32) ≠ 0#32
    let ScanSt (lim : Nat) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
      scr.length = scr_in.length ∧ (∀ i < m8PosMask, scr[i]? = scr0[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr[i]? = scr0[i]?) ∧
      scr[fkhMaxV]? = some mv ∧ scr[fkhOrigNc]? = some onc ∧
      (DefK6Inv scr0 → DefK6CoreUnsat scr ∧ DefK6OrigSubset scr0 scr) ∧ MaskCov lim scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
    refine wp_while_state (ts := [i32, Ty.bool])
      (fun st : BitVec 32 × Bool => (st.1, st.2, ())) (fun st => onc.toNat - st.1.toNat)
      (fun st m2 => ∃ scr2 : List (BitVec 32), st.1.toNat ≤ onc.toNat ∧ ScanSt st.1.toNat scr2 m2)
      (fun _ hLi => head_wp_jump rfl rfl (hLi (0#32, false) m1
        ⟨scr1, Nat.zero_le _, hl1, hlo1, hhi1, hmv1, honc1, hsem1,
          fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩)) ?_
    rintro _ ⟨i, any⟩ m2 ⟨scr2, hi_le, hl2, hlo2, hhi2, hmv2, honc2, hsem2, hcov2, hm2⟩ ihi
    dsimp only at hi_le hcov2 ihi; rw [Blocks.get_here]; dsimp only
    have hfit2 : 4224 + 47 * mv.toNat + (scr_in[fkhAcap]?.getD 0#32).toNat ≤ scr2.length :=
      hl2 ▸ hfit_in
    have hlt2 : scr2.length < 2 ^ 30 := hl2 ▸ hlt_in
    refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
    · have hi_4 : i.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hi_lt honc
      have hi1 : (i + 1#32).toNat = i.toNat + 1 := scr_bv32_add1 (n_succ_lt_u32 4 hi_4 hmv_hi rfl)
      have hi33 : 4224 + 33 * mv.toNat + i.toNat < scr2.length := k_rlen 33 4 hi_4 hfit2 rfl
      have hi37 : 4224 + 37 * mv.toNat + i.toNat < scr2.length := k_rlen 37 4 hi_4 hfit2 rfl
      refine wp_join_group (ts := [Ty.bool])
        (fun _ m3 => ∃ scr3 : List (BitVec 32), ScanSt (i.toNat + 1) scr3 m3)
        (fun _ pn m3 h3 => Exists.elim h3 fun scr3 hs3 => by
          rw [Blocks.get_here]; refine head_wp_add (va := i) (vb := 1#32) rfl rfl ?_; dsimp only
          exact head_wp_jump rfl rfl (ihi (i + 1#32, pn.fst) m3
            (hi1 ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
            ⟨scr3, hi1 ▸ Nat.succ_le_of_lt hi_lt, hi1 ▸ hs3⟩))
        (fun _ hJstep => ?_)
      refine scr_off_load_wp (scr_base_add_lt ho_meta hi33 hlt2) hi33 hm2 ?_
      refine scr_jnz_and_ne0 (fun _ => ?_)
        (fun hncore => head_wp_jump rfl rfl (hJstep (any, ()) m2 ⟨scr2, hl2, hlo2, hhi2,
          hmv2, honc2, hsem2, fun c hc hco => by
            by_cases hci : c = i.toNat
            · subst hci; dsimp only [dk6IsCore, dk6Meta] at hco
              rw [hmv2, Option.getD_some, List.getElem?_eq_getElem hi33, Option.getD_some] at hco
              exact absurd hncore hco
            · exact hcov2 c (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hci) hco, hm2⟩))
      refine scr_off_load_wp (scr_base_add_lt ho_aux hi37 hlt2) hi37 hm2 ?_
      generalize heid : scr2[4224 + 37 * mv.toNat + i.toNat]'hi37 = eid
      refine head_wp_and (va := eid) (vb := 2047#32) rfl rfl ?_; dsimp only
      refine wp_join_group (ts := [i32])
        (fun pm m3 =>
          (pm.fst = 4002#32 ∧ eid.toNat / 2048 = 0 ∨ pm.fst = 4066#32 ∧ eid.toNat / 2048 ≠ 0) ∧
          m3 = m2)
        (fun _ pm m3 h3 => by
          rcases h3 with ⟨hpm, rfl⟩; rw [Blocks.get_here]
          have hpm_disj := hpm.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
          obtain ⟨hw_lo, hw_hi⟩ := widx_lt_of_mask (eid := eid) hpm_disj
          have hw_lt : (pm.fst + (eid &&& 2047#32) >>> (5 : Nat)).toNat < scr2.length :=
            Nat.lt_trans hw_hi (k_hdr_lt hfit2 (i := 4130) rfl)
          refine head_wp_lshr_imm (va := eid &&& 2047#32) (c := 5) rfl rfl <|
            head_wp_add (va := pm.fst) (vb := (eid &&& 2047#32) >>> (5 : Nat)) rfl rfl <|
            scr_ptr_wp rfl <| scr_ptr_wp rfl <| scr_load_at_wp hw_lt hm2 <|
            head_wp_and (va := eid &&& 2047#32) (vb := 31#32) rfl rfl <|
            head_wp_shl (va := 1#32) (vb := (eid &&& 2047#32) &&& 31#32) rfl rfl <|
            head_wp_or rfl rfl <| scr_store_at_wp hw_lt hm2 fun m4 hm4 => ?_
          let widx := (pm.fst + (eid &&& 2047#32) >>> (5 : Nat)).toNat
          have hwidx_eq : widx =
              (if eid.toNat / 2048 = 0 then m8PosMask else m8NegMask) +
              (eid.toNat % 2048) / 32 := by
            have hand : (eid &&& 2047#32).toNat = eid.toNat % 2048 := by
              rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            have hshr : ((eid &&& 2047#32) >>> (5 : Nat)).toNat = (eid.toNat % 2048) / 32 := by
              rw [BitVec.toNat_ushiftRight, hand, Nat.shiftRight_eq_div_pow]
            have hlt64 : (eid.toNat % 2048) / 32 < 64 :=
              Nat.div_lt_of_lt_mul (Nat.mod_lt _ (d_true rfl))
            dsimp only [widx]; rcases hpm with ⟨hp, hdiv⟩ | ⟨hp, hdiv⟩
            · rw [hp, hdiv]; simp only [ite_true]
              rw [BitVec.toNat_add, hshr, show (4002#32 : BitVec 32).toNat = m8PosMask from rfl,
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hlt64 _) (d_true rfl))]
            · rw [hp]; split
              · exact absurd ‹_› hdiv
              · rw [BitVec.toNat_add, hshr, show (4066#32 : BitVec 32).toNat = m8NegMask from rfl,
                  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hlt64 _) (d_true rfl))]
          let v_or := scr2[widx]'hw_lt ||| (1#32 <<< (((eid &&& 2047#32) &&& 31#32).toNat % 32))
          have hv_or_eq : v_or = scr2[widx]'hw_lt ||| (1#32 <<< ((eid &&& 2047#32) &&& 31#32)) := by
            have hlt32 : ((eid &&& 2047#32) &&& 31#32).toNat < 32 := by
              rw [BitVec.toNat_and, show (31#32 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (d_true rfl)
            dsimp only [v_or]; rw [Nat.mod_eq_of_lt hlt32]; rfl
          have hw_ne_ge : ∀ a b, widx ≠ 4224 + a + b := fun _ _ =>
            Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hw_hi (d_true rfl)) scr_ge4224)
          exact head_wp_jump rfl rfl (hJstep (true, ()) m4 ⟨scr2.set widx v_or,
            by rw [List.length_set, hl2],
            fun j hj => by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hw_lo)),
              hlo2 j hj],
            fun j hj1 hj2 => by
              rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans hw_hi
                (Nat.lt_of_lt_of_le (d_true rfl) hj1))), hhi2 j hj1 hj2],
            by rw [List.getElem?_set_ne (n_ne_lt_d hw_hi rfl)]; exact hmv2,
            by rw [List.getElem?_set_ne (n_ne_lt_d hw_hi rfl)]; exact honc2,
            fun hinv0 => have h := hsem2 hinv0
              dk6_coreUnsat_origSubset_of_set_lt4132 (Nat.lt_trans hw_hi (d_true rfl)) h.1 h.2,
            fun c hc hco => by
              have hmv3 : (scr2.set widx v_or)[fkhMaxV]? = some mv := by
                rw [List.getElem?_set_ne (n_ne_lt_d hw_hi rfl)]; exact hmv2
              have haux_eq : dk6Aux (scr2.set widx v_or) c = dk6Aux scr2 c := by
                dsimp only [dk6Aux]; rw [hmv3, hmv2, Option.getD_some,
                  List.getElem?_set_ne (hw_ne_ge _ _)]
              have hco2 : dk6IsCore scr2 c := by
                dsimp only [dk6IsCore, dk6Meta] at hco ⊢
                rw [hmv3, Option.getD_some, List.getElem?_set_ne (hw_ne_ge _ _)] at hco
                rwa [hmv2, Option.getD_some]
              dsimp only; rw [haux_eq]
              by_cases hci : c = i.toNat
              · subst hci
                have heid_c : dk6Aux scr2 i.toNat = eid.toNat := by
                  dsimp only [dk6Aux]; rw [hmv2, Option.getD_some,
                    List.getElem?_eq_getElem hi37, Option.getD_some, heid]
                rw [heid_c, ← hwidx_eq]
                exact ⟨Nat.mod_lt _ (d_true rfl), by
                  rw [List.getElem?_set_self hw_lt, Option.getD_some, hv_or_eq]
                  exact dk6_mask_or_bit_ne0 _ eid⟩
              · have ⟨h1, h2⟩ := hcov2 c (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hci) hco2
                refine ⟨h1, ?_⟩
                by_cases hweq : (if dk6Aux scr2 c / 2048 = 0 then m8PosMask else m8NegMask) +
                    (dk6Aux scr2 c % 2048) / 32 = widx
                · rw [hweq, List.getElem?_set_self hw_lt, Option.getD_some, hv_or_eq]
                  exact dk6_mask_or_bit_ne0 _ eid
                · rw [List.getElem?_set_ne (Ne.symm hweq)]; exact h2, hm4⟩))
        (fun _ hJmb => ?_)
      refine head_wp_lshr_imm (va := eid) (c := 11) rfl rfl ?_; dsimp only
      have hdiv11 : (eid >>> (11 : Nat)).toNat = eid.toNat / 2048 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact scr_jnz_eq_imm
        (fun hz => head_wp_jump rfl rfl (hJmb (4002#32, ()) m2
          ⟨Or.inl ⟨rfl, by rw [← hdiv11, hz]; rfl⟩, rfl⟩))
        (fun hnz => head_wp_jump rfl rfl (hJmb (4066#32, ()) m2
          ⟨Or.inr ⟨rfl, fun h0 => hnz (BitVec.eq_of_toNat_eq (by rw [hdiv11, h0]; rfl))⟩, rfl⟩))
    · have hi_eq : i.toNat = onc.toNat := Nat.le_antisymm hi_le hi_ge
      have hcov_all : DefK6MaskCoversCore scr2 := by
        dsimp only [DefK6MaskCoversCore]; rw [honc2, Option.getD_some, ← hi_eq]; exact hcov2
      refine wp_join0
        (fun m3 => ∃ scr3 : List (BitVec 32), scr3.length = scr_in.length ∧
          (∀ i < m8PosMask, scr3[i]? = scr0[i]?) ∧
          (∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]?) ∧
          (DefK6Inv scr0 → DefK6CoreUnsat scr3 ∧ DefK6MaskCoversCore scr3 ∧
            DefK6OrigSubset scr0 scr3) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
        (fun _ m3 h3 => Exists.elim h3 fun scr3 hs3 => by
          rcases hs3 with ⟨hl3, hlo3, hhi3, hsem3, hm3⟩; rw [Blocks.get_here]
          exact head_wp_ret rfl (hRet any scr3 m3 (hl3.trans hlen0) hlo3 hhi3
            (fun hinv0 _ => hsem3 hinv0) hm3))
        (fun _ hJdone => ?_)
      refine head_wp_jnz (vc := any) rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJdone m2 ⟨scr2, hl2, hlo2, hhi2,
          fun hinv0 => have h := hsem2 hinv0; ⟨h.1, hcov_all, h.2⟩, hm2⟩))
      have h4130 : 4130 < scr2.length := k_hdr_lt hfit2 rfl
      have h4131 : 4131 < scr2.length := k_hdr_lt hfit2 rfl
      refine scr_imm_store_imm_wp (n := 4130) rfl h4130 hm2 fun _ hm3a =>
        scr_imm_store_imm_wp (n := 4131) rfl (scr_len_set_lt h4131) hm3a fun m3b hm3b =>
        head_wp_jump rfl rfl (hJdone m3b ⟨_, by simp only [List.length_set, hl2],
          fun i' hi' => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi' (d_true rfl))),
              List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi' (d_true rfl))), hlo2 i' hi'],
          fun i' hi1' hi2' => by
            rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true rfl) hi1')),
              List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true rfl) hi1')),
              hhi2 i' hi1' hi2'],
          fun hinv0 => by
            have ⟨hu2, hs2⟩ := hsem2 hinv0
            have ⟨hua, hsa⟩ := dk6_coreUnsat_origSubset_of_set_lt4132 (idx := 4130) (v := 1#32)
              (d_true rfl) hu2 hs2
            have ⟨hub, hsb⟩ := dk6_coreUnsat_origSubset_of_set_lt4132 (idx := 4131) (v := 1#32)
              (d_true rfl) hua hsa
            refine ⟨hub, ?_, hsb⟩
            intro c hc hco
            have hne_s : ∀ j, j ≠ 4130 → j ≠ 4131 →
                ((scr2.set 4130 (1 : BitVec 32)).set 4131 (1 : BitVec 32))[j]? = scr2[j]? :=
              fun _ h1 h2 => by rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
            have hmv3 := hne_s fkhMaxV (d_true rfl) (d_true rfl)
            have honc3 := hne_s fkhOrigNc (d_true rfl) (d_true rfl)
            rw [honc3] at hc
            have haux3 : dk6Aux ((scr2.set 4130 (1 : BitVec 32)).set 4131 (1 : BitVec 32)) c =
                dk6Aux scr2 c := by
              dsimp only [dk6Aux]; rw [hmv3, hne_s _ (k_hdr_ne rfl) (k_hdr_ne rfl)]
            have hco2 : dk6IsCore scr2 c := by
              dsimp only [dk6IsCore, dk6Meta] at hco ⊢
              rwa [hmv3, hne_s _ (k_hdr_ne rfl) (k_hdr_ne rfl)] at hco
            have ⟨h1, h2⟩ := hcov_all c hc hco2; rw [haux3]
            have hm_lt : (if dk6Aux scr2 c / 2048 = 0 then m8PosMask else m8NegMask) +
                (dk6Aux scr2 c % 2048) / 32 < 4130 := by
              have h64 : (dk6Aux scr2 c % 2048) / 32 < 64 :=
                Nat.div_lt_of_lt_mul (Nat.mod_lt _ (d_true rfl))
              split
              · exact Nat.lt_trans (Nat.add_lt_add_left h64 m8PosMask) (d_true rfl)
              · exact Nat.add_lt_add_left h64 m8NegMask
            exact ⟨h1, by rw [hne_s _ (Nat.ne_of_lt hm_lt)
              (Nat.ne_of_lt (Nat.lt_trans hm_lt (d_true rfl)))]; exact h2⟩, hm3b⟩)

public theorem shrink_tail_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {tick_lim mv acap onc nunits o_units o_cl_meta o_cl_aux : BitVec 32}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (honc : onc.toNat ≤ 4 * mv.toNat) (hnu : nunits.toNat ≤ 4 * mv.toNat)
    (ho_units : o_units.toNat = 4224 + 41 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (honc_in : scr_in[fkhOrigNc]? = some onc) (hnc_in : scr_in[fkhNc]? = some onc)
    (hnu_in : scr_in[fkhNunits]? = some nunits)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hsem_in : DefK6Inv scr0 → DefK6Inv scr_in ∧ DefK6OrigSubset scr0 scr_in)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hSpec : ∀ (ok : Bool) (fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_fuel fuel'
      scr'.length = scr0.length → fuel'.toNat ≤ h.fuel.toNat →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr0[i]?) →
      (DefK6Inv scr0 → ok = true →
        DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (shrinkTailExpr hp tick_lim h.scratch_buf nunits o_units o_cl_meta o_cl_aux) m_in := by
  let TailSt (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidK6BufOk scr ∧ scr[fkhMaxV]? = some mv ∧ scr[fkhAcap]? = some acap ∧
    scr[fkhOrigNc]? = some onc ∧ scr[fkhNc]? = some onc ∧ scr[fkhNunits]? = some nunits ∧
    ShrinkInv scr0 scr mv acap ∧ (DefK6Inv scr0 → DefK6Inv scr ∧ DefK6OrigSubset scr0 scr) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  refine wp_while_state (fun ui : BitVec 32 => (ui, ())) (fun ui => nunits.toNat - ui.toNat)
    (fun ui m1 => ∃ scr1 : List (BitVec 32), ui.toNat ≤ nunits.toNat ∧ TailSt scr1 m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      hsok_in.2.2.2.2, honc_in, hnc_in, hnu_in, hsok_in, hsem_in, hm_in⟩)) ?_
  rintro _ ui m1 ⟨scr1, hui_le, hok1, hmv1, hac1, honc1, hnc1, hnu1, hs1, hsem1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1; have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hui_lt => ?_) (fun _ => ?_)
  · have hbase1 : fidK6Base ≤ scr1.length := Nat.le_trans (d_true rfl)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit1))
    refine wp_call_of_spec _ _ (hRand (hp, ui, ()) m1 _ X
      ⟨h, scr1, R, hbase1, hm1, fun rj scr2 m2 hl2 hpres2 hrj0 hrj_lt hm2 => ?_⟩)
    dsimp only
    have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
    have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2
      (hs1.1 ▸ Nat.le_of_lt (k_hdr_lt hfit1 (i := 4215) rfl))
    have hnu2 : scr2[fkhNunits]? = some nunits := by
      rw [hpres2 fkhNunits (k_hdr_lt hfit1 rfl) (Or.inr (d_true rfl)), hnu1]
    have hsem2 : DefK6Inv scr0 → DefK6Inv scr2 ∧ DefK6OrigSubset scr0 scr2 := fun hinv0 =>
      have h := hsem1 hinv0; dk6_inv_origSubset_of_pickRandom h.1 h.2 hb2.1 hpres2
    have hui_4 : ui.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hui_lt hnu
    have hui1 : (ui + 1#32).toNat = ui.toNat + 1 := scr_bv32_add1 (n_succ_lt_u32 4 hui_4 hmv_hi rfl)
    refine wp_join0 (fun m3 => ∃ scr3 : List (BitVec 32), TailSt scr3 m3)
      (fun _ m3 h3 => Exists.elim h3 fun scr3 hs3 => by
        rw [Blocks.get_here]; refine head_wp_add (va := ui) (vb := 1#32) rfl rfl ?_; dsimp only
        exact head_wp_jump rfl rfl (ih (ui + 1#32) m3
          (hui1 ▸ Nat.sub_lt_sub_left hui_lt (Nat.lt_succ_self _))
          ⟨scr3, hui1 ▸ Nat.succ_le_of_lt hui_lt, hs3⟩))
      (fun _ hJs1 => ?_)
    have hfit2 := fidK6BufOk_fit hb2.1; have hlt2 := fidK6BufOk_len_lt hb2.1
    rw [hb2.2.1, hb2.2.2.1, hac1, Option.getD_some, Option.getD_some] at hfit2
    refine scr_jnz_ne (fun hrj_ne => ?_)
      (fun _ => head_wp_jump rfl rfl (hJs1 m2 ⟨scr2, hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1],
        by rw [hb2.2.2.2.2, honc1], by rw [hb2.2.2.2.1, hnc1], hnu2, hs2, hsem2, hm2⟩))
    have hrj_ui : rj.toNat < ui.toNat := by
      by_cases huiz : ui = 0#32
      · exact absurd ((hrj0 huiz).trans huiz.symm) hrj_ne
      · exact hrj_lt (Nat.pos_of_ne_zero fun h => huiz (BitVec.eq_of_toNat_eq h))
    have hrj_4 : rj.toNat < 4 * mv.toNat := Nat.lt_trans hrj_ui hui_4
    have hi_u : 4224 + 41 * mv.toNat + ui.toNat < scr2.length := k_rlen 41 4 hui_4 hfit2 rfl
    have hi_j : 4224 + 41 * mv.toNat + rj.toNat < scr2.length := k_rlen 41 4 hrj_4 hfit2 rfl
    refine scr_off_swap_wp (scr_base_add_lt ho_units hi_u hlt2) (scr_base_add_lt ho_units hi_j hlt2)
      hi_u hi_j hm2 fun m3 hm3 => ?_
    have hb3a := shrink_bufOk_set_outside (idx := 4224 + 41 * mv.toNat + ui.toNat)
      (v := scr2[4224 + 41 * mv.toNat + rj.toNat]'hi_j)
      hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (scr_ge41 41)))
    have hb3b := shrink_bufOk_set_outside (idx := 4224 + 41 * mv.toNat + rj.toNat)
      (v := scr2[4224 + 41 * mv.toNat + ui.toNat]'hi_u)
      hb3a.1 hb3a.2.1 rfl (Or.inr (Or.inr (scr_ge41 41)))
    have hs3a := shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + ui.toNat)
      (v := scr2[4224 + 41 * mv.toNat + rj.toNat]'hi_j) hs2 hi_u scr_ge4224
    have hs3b := shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + rj.toNat)
      (v := scr2[4224 + 41 * mv.toNat + ui.toNat]'hi_u) hs3a (scr_len_set_lt hi_j) scr_ge4224
    exact head_wp_jump rfl rfl (hJs1 m3 ⟨_, hb3b.1, hb3b.2.1,
      by rw [hb3b.2.2.1, hb3a.2.2.1, hb2.2.2.1, hac1],
      by rw [hb3b.2.2.2.2, hb3a.2.2.2.2, hb2.2.2.2.2, honc1],
      by rw [hb3b.2.2.2.1, hb3a.2.2.2.1, hb2.2.2.2.1, hnc1],
      by rw [List.getElem?_set_ne (k_hdr_ne rfl), List.getElem?_set_ne (k_hdr_ne rfl), hnu2], hs3b,
      fun hinv0 => have h := hsem2 hinv0
        dk6_inv_origSubset_of_unit_swap h.1 h.2 (by rw [hb2.2.1, Option.getD_some])
          (by rw [hnu2, Option.getD_some]; exact hui_lt)
          (by rw [hnu2, Option.getD_some]; exact Nat.lt_trans hrj_ui hui_lt)
          hi_u hi_j hb3b.1, hm3⟩)
  · refine wp_call_of_spec _ _ (hSolve (hp, tick_lim, ()) m1 _ X
      ⟨h, scr1, R, hok1, by rw [honc1, hnc1]; exact Nat.le_refl _, hm1, fun sr scr2 fuel' m2 => ?_⟩)
    dsimp only; intro hok2 hl2 hpre2 honc2 hmv2 _ _ _ hfuel hsem_s hm2
    have hlo2 : ∀ i < m8PosMask, scr2[i]? = scr0[i]? := fun i hi => by
      rw [hpre2 i (Nat.lt_trans hi (d_true rfl)), hs1.2.1 i hi]
    have hhi2 : ∀ i, 4132 ≤ i → i < fkhGenLo → scr2[i]? = scr0[i]? := fun i hi1 hi2 => by
      rw [hpre2 i (Nat.lt_trans hi2 (d_true rfl)), hs1.2.2.1 i hi1 hi2]
    refine scr_jnz_ne64_imm
      (fun _ => head_wp_ret rfl (hSpec false fuel' scr2 m2 (hl2.trans hs1.1) hfuel hlo2 hhi2
        (fun _ h => by cases h) hm2)) (fun hsr20 => ?_)
    refine wp_call_of_spec _ _ (hCore (hp, ()) m2 _ X
      ⟨h.set_fuel fuel', scr2, R, hok2, hm2, fun scr3 m3 hl3 hpres3 hok3 hsem_c hm3 => ?_⟩)
    have hmv2' : scr2[fkhMaxV]? = some mv := by rw [hmv2, hmv1]
    have hfit2 := fidK6BufOk_fit hok2; rw [hmv2', Option.getD_some] at hfit2
    have hpres3' := hpres3; rw [hmv2', Option.getD_some] at hpres3'
    have hp3_lo : ∀ idx < 4224 + 6 * mv.toNat, scr3[idx]? = scr2[idx]? := fun idx hidx =>
      hpres3' idx (Nat.lt_of_lt_of_le hidx
        (Nat.le_trans (k_ble 6 47 rfl) (Nat.le_trans (Nat.le_add_right _ _) hfit2))) (Or.inl hidx)
    have hmv3 : scr3[fkhMaxV]? = some mv := by
      rw [hp3_lo fkhMaxV (Nat.lt_of_lt_of_le (d_true rfl) (Nat.le_add_right _ _)), hmv2']
    have honc3 : scr3[fkhOrigNc]? = some onc := by
      rw [hp3_lo fkhOrigNc (Nat.lt_of_lt_of_le (d_true rfl) (Nat.le_add_right _ _)), honc2, honc1]
    have hlo3 : ∀ i < m8PosMask, scr3[i]? = scr0[i]? := fun i hi => by
      rw [hp3_lo i (Nat.lt_of_lt_of_le (Nat.lt_trans hi (d_true rfl)) (Nat.le_add_right _ _)),
        hlo2 i hi]
    have hhi3 : ∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]? := fun i hi1 hi2 => by
      rw [hp3_lo i (Nat.lt_of_lt_of_le (Nat.lt_trans hi2 (d_true rfl)) (Nat.le_add_right _ _)),
        hhi2 i hi1 hi2]
    exact shrink_tail_core_scan_wp (h := h.set_fuel fuel') hmv_lo hmv_hi honc ho_meta ho_aux
      hok3 hmv3 honc3 hlo3 hhi3 (hl3.trans (hl2.trans hs1.1))
      (fun hinv0 => by
        have ⟨hi1, hsub1⟩ := hsem1 hinv0
        have ⟨hi2, horig12, hinc2⟩ := hsem_s hi1
        have ⟨_, horig23, hunsat3⟩ := hsem_c hi2
        exact ⟨hunsat3 (hinc2 hsr20),
          dk6_origSubset_of_origPres (dk6_origSubset_of_origPres hsub1 horig12) horig23⟩) hm3
      (fun ok scr4 m4 hl4 hlo4 hhi4 hsem4 hm4 =>
        hSpec ok fuel' scr4 m4 hl4 hfuel hlo4 hhi4 hsem4 hm4)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
