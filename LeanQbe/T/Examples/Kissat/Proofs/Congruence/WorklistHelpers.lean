/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Worklist Helpers & Invariants (`Proofs.Congruence.WorklistHelpers`)

Disjoint acyclic FIFO occurrence-bucket invariants (`CongOccListsOk`, `WlMergeBktOk`),
FrameCalc V2 `WlStOk` / `EvHeap` framing helpers, control-block arithmetic, and state-transition
lemmas shared by `WorklistInit`, `WorklistPhases`, `kissat_congruence_worklist_extract`, and
`kissat_congruence_worklist_merge`.
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 0. Pure `Nat` & Scratch-Layout Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem u32_m1_lt : 2 ^ 32 - 1 < 2 ^ 32 := d_true rfl
private theorem ite_pos {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private theorem ite_neg {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

private theorem add_lt_of_add2_lt {a b : Nat} (h : a + 2 < b) : a < b :=
  Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_succ (a + 1))) h

private theorem add1_lt_of_add2_lt {a b : Nat} (h : a + 2 < b) : a + 1 < b :=
  Nat.lt_trans (Nat.lt_succ_self (a + 1)) h

private theorem add_ne_add_of_ne {c a b : Nat} (h : a ≠ b) : c + a ≠ c + b :=
  fun he => h (Nat.add_left_cancel he)

private theorem lt_add_of_lt_le {a b c d : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c + d :=
  Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right c d))

private theorem add_lt_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2

private theorem add_lt_add_le {a b c d e : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d + e :=
  Nat.lt_of_lt_of_le (add_lt_le h1 h2) (Nat.le_add_right d e)

private theorem set_ite_length {α : Type _} {p : Prop} [Decidable p]
    {xs : List α} {i j : Nat} {a b : α} :
    (if p then xs.set i a else xs.set j b).length = xs.length := by
  by_cases hp : p
  · rw [ite_pos hp, List.length_set]
  · rw [ite_neg hp, List.length_set]

private theorem set_ite_getElem?_ne {α : Type _} {p : Prop} [Decidable p]
    {xs : List α} {i j k : Nat} {a b : α} (h1 : p → i ≠ k) (h2 : ¬p → j ≠ k) :
    (if p then xs.set i a else xs.set j b)[k]? = xs[k]? := by
  by_cases hp : p
  · rw [ite_pos hp]; exact List.getElem?_set_ne (h1 hp)
  · rw [ite_neg hp]; exact List.getElem?_set_ne (h2 hp)

private theorem mod3_add_ne {g u v k : Nat} (hu : g ≤ u)
    (hmu : (u - g) % 3 = 0) (hmv : (v - g) % 3 = 0)
    (hk : decide (k % 3 ≠ 0) = true) : u + k ≠ v := fun h => by
  have h1 : (u + k - g) % 3 = (v - g) % 3 := congrArg (fun x => (x - g) % 3) h
  rw [Nat.sub_add_comm hu, Nat.add_mod, hmu, Nat.zero_add, Nat.mod_mod, hmv] at h1
  exact d_true hk h1

private theorem occNodeOff_prev {g_len occ_end v : Nat}
    (h1 : g_len ≤ occ_end) (h3 : (occ_end - g_len) % 3 = 0)
    (hv : CongOccNodeOff g_len (occ_end + 3) v) (hne : v ≠ occ_end) :
    CongOccNodeOff g_len occ_end v := by
  refine ⟨hv.1, ?_, hv.2.2⟩
  have hv_le : v ≤ occ_end :=
    Nat.le_of_add_le_add_right (Nat.le_of_lt_succ (Nat.add_assoc occ_end 2 1 ▸ hv.2.1))
  have hv_lt : v < occ_end := Nat.lt_of_le_of_ne hv_le hne
  have hsub_lt : v - g_len < occ_end - g_len := Nat.sub_lt_sub_right hv.1 hv_lt
  have hdv : 3 * ((v - g_len) / 3) = v - g_len := by
    have h := Nat.div_add_mod (v - g_len) 3; rw [hv.2.2, Nat.add_zero] at h; exact h
  have hdo : 3 * ((occ_end - g_len) / 3) = occ_end - g_len := by
    have h := Nat.div_add_mod (occ_end - g_len) 3; rw [h3, Nat.add_zero] at h; exact h
  have hq : (v - g_len) / 3 < (occ_end - g_len) / 3 := by
    rw [← hdv, ← hdo] at hsub_lt
    exact Nat.lt_of_mul_lt_mul_left hsub_lt
  have hq3 : 3 * ((v - g_len) / 3) + 3 ≤ 3 * ((occ_end - g_len) / 3) := by
    have h := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hq)
    rwa [Nat.mul_succ] at h
  rw [hdv, hdo] at hq3
  have hle : v + 3 ≤ occ_end := by
    have h := Nat.add_le_add_left hq3 g_len
    rw [← Nat.add_assoc, Nat.add_sub_of_le hv.1, Nat.add_sub_of_le h1] at h
    exact h
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (v + 2)) hle

private theorem le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem lay_chains {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz) :
    co + 12 ≤ q_off ∧ q_off + occ_bkt ≤ inq_off ∧
    inq_off + congInqWords h.cur_vars.toNat ≤ tail_off ∧
    tail_off + occ_bkt ≤ bkt_off ∧ bkt_off + occ_bkt ≤ ht_off ∧
    ht_off + ht_sz ≤ h.scratch_cap.toNat := by
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  exact ⟨hcq, hqi, hit, htb, hbh, hhc⟩

private theorem lay_q_le_tail {occ_bkt tail_off inq_off q_off inq_w : Nat}
    (hqi : q_off + occ_bkt ≤ inq_off) (hit : inq_off + inq_w ≤ tail_off) :
    q_off + occ_bkt ≤ tail_off := Nat.le_trans hqi (le_of_add_le hit)

private theorem lay_co_le_tail {co occ_bkt tail_off inq_off q_off inq_w : Nat}
    (hcq : co + 12 ≤ q_off) (hqi : q_off + occ_bkt ≤ inq_off) (hit : inq_off + inq_w ≤ tail_off) :
    co ≤ tail_off :=
  Nat.le_trans (le_of_add_le hcq) (le_of_add_le (lay_q_le_tail hqi hit))

private theorem lay_tail_le_ht {occ_bkt tail_off bkt_off ht_off : Nat}
    (htb : tail_off + occ_bkt ≤ bkt_off) (hbh : bkt_off + occ_bkt ≤ ht_off) :
    tail_off ≤ ht_off := Nat.le_trans (le_of_add_le htb) (le_of_add_le hbh)

private theorem lay_co_le_ht {co occ_bkt bkt_off tail_off inq_off q_off ht_off inq_w : Nat}
    (hcq : co + 12 ≤ q_off) (hqi : q_off + occ_bkt ≤ inq_off) (hit : inq_off + inq_w ≤ tail_off)
    (htb : tail_off + occ_bkt ≤ bkt_off) (hbh : bkt_off + occ_bkt ≤ ht_off) :
    co ≤ ht_off := Nat.le_trans (lay_co_le_tail hcq hqi hit) (lay_tail_le_ht htb hbh)

/-! ## 1. Small BitVec / List / Gate Sequence Utilities -/

public theorem wl_getElem_congr {α : Type _} {xs : List α} {i j : Nat}
    (heq : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

public theorem wl_bv64_shl1_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  have h2 : x.toNat * 2 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (d_true rfl)) (d_true rfl)
  change (x <<< (1#64 : BitVec 64).toNat).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt h2, Nat.mul_comm]

private theorem wl_bv32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem wl_zext32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (d_true rfl))]

public theorem wl_set_res_sz_self (h : FullHdr) : h.set_res_sz h.res_sz = h := by
  cases h; rfl

public theorem wl_scap_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.scratch_cap = h0.scratch_cap :=
  congrArg FullHdrCfg.scratch_cap hcfg

public theorem wl_scr_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.scratch_buf = h0.scratch_buf :=
  congrArg FullHdrCfg.scratch_buf hcfg

public theorem wl_vals_congr {h0 h : FullHdr} (hcfg : h0.CfgEq h) :
    h.values = h0.values :=
  congrArg FullHdrCfg.values hcfg

private theorem wl_bv32_ofNat_ne_sent {n : Nat} (hn : n < 2 ^ 32 - 1) :
    BitVec.ofNat 32 n ≠ 0xFFFFFFFF#32 := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [wl_bv32_ofNat_toNat_lt (Nat.lt_trans hn (d_true rfl)),
    show (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl] at h1
  exact Nat.ne_of_lt hn h1

public theorem congGateInSeq_step_next {scr : List (BitVec 32)} {g_len g k : Nat}
    (hin : CongGateInSeq scr g_len g k)
    (hlt : g + 2 + congGateStride (scr[g + 1]?.getD 0#32) < g_len) :
    CongGateInSeq scr g_len (g + 2 + congGateStride (scr[g + 1]?.getD 0#32)) k := by
  induction hin with
  | here _ =>
      exact .step (Nat.lt_trans (Nat.lt_succ_self (g + 1))
        (Nat.lt_of_le_of_lt (Nat.le_add_right (g + 2) _) hlt)) (.here hlt)
  | step h1 _ ih => exact .step h1 ih

/-! ## 2. Disjoint Acyclic FIFO Occurrence-List Theory (`CongOccListsOk`, `WlMergeBktOk`) -/

private theorem congOccNext_frame {scr scr' : List (BitVec 32)} {head : BitVec 32} {xs : List Nat}
    (hfr : ∀ u ∈ xs, scr'[u + 2]? = scr[u + 2]?) (h : CongOccNext scr head xs) :
    CongOccNext scr' head xs := by
  induction xs generalizing head with
  | nil => exact h
  | cons u rest ih =>
      rcases h with ⟨hh, hrest⟩
      refine ⟨hh, ?_⟩
      rw [hfr u (List.mem_cons_self ..)]
      exact ih (fun v hv => hfr v (List.mem_cons_of_mem u hv)) hrest

private theorem congOccTail_mem {tail : BitVec 32} {xs : List Nat}
    (hne : xs ≠ []) (ht : CongOccTail tail xs) :
    ∃ t ∈ xs, tail = BitVec.ofNat 32 t := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
      cases rest with
      | nil => exact ⟨u, List.mem_cons_self .., ht⟩
      | cons v rest' =>
          obtain ⟨t, ht_m, ht_eq⟩ := ih (List.cons_ne_nil v rest') ht
          exact ⟨t, List.mem_cons_of_mem u ht_m, ht_eq⟩

private theorem congOccTail_eq_sent_iff {tail : BitVec 32} {xs : List Nat}
    (hlt : ∀ u ∈ xs, u < 2 ^ 32 - 1) (ht : CongOccTail tail xs) :
    tail = 0xFFFFFFFF#32 ↔ xs = [] := by
  constructor
  · intro hsent
    cases xs with
    | nil => rfl
    | cons u rest =>
        obtain ⟨t, htm, hteq⟩ := congOccTail_mem (List.cons_ne_nil u rest) ht
        exact absurd (hteq.symm.trans hsent) (wl_bv32_ofNat_ne_sent (hlt t htm))
  · rintro rfl; exact ht

private theorem congOccNext_append {scr scr' : List (BitVec 32)} {head head' tail : BitVec 32}
    {xs : List Nat} {w : Nat}
    (hnd : xs.Nodup) (hlt : ∀ u ∈ xs, u < 2 ^ 32 - 1)
    (hnxt : CongOccNext scr head xs) (htail : CongOccTail tail xs)
    (hw2 : scr'[w + 2]? = some 0xFFFFFFFF#32)
    (hhead_nil : xs = [] → head' = BitVec.ofNat 32 w)
    (hhead_cons : xs ≠ [] → head' = head)
    (htail_set : xs ≠ [] → scr'[tail.toNat + 2]? = some (BitVec.ofNat 32 w))
    (hother : ∀ u ∈ xs, BitVec.ofNat 32 u ≠ tail → scr'[u + 2]? = scr[u + 2]?) :
    CongOccNext scr' head' (xs ++ [w]) ∧ CongOccTail (BitVec.ofNat 32 w) (xs ++ [w]) := by
  induction xs generalizing head head' with
  | nil =>
      refine ⟨⟨hhead_nil rfl, ?_⟩, rfl⟩
      rw [hw2]; rfl
  | cons u rest ih =>
      cases rest with
      | nil =>
          have hne : ([u] : List Nat) ≠ [] := List.cons_ne_nil u []
          have htu : tail = BitVec.ofNat 32 u := htail
          have htn : tail.toNat = u := by
            rw [htu]
            exact wl_bv32_ofNat_toNat_lt
              (Nat.lt_trans (hlt u (List.mem_cons_self ..)) (d_true rfl))
          have hu2 : scr'[u + 2]? = some (BitVec.ofNat 32 w) := by
            have := htail_set hne; rwa [htn] at this
          refine ⟨⟨(hhead_cons hne).trans hnxt.1, ?_⟩, rfl⟩
          rw [hu2, Option.getD_some]
          exact ⟨rfl, by rw [hw2]; rfl⟩
      | cons v rest' =>
          have hne : (u :: v :: rest') ≠ [] := List.cons_ne_nil u _
          have hne' : (v :: rest') ≠ [] := List.cons_ne_nil v rest'
          have hnd_u : u ∉ v :: rest' ∧ (v :: rest').Nodup := List.nodup_cons.mp hnd
          obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne' htail
          have hut : u ≠ t := fun h => hnd_u.1 (h ▸ htm)
          have hu_lt := Nat.lt_trans (hlt u (List.mem_cons_self ..)) u32_m1_lt
          have ht_lt := Nat.lt_trans (hlt t (List.mem_cons_of_mem u htm)) u32_m1_lt
          have hu_ne_t : BitVec.ofNat 32 u ≠ tail := fun h => by
            have h1 := congrArg BitVec.toNat (h.trans hteq)
            rw [wl_bv32_ofNat_toNat_lt hu_lt, wl_bv32_ofNat_toNat_lt ht_lt] at h1
            exact hut h1
          have hu2_eq : scr'[u + 2]? = scr[u + 2]? := hother u (List.mem_cons_self ..) hu_ne_t
          have hih := ih hnd_u.2 (fun z hz => hlt z (List.mem_cons_of_mem u hz)) hnxt.2 htail
            (fun h => absurd h hne') (fun _ => rfl) (fun _ => htail_set hne)
            (fun z hz hzt => hother z (List.mem_cons_of_mem u hz) hzt)
          refine ⟨⟨(hhead_cons hne).trans hnxt.1, ?_⟩, hih.2⟩
          rw [hu2_eq]; exact hih.1

private theorem wl_tail_info {g_len occ_end : Nat} {xs : List Nat} {pt : BitVec 32}
    (hoff : ∀ u ∈ xs, CongOccNodeOff g_len occ_end u)
    (hlt : ∀ z ∈ xs, z < 2 ^ 32 - 1) (htl : CongOccTail pt xs)
    (hne : pt ≠ 0xFFFFFFFF#32) :
    pt.toNat ∈ xs ∧ CongOccNodeOff g_len occ_end pt.toNat ∧ BitVec.ofNat 32 pt.toNat = pt := by
  have hne_c : xs ≠ [] := fun hnil => hne ((congOccTail_eq_sent_iff hlt htl).mpr hnil)
  obtain ⟨t, htm, hteq⟩ := congOccTail_mem hne_c htl
  have htn : pt.toNat = t := by
    rw [hteq]; exact wl_bv32_ofNat_toNat_lt (Nat.lt_trans (hlt t htm) (d_true rfl))
  exact ⟨htn ▸ htm, htn ▸ hoff t htm, htn ▸ hteq.symm⟩

private theorem wl_chains_append_disj {occ_bkt bdst w : Nat} {chains : Nat → List Nat}
    (hdisj : ∀ b1 < occ_bkt, ∀ b2 < occ_bkt, b1 ≠ b2 → ∀ v ∈ chains b1, v ∉ chains b2)
    (hw_not : ∀ k < occ_bkt, w ∉ chains k) :
    ∀ b1 < occ_bkt, ∀ b2 < occ_bkt, b1 ≠ b2 →
      ∀ v ∈ (if b1 = bdst then chains bdst ++ [w] else chains b1),
        v ∉ (if b2 = bdst then chains bdst ++ [w] else chains b2) := by
  intro b1 hb1 b2 hb2 hne12 v hv1 hv2
  by_cases h1d : b1 = bdst
  · subst b1; simp only [↓reduceIte] at hv1
    have h2d : b2 ≠ bdst := Ne.symm hne12
    simp only [h2d, ↓reduceIte] at hv2
    rcases List.mem_append.mp hv1 with hv1' | hv1'
    · exact hdisj bdst hb1 b2 hb2 hne12 v hv1' hv2
    · rw [List.mem_singleton.mp hv1'] at hv2; exact hw_not b2 hb2 hv2
  · simp only [h1d, ↓reduceIte] at hv1
    by_cases h2d : b2 = bdst
    · subst b2; simp only [↓reduceIte] at hv2
      rcases List.mem_append.mp hv2 with hv2' | hv2'
      · exact hdisj b1 hb1 bdst hb2 hne12 v hv1 hv2'
      · rw [List.mem_singleton.mp hv2'] at hv1; exact hw_not b1 hb1 hv1
    · simp only [h2d, ↓reduceIte] at hv2; exact hdisj b1 hb1 b2 hb2 hne12 v hv1 hv2

private theorem wl_ht_frame {F_cur : List (List Nat)} {cv g_len ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)}
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]?)
    (hht_eq : ∀ k < ht_sz, scr'[ht_off + k]? = scr[ht_off + k]?) :
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz := by
  intro k hk
  rw [hht_eq k hk]
  rcases hht k hk with he | ht | ⟨hg, hin⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩)

public theorem congOccListsOk_empty {g_len ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)}
    (hgc : g_len ≤ ctrl_off)
    (hbkt : ∀ b < occ_bkt, scr[bkt_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (htail : ∀ b < occ_bkt, scr[tail_off + b]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    CongOccListsOk g_len g_len ctrl_off occ_bkt bkt_off tail_off scr :=
  ⟨Nat.le_refl _, hgc, by rw [Nat.sub_self],
    fun _ h => False.elim (Nat.not_lt_of_ge h.1 (add_lt_of_add2_lt h.2.1)),
    fun _ => [],
    fun b hb => ⟨fun _ hu => False.elim (List.not_mem_nil hu), List.nodup_nil, hbkt b hb,
      htail b hb⟩,
    fun _ _ _ _ _ _ hu => False.elim (List.not_mem_nil hu)⟩

public theorem congOccListsOk_frame {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr scr' : List (BitVec 32)}
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hpre : ∀ idx < occ_end, scr'[idx]? = scr[idx]?)
    (hbkt : ∀ b < occ_bkt, scr'[bkt_off + b]? = scr[bkt_off + b]?)
    (htail : ∀ b < occ_bkt, scr'[tail_off + b]? = scr[tail_off + b]?) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? :=
    fun idx hi => hpre idx (Nat.lt_of_lt_of_le hi h1)
  refine ⟨h1, h2, h3, fun nd hnd => ?_, chains, fun b hb => ?_, hdisj⟩
  · rw [hpre nd (add_lt_of_add2_lt hnd.2.1)]
    obtain ⟨hgn, hin⟩ := hnd_ok nd hnd
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · obtain ⟨hoff, hnd_b, hnxt, htl⟩ := hch b hb
    refine ⟨hoff, hnd_b, ?_, ?_⟩
    · rw [hbkt b hb]
      exact congOccNext_frame (fun u hu => hpre (u + 2) (hoff u hu).2.1) hnxt
    · rw [htail b hb]; exact htl

private theorem wl_ev_keep {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len g_ev occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)}
    (h2 : occ_end ≤ ctrl_off)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hin_ev : CongGateInSeq scr g_len g_ev 0)
    (hfr : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    (∀ idx, g_len ≤ idx → idx < occ_end → scr'[idx]? = scr[idx]?) ∧
    (∀ b < occ_bkt, scr'[tail_off + b]? = scr[tail_off + b]?) ∧
    (∀ b < occ_bkt, scr'[bkt_off + b]? = scr[bkt_off + b]?) := by
  have hgev_bd := congGateAt_end_le (congGateSeqOk_at_of_inSeq hseq hin_ev)
  obtain ⟨hcq, hqi, hit, htb, hbh, hhc⟩ := lay_chains hlay
  have hct := lay_co_le_tail hcq hqi hit
  have hth := lay_tail_le_ht htb hbh
  have hch := lay_co_le_ht hcq hqi hit htb hbh
  have hcap := le_of_add_le hhc
  have hco5_lt_q : ctrl_off + 5 < q_off :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) ctrl_off) hcq
  have hgl_co : g_len ≤ ctrl_off := hlay.2.2.2.1
  have hgl_t : g_len ≤ tail_off := Nat.le_trans hgl_co hct
  have hq_t : q_off + occ_bkt ≤ tail_off := lay_q_le_tail hqi hit
  refine ⟨fun idx hlo hhi => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · have hi_co : idx < ctrl_off := Nat.lt_of_lt_of_le hhi h2
    have hi_ht : idx < ht_off := Nat.lt_of_lt_of_le hi_co hch
    have hi_q : idx < q_off := Nat.lt_of_lt_of_le hi_co (Nat.le_trans (Nat.le_add_right _ 12) hcq)
    have hi_i : idx < inq_off := Nat.lt_of_lt_of_le hi_q (Nat.le_trans (Nat.le_add_right _ _) hqi)
    exact hfr idx (Nat.lt_of_lt_of_le hi_ht hcap) hi_ht
      (Or.inr (Nat.le_trans hgev_bd hlo))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi_co (Nat.le_add_right _ 5)))
      (fun hq => Nat.not_lt_of_ge hq.1 hi_q)
      (fun hi => Nat.not_lt_of_ge hi.1 hi_i)
  · have htb_lt : tail_off + b < bkt_off := add_lt_le hb htb
    have hth_lt : tail_off + b < ht_off := Nat.lt_of_lt_of_le htb_lt (le_of_add_le hbh)
    have hge_t : tail_off ≤ tail_off + b := Nat.le_add_right tail_off b
    exact hfr (tail_off + b) (Nat.lt_of_lt_of_le hth_lt hcap) hth_lt
      (Or.inr (Nat.le_trans hgev_bd (Nat.le_trans hgl_t hge_t)))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hco5_lt_q
        (Nat.le_trans (Nat.le_add_right q_off occ_bkt) (Nat.le_trans hq_t hge_t))))
      (fun hq => Nat.not_lt_of_ge (Nat.le_trans hq_t hge_t) hq.2)
      (fun hi => Nat.not_lt_of_ge (Nat.le_trans hit hge_t) hi.2)
  · have hbh_lt : bkt_off + b < ht_off := add_lt_le hb hbh
    have hge_t : tail_off ≤ bkt_off + b :=
      Nat.le_trans (le_of_add_le htb) (Nat.le_add_right bkt_off b)
    exact hfr (bkt_off + b) (Nat.lt_of_lt_of_le hbh_lt hcap) hbh_lt
      (Or.inr (Nat.le_trans hgev_bd (Nat.le_trans hgl_t hge_t)))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hco5_lt_q
        (Nat.le_trans (Nat.le_add_right q_off occ_bkt) (Nat.le_trans hq_t hge_t))))
      (fun hq => Nat.not_lt_of_ge (Nat.le_trans hq_t hge_t) hq.2)
      (fun hi => Nat.not_lt_of_ge (Nat.le_trans hit hge_t) hi.2)

public theorem congOccListsOk_of_ev_frame {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len g_ev occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)}
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hin_ev : CongGateInSeq scr g_len g_ev 0)
    (hpref : ∀ idx < g_len,
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstr : congGateStride (scr'[g_ev + 1]?.getD 0#32) =
      congGateStride (scr[g_ev + 1]?.getD 0#32))
    (hfr : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' := by
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  obtain ⟨hk_occ, hk_tl, hk_bk⟩ := wl_ev_keep h2 hlay hseq hin_ev hfr
  refine ⟨h1, h2, h3, fun nd hnd => ?_, chains, fun b hb => ?_, hdisj⟩
  · rw [hk_occ nd hnd.1 (add_lt_of_add2_lt hnd.2.1)]
    obtain ⟨hgn, hin⟩ := hnd_ok nd hnd
    exact ⟨hgn, congGateInSeq_replace_gate hseq hin_ev hpref hstr hin⟩
  · obtain ⟨hoff, hnd_b, hnxt, htl⟩ := hch b hb
    refine ⟨hoff, hnd_b, ?_, ?_⟩
    · rw [hk_bk b hb]
      exact congOccNext_frame
        (fun u hu => hk_occ (u + 2) (Nat.le_trans (hoff u hu).1 (Nat.le_add_right u 2))
          (hoff u hu).2.1) hnxt
    · rw [hk_tl b hb]; exact htl

/-- Active bucket traversal invariant for `kissat_congruence_worklist_merge`'s inner loop. -/
@[expose] public def WlMergeBktOk (g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat)
    (scr : List (BitVec 32)) (nd : BitVec 32) (rem : List Nat) : Prop :=
  g_len ≤ occ_end ∧ occ_end ≤ ctrl_off ∧ (occ_end - g_len) % 3 = 0 ∧
  (∀ u, CongOccNodeOff g_len occ_end u →
    let gn := scr[u]?.getD 0#32
    gn.toNat < g_len ∧ CongGateInSeq scr g_len gn.toNat 0) ∧
  (∀ u ∈ rem, CongOccNodeOff g_len occ_end u) ∧
  rem.Nodup ∧
  CongOccNext scr nd rem ∧
  ∃ chains : Nat → List Nat,
    (∀ b < occ_bkt,
      (∀ u ∈ chains b, CongOccNodeOff g_len occ_end u) ∧
      (chains b).Nodup ∧
      CongOccNext scr (scr[bkt_off + b]?.getD 0xFFFFFFFF#32) (chains b) ∧
      CongOccTail (scr[tail_off + b]?.getD 0xFFFFFFFF#32) (chains b)) ∧
    (∀ b1 < occ_bkt, ∀ b2 < occ_bkt, b1 ≠ b2 → ∀ u ∈ chains b1, u ∉ chains b2) ∧
    (∀ b < occ_bkt, ∀ u ∈ chains b, u ∉ rem)

public theorem wlMergeBktOk_to_lists {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)} {nd : BitVec 32} {rem : List Nat}
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, _, _, _, chains, hch, hdisj, _⟩
  exact ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩

public theorem wlMergeBktOk_pop_bkt {h : FullHdr}
    {g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz b : Nat}
    {scr : List (BitVec 32)}
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr)
    (hb : b < occ_bkt) :
    let nd := scr[bkt_off + b]?.getD 0xFFFFFFFF#32
    let scr' := (scr.set (bkt_off + b) 0xFFFFFFFF#32).set (tail_off + b) 0xFFFFFFFF#32
    ∃ rem : List Nat, WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' nd rem := by
  intro nd scr'
  obtain ⟨hcq, hqi, hit, htb, hbh, hhc⟩ := lay_chains hlay
  have hct := lay_co_le_tail hcq hqi hit
  have htb_le := le_of_add_le htb
  have hcap := le_of_add_le hhc
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch, hdisj⟩
  have hne : ∀ idx, idx < tail_off → scr'[idx]? = scr[idx]? := fun idx hi => by
    dsimp only [scr']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))),
      List.getElem?_set_ne (Nat.ne_of_gt
        (Nat.lt_of_lt_of_le hi (Nat.le_trans htb_le (Nat.le_add_right _ _))))]
  have hot : occ_end ≤ tail_off := Nat.le_trans h2 hct
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? :=
    fun idx hi => hne idx (Nat.lt_of_lt_of_le hi (Nat.le_trans h1 hot))
  obtain ⟨hoff_b, hnd_b, hnxt_b, _⟩ := hch b hb
  refine ⟨chains b, h1, h2, h3, ?_, hoff_b, hnd_b, ?_,
    fun k => if k = b then [] else chains k, ?_, ?_, ?_⟩
  · intro u hu
    rw [hne u (Nat.lt_of_lt_of_le (add_lt_of_add2_lt hu.2.1) hot)]
    obtain ⟨hgn, hin⟩ := hnd_ok u hu
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · exact congOccNext_frame
      (fun u hu => hne (u + 2) (Nat.lt_of_lt_of_le (hoff_b u hu).2.1 hot)) hnxt_b
  · intro k hk
    by_cases hkb : k = b
    · subst k; simp only [↓reduceIte]
      refine ⟨fun _ hu => False.elim (List.not_mem_nil hu), List.nodup_nil, ?_, ?_⟩
      · dsimp only [CongOccNext, scr']
        rw [List.getElem?_set_ne (Nat.ne_of_lt (add_lt_add_le hb htb)),
          List.getElem?_set_self (hscrl.symm ▸ Nat.lt_of_lt_of_le (add_lt_le hb hbh) hcap),
          Option.getD_some]
      · dsimp only [CongOccTail, scr']
        rw [List.getElem?_set_self (by
          rw [List.length_set, hscrl]
          exact Nat.lt_of_lt_of_le (add_lt_le hb htb) (Nat.le_trans (le_of_add_le hbh) hcap)),
          Option.getD_some]
    · simp only [hkb, ↓reduceIte]
      obtain ⟨hoff_k, hnd_k, hnxt_k, htl_k⟩ := hch k hk
      refine ⟨hoff_k, hnd_k, ?_, ?_⟩
      · have hbk : scr'[bkt_off + k]? = scr[bkt_off + k]? := by
          dsimp only [scr']
          rw [List.getElem?_set_ne (Nat.ne_of_lt (add_lt_add_le hb htb)),
            List.getElem?_set_ne (add_ne_add_of_ne (Ne.symm hkb))]
        rw [hbk]
        exact congOccNext_frame
          (fun u hu => hne (u + 2) (Nat.lt_of_lt_of_le (hoff_k u hu).2.1 hot)) hnxt_k
      · have htk : scr'[tail_off + k]? = scr[tail_off + k]? := by
          dsimp only [scr']
          rw [List.getElem?_set_ne (add_ne_add_of_ne (Ne.symm hkb)),
            List.getElem?_set_ne (Nat.ne_of_gt (add_lt_add_le hk htb))]
        rw [htk]; exact htl_k
  · intro b1 hb1 b2 hb2 hne12 u hu1
    by_cases h1b : b1 = b
    · subst b1; simp only [↓reduceIte] at hu1; exact False.elim (List.not_mem_nil hu1)
    · simp only [h1b, ↓reduceIte] at hu1
      by_cases h2b : b2 = b
      · subst b2; simp only [↓reduceIte]; exact List.not_mem_nil
      · simp only [h2b, ↓reduceIte]; exact hdisj b1 hb1 b2 hb2 hne12 u hu1
  · intro k hk u huk
    by_cases hkb : k = b
    · subst k; simp only [↓reduceIte] at huk; exact False.elim (List.not_mem_nil huk)
    · simp only [hkb, ↓reduceIte] at huk; exact hdisj k hk b hb hkb u huk

public theorem wlMergeBktOk_pop_head {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)} {nd : BitVec 32} {rem : List Nat}
    (hctrl_lt : ctrl_off < 2 ^ 32 - 1)
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem)
    (hne : nd ≠ 0xFFFFFFFF#32) :
    ∃ rest : List Nat,
      rem = nd.toNat :: rest ∧
      CongOccNodeOff g_len occ_end nd.toNat ∧
      nd.toNat ∉ rest ∧
      rest.Nodup ∧
      CongOccNext scr (scr[nd.toNat + 2]?.getD 0xFFFFFFFF#32) rest := by
  rcases hb with ⟨_, h2, _, _, hoff, hnd_r, hnxt, _⟩
  cases rem with
  | nil => exact absurd hnxt hne
  | cons u rest =>
      have hu_off := hoff u (List.mem_cons_self ..)
      have hu_n : nd.toNat = u := by
        rw [hnxt.1]
        exact wl_bv32_ofNat_toNat_lt (Nat.lt_trans
          (Nat.lt_of_lt_of_le (add_lt_of_add2_lt hu_off.2.1) h2)
          (Nat.lt_trans hctrl_lt (d_true rfl)))
      subst hu_n
      have hnd_c := List.nodup_cons.mp hnd_r
      exact ⟨rest, rfl, hu_off, hnd_c.1, hnd_c.2, hnxt.2⟩

public theorem wlMergeBktOk_step_skip {g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat}
    {scr : List (BitVec 32)} {nd : BitVec 32} {u : Nat} {rest : List Nat}
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd (u :: rest)) :
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr
      (scr[u + 2]?.getD 0xFFFFFFFF#32) rest := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt, chains, hch, hdisj, hdisj_r⟩
  exact ⟨h1, h2, h3, hnd_ok, fun v hv => hoff v (List.mem_cons_of_mem u hv),
    (List.nodup_cons.mp hnd_r).2, hnxt.2, chains, hch, hdisj,
    fun b hb v hv hvr => hdisj_r b hb v hv (List.mem_cons_of_mem u hvr)⟩

public theorem wlMergeBktOk_of_ev_frame {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len g_ev occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr scr' : List (BitVec 32)} {nd : BitVec 32} {rem : List Nat}
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hin_ev : CongGateInSeq scr g_len g_ev 0)
    (hpref : ∀ idx < g_len,
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hstr : congGateStride (scr'[g_ev + 1]?.getD 0#32) =
      congGateStride (scr[g_ev + 1]?.getD 0#32))
    (hfr : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (scr[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = scr[idx]?) :
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' nd rem := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt, chains, hch, hdisj, hdisj_r⟩
  obtain ⟨hk_occ, hk_tl, hk_bk⟩ := wl_ev_keep h2 hlay hseq hin_ev hfr
  refine ⟨h1, h2, h3, fun u hu => ?_, hoff, hnd_r, ?_, chains, fun b hb => ?_, hdisj, hdisj_r⟩
  · rw [hk_occ u hu.1 (add_lt_of_add2_lt hu.2.1)]
    obtain ⟨hgn, hin⟩ := hnd_ok u hu
    exact ⟨hgn, congGateInSeq_replace_gate hseq hin_ev hpref hstr hin⟩
  · exact congOccNext_frame
      (fun u hu => hk_occ (u + 2) (Nat.le_trans (hoff u hu).1 (Nat.le_add_right u 2))
        (hoff u hu).2.1) hnxt
  · obtain ⟨hoff_b, hnd_b, hnxt_b, htl_b⟩ := hch b hb
    refine ⟨hoff_b, hnd_b, ?_, ?_⟩
    · rw [hk_bk b hb]
      exact congOccNext_frame
        (fun u hu => hk_occ (u + 2) (Nat.le_trans (hoff_b u hu).1 (Nat.le_add_right u 2))
          (hoff_b u hu).2.1) hnxt_b
    · rw [hk_tl b hb]; exact htl_b

public theorem wlMergeBktOk_set_nlit {g_len occ_end ctrl_off occ_bkt bkt_off tail_off u : Nat}
    {scr : List (BitVec 32)} {nd nraw : BitVec 32} {rem : List Nat}
    (hu : CongOccNodeOff g_len occ_end u)
    (hgl_t : occ_end ≤ tail_off) (htb : tail_off + occ_bkt ≤ bkt_off)
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr nd rem) :
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off (scr.set (u + 1) nraw) nd rem := by
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt, chains, hch, hdisj, hdisj_r⟩
  have hpre_g : ∀ idx < g_len, (scr.set (u + 1) nraw)[idx]? = scr[idx]? :=
    fun idx hi => List.getElem?_set_ne (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le hi (Nat.le_trans hu.1 (Nat.le_add_right u 1))))
  have hne0 : ∀ v, CongOccNodeOff g_len occ_end v → (scr.set (u + 1) nraw)[v]? = scr[v]? :=
    fun v hv => List.getElem?_set_ne (mod3_add_ne hu.1 hu.2.2 hv.2.2 rfl)
  have hne2 : ∀ v, CongOccNodeOff g_len occ_end v →
      (scr.set (u + 1) nraw)[v + 2]? = scr[v + 2]? :=
    fun v hv => List.getElem?_set_ne fun h =>
      mod3_add_ne hv.1 hv.2.2 hu.2.2 (k := 1) rfl (Nat.succ.inj h).symm
  have hu1_t : u + 1 < tail_off := Nat.lt_of_lt_of_le (add1_lt_of_add2_lt hu.2.1) hgl_t
  refine ⟨h1, h2, h3, fun v hv => ?_, hoff, hnd_r, ?_, chains, fun b hb => ?_, hdisj, hdisj_r⟩
  · rw [hne0 v hv]; obtain ⟨hgn, hin⟩ := hnd_ok v hv
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · exact congOccNext_frame (fun v hv => hne2 v (hoff v hv)) hnxt
  · obtain ⟨hoff_b, hnd_b, hnxt_b, htl_b⟩ := hch b hb
    refine ⟨hoff_b, hnd_b, ?_, ?_⟩
    · rw [List.getElem?_set_ne (Nat.ne_of_lt (lt_add_of_lt_le hu1_t (le_of_add_le htb)))]
      exact congOccNext_frame (fun v hv => hne2 v (hoff_b v hv)) hnxt_b
    · rw [List.getElem?_set_ne (Nat.ne_of_lt (lt_add_of_lt_le hu1_t (Nat.le_refl _)))]; exact htl_b

public theorem wl_ctrl_same_of_agree {h : FullHdr} {g_len co occ_bkt bkt_off tail_off inq_off
    q_off ht_off ht_sz : Nat} {scr scr' : List (BitVec 32)}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scr'.length = scr.length)
    (hag : ∀ idx, (co ≤ idx ∧ idx < q_off + occ_bkt) → scr'[idx]? = scr[idx]?) :
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho_pos, _, _, _,
    hcq, _, _, _, _, _, _, hql, hqok⟩
  have hco_j : ∀ j < 12, co ≤ co + j ∧ co + j < q_off + occ_bkt := fun j hj =>
    ⟨Nat.le_add_right co j, lt_add_of_lt_le (Nat.add_lt_add_left hj co) hcq⟩
  refine congCtrlLayout_same_tail hlay' hlen
    (by rw [hag (co + 5) (hco_j 5 (d_true rfl))]; exact hql)
    (fun j hj _ => hag (co + j) (hco_j j hj))
    (fun k hk => by
      rw [hag (co + 5) (hco_j 5 (d_true rfl))] at hk
      rw [hag (co + 4) (hco_j 4 (d_true rfl))]
      have hslot := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
      rw [hag (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt)
        ⟨Nat.le_trans (Nat.le_add_right co 12) (Nat.le_trans hcq (Nat.le_add_right q_off _)),
         Nat.add_lt_add_left hslot q_off⟩]
      exact hqok k hk)

private theorem wl_append_bkt_core {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len occ_end co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz w bdst : Nat}
    {scr scr1 : List (BitVec 32)} {chains : Nat → List Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat) (hlen1 : scr1.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (h1 : g_len ≤ occ_end) (h2 : occ_end ≤ co) (hbdst : bdst < occ_bkt)
    (hch_fn : ∀ b < occ_bkt,
      (∀ u ∈ chains b, CongOccNodeOff g_len occ_end u) ∧ (chains b).Nodup ∧
      CongOccNext scr (scr[bkt_off + b]?.getD 0xFFFFFFFF#32) (chains b) ∧
      CongOccTail (scr[tail_off + b]?.getD 0xFFFFFFFF#32) (chains b))
    (hw2_t : w + 2 < tail_off) (hw_not_ch : ∀ k < occ_bkt, w ∉ chains k)
    (hscr1_out : ∀ idx, idx < g_len ∨ (co ≤ idx ∧ idx < tail_off) ∨ ht_off ≤ idx →
      scr1[idx]? = scr[idx]?)
    (hscr1_ge_t : ∀ idx, tail_off ≤ idx → scr1[idx]? = scr[idx]?)
    (hscr1_w2 : scr1[w + 2]? = some 0xFFFFFFFF#32)
    (hscr1_v2 : ∀ v, CongOccNodeOff g_len occ_end v → v ≠ w → scr1[v + 2]? = scr[v + 2]?) :
    let pt := scr[tail_off + bdst]?.getD 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bdst) (BitVec.ofNat 32 w)
      else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 w)
    let scr' := scr2.set (tail_off + bdst) (BitVec.ofNat 32 w)
    (pt ≠ 0xFFFFFFFF#32 → pt.toNat ∈ chains bdst ∧
      CongOccNodeOff g_len occ_end pt.toNat ∧ BitVec.ofNat 32 pt.toNat = pt) ∧
    scr'.length = h.scratch_cap.toNat ∧
    (∀ idx < g_len, scr'[idx]? = scr[idx]?) ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    (∀ v, CongOccNodeOff g_len occ_end v → v ≠ w → (pt ≠ 0xFFFFFFFF#32 → v ≠ pt.toNat) →
      scr'[v + 2]? = scr[v + 2]?) ∧
    ((chains bdst ++ [w]).Nodup ∧
      CongOccNext scr' (scr'[bkt_off + bdst]?.getD 0xFFFFFFFF#32) (chains bdst ++ [w]) ∧
      CongOccTail (scr'[tail_off + bdst]?.getD 0xFFFFFFFF#32) (chains bdst ++ [w])) ∧
    (∀ k < occ_bkt, k ≠ bdst →
      scr'[bkt_off + k]? = scr[bkt_off + k]? ∧ scr'[tail_off + k]? = scr[tail_off + k]?) := by
  intro pt scr2 scr'
  have hsc_u32 : h.scratch_cap.toNat < 2 ^ 32 - 1 := Nat.lt_trans hsc_lt (d_true rfl)
  obtain ⟨hcq, hqi, hit, htb, hbh, hhc⟩ := lay_chains hlay
  have hct := lay_co_le_tail hcq hqi hit; have hqt := lay_q_le_tail hqi hit
  have htb_le := le_of_add_le htb; have hbh_le := le_of_add_le hbh
  have hch := lay_co_le_ht hcq hqi hit htb hbh; have hcap := le_of_add_le hhc
  have hot : occ_end ≤ tail_off := Nat.le_trans h2 hct
  have hoc : occ_end ≤ h.scratch_cap.toNat := Nat.le_trans h2 (Nat.le_trans hch hcap)
  obtain ⟨hoff_d, hnd_d, hnxt_d, htl_d⟩ := hch_fn bdst hbdst
  have hlt_d : ∀ z ∈ chains bdst, z < 2 ^ 32 - 1 := fun z hz =>
    Nat.lt_trans (Nat.lt_of_lt_of_le (add_lt_of_add2_lt (hoff_d z hz).2.1) hoc) hsc_u32
  have hpt_all : ∀ hne : pt ≠ 0xFFFFFFFF#32, pt.toNat ∈ chains bdst ∧
      CongOccNodeOff g_len occ_end pt.toNat ∧ BitVec.ofNat 32 pt.toNat = pt :=
    fun hne => wl_tail_info hoff_d hlt_d htl_d hne
  have hpt_off : pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat :=
    fun hne => (hpt_all hne).2.1
  have hlen2 : scr2.length = h.scratch_cap.toNat := set_ite_length.trans hlen1
  have hlen' : scr'.length = h.scratch_cap.toNat := by rw [List.length_set, hlen2]
  have hno_out : ∀ idx, idx < g_len ∨ (co ≤ idx ∧ idx < tail_off) ∨ ht_off ≤ idx →
      scr'[idx]? = scr[idx]? := fun idx hidx => by
    have htb_ne : tail_off + bdst ≠ idx ∧ bkt_off + bdst ≠ idx := by
      rcases hidx with hi | ⟨_, hi⟩ | hi
      · have ht_gt := Nat.lt_of_lt_of_le hi (Nat.le_trans h1 hot)
        exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le ht_gt (Nat.le_add_right _ _)),
          Nat.ne_of_gt (Nat.lt_of_lt_of_le ht_gt (Nat.le_trans htb_le (Nat.le_add_right _ _)))⟩
      · exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
          Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_trans htb_le (Nat.le_add_right _ _)))⟩
      · exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_le hbdst htb) (Nat.le_trans hbh_le hi)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_le hbdst hbh) hi)⟩
    dsimp only [scr', scr2]
    rw [List.getElem?_set_ne htb_ne.1,
      set_ite_getElem?_ne (fun _ => htb_ne.2) fun hne => by
        have hpo := hpt_off hne
        rcases hidx with hi | ⟨hi, _⟩ | hi
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_trans hpo.1 (Nat.le_add_right _ 2)))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hpo.2.1 (Nat.le_trans h2 hi))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hpo.2.1 (Nat.le_trans h2 (Nat.le_trans hch hi))),
      hscr1_out idx hidx]
  have hpre_g : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi => hno_out idx (Or.inl hi)
  have hne_v2 : ∀ v, CongOccNodeOff g_len occ_end v → v ≠ w →
      (pt ≠ 0xFFFFFFFF#32 → v ≠ pt.toNat) → scr'[v + 2]? = scr[v + 2]? := fun v hv hvw hvpt => by
    have hv2_t : v + 2 < tail_off := Nat.lt_of_lt_of_le hv.2.1 hot
    dsimp only [scr', scr2]
    rw [List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le hv2_t (Nat.le_refl _))),
      set_ite_getElem?_ne (fun _ => Nat.ne_of_gt (lt_add_of_lt_le hv2_t htb_le))
        (fun hne h => hvpt hne (Nat.add_right_cancel h).symm),
      hscr1_v2 v hv hvw]
  have hw2_set : scr'[w + 2]? = some 0xFFFFFFFF#32 := by
    dsimp only [scr', scr2]
    rw [List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le hw2_t (Nat.le_refl _))),
      set_ite_getElem?_ne (fun _ => Nat.ne_of_gt (lt_add_of_lt_le hw2_t htb_le))
        (fun hne h => hw_not_ch bdst hbdst ((Nat.add_right_cancel h).symm ▸ (hpt_all hne).1)),
      hscr1_w2]
  have htail_d' : scr'[tail_off + bdst]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w := by
    dsimp only [scr']
    rw [List.getElem?_set_self (hlen2.symm ▸ Nat.lt_of_lt_of_le (add_lt_le hbdst htb)
      (Nat.le_trans hbh_le hcap)), Option.getD_some]
  have hnodup' : (chains bdst ++ [w]).Nodup :=
    List.nodup_append.mpr ⟨hnd_d, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun a ha b hb => List.mem_singleton.mp hb ▸ fun h => hw_not_ch bdst hbdst (h ▸ ha)⟩
  have hnxt_tl := congOccNext_append (head' := scr'[bkt_off + bdst]?.getD 0xFFFFFFFF#32)
    hnd_d hlt_d hnxt_d htl_d hw2_set
    (fun hnil => by
      have hpt_s := (congOccTail_eq_sent_iff hlt_d htl_d).mpr hnil
      dsimp only [scr', scr2]
      rw [ite_pos hpt_s, List.getElem?_set_ne (Nat.ne_of_lt (add_lt_add_le hbdst htb)),
        List.getElem?_set_self (hlen1.symm ▸ Nat.lt_of_lt_of_le (add_lt_le hbdst hbh) hcap),
        Option.getD_some])
    (fun hne_c => by
      have hpt_ns : pt ≠ 0xFFFFFFFF#32 := fun hs =>
        hne_c ((congOccTail_eq_sent_iff hlt_d htl_d).mp hs)
      dsimp only [scr', scr2]
      rw [ite_neg hpt_ns, List.getElem?_set_ne (Nat.ne_of_lt (add_lt_add_le hbdst htb)),
        List.getElem?_set_ne (Nat.ne_of_lt
          (lt_add_of_lt_le (Nat.lt_of_lt_of_le (hpt_off hpt_ns).2.1 hot) htb_le)),
        hscr1_ge_t (bkt_off + bdst) (Nat.le_trans htb_le (Nat.le_add_right _ _))])
    (fun hne_c => by
      have hpt_ns : pt ≠ 0xFFFFFFFF#32 := fun hs =>
        hne_c ((congOccTail_eq_sent_iff hlt_d htl_d).mp hs)
      have hpo := (hpt_off hpt_ns).2.1
      dsimp only [scr', scr2]
      rw [ite_neg hpt_ns,
        List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le (Nat.lt_of_lt_of_le hpo hot)
          (Nat.le_refl _))),
        List.getElem?_set_self (hlen1.symm ▸ Nat.lt_of_lt_of_le hpo hoc)])
    (fun v hv hv_ne => hne_v2 v (hoff_d v hv)
      (fun heq => hw_not_ch bdst hbdst (heq ▸ hv))
      (fun hpt_ns heq => hv_ne (heq ▸ (hpt_all hpt_ns).2.2)))
  refine ⟨hpt_all, hlen', hpre_g,
    wl_ctrl_same_of_agree hlay (hlen'.trans hscrl.symm)
      (fun idx hi => hno_out idx (Or.inr (Or.inl ⟨hi.1, Nat.lt_of_lt_of_le hi.2 hqt⟩))),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre_g idx hi) hseq,
    wl_ht_frame hht hpre_g
      (fun k _ => hno_out (ht_off + k) (Or.inr (Or.inr (Nat.le_add_right _ _)))),
    hne_v2, ⟨hnodup', hnxt_tl.1, htail_d' ▸ hnxt_tl.2⟩, fun k hk hkd => ⟨?_, ?_⟩⟩
  · dsimp only [scr', scr2]
    rw [List.getElem?_set_ne (Nat.ne_of_lt (add_lt_add_le hbdst htb)),
      set_ite_getElem?_ne (fun _ => add_ne_add_of_ne (Ne.symm hkd))
        (fun hne => Nat.ne_of_lt
          (lt_add_of_lt_le (Nat.lt_of_lt_of_le (hpt_off hne).2.1 hot) htb_le)),
      hscr1_ge_t (bkt_off + k) (Nat.le_trans htb_le (Nat.le_add_right _ _))]
  · dsimp only [scr', scr2]
    rw [List.getElem?_set_ne (add_ne_add_of_ne (Ne.symm hkd)),
      set_ite_getElem?_ne (fun _ => Nat.ne_of_gt (add_lt_add_le hk htb))
        (fun hne => Nat.ne_of_lt
          (lt_add_of_lt_le (Nat.lt_of_lt_of_le (hpt_off hne).2.1 hot) (Nat.le_refl _))),
      hscr1_ge_t (tail_off + k) (Nat.le_add_right _ _)]

/-- Re-append detached aligned node `u` (`u ∉ rest`, `∀ b, u ∉ chains b`) onto bucket `bdst`. -/
public theorem wlMergeBktOk_reappend {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz u bdst : Nat}
    {scr : List (BitVec 32)} {nxt : BitVec 32} {rest : List Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hb : WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr
      (BitVec.ofNat 32 u) (u :: rest))
    (hbdst : bdst < occ_bkt)
    (hnxt_eq : nxt = scr[u + 2]?.getD 0xFFFFFFFF#32) :
    let pt := scr[tail_off + bdst]?.getD 0xFFFFFFFF#32
    let scr1 := scr.set (u + 2) 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bdst) (BitVec.ofNat 32 u)
      else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 u)
    let scr' := scr2.set (tail_off + bdst) (BitVec.ofNat 32 u)
    (pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat) ∧
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    WlMergeBktOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr' nxt rest := by
  intro pt scr1 scr2 scr'
  obtain ⟨hcq, hqi, hit, htb, hbh, hhc⟩ := lay_chains hlay
  have hct := lay_co_le_tail hcq hqi hit; have htb_le := le_of_add_le htb
  have hch := lay_co_le_ht hcq hqi hit htb hbh; have hcap := le_of_add_le hhc
  rcases hb with ⟨h1, h2, h3, hnd_ok, hoff, hnd_r, hnxt_u, chains, hch_fn, hdisj, hdisj_r⟩
  have hot : occ_end ≤ tail_off := Nat.le_trans h2 hct
  have hoc : occ_end ≤ h.scratch_cap.toNat := Nat.le_trans h2 (Nat.le_trans hch hcap)
  have hu_off := hoff u (List.mem_cons_self ..)
  have hu_nd := List.nodup_cons.mp hnd_r
  have hu2_t : u + 2 < tail_off := Nat.lt_of_lt_of_le hu_off.2.1 hot
  have hu_not_ch : ∀ k < occ_bkt, u ∉ chains k :=
    fun k hk hu_k => hdisj_r k hk u hu_k (List.mem_cons_self ..)
  obtain ⟨hpt_all, hlen', hpre_g, hlay_out, hseq_out, hht_out, hne_v2, hch_d, hch_o⟩ :=
    wl_append_bkt_core (w := u) (scr1 := scr1) hsc_lt hlay hscrl (by rw [List.length_set, hscrl])
      hseq hht h1 h2 hbdst hch_fn hu2_t hu_not_ch
      (fun idx hidx => List.getElem?_set_ne <| by
        rcases hidx with hi | ⟨hi, _⟩ | hi
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_trans hu_off.1 (Nat.le_add_right _ 2)))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hu_off.2.1 (Nat.le_trans h2 hi))
        · exact Nat.ne_of_lt
            (Nat.lt_of_lt_of_le hu_off.2.1 (Nat.le_trans h2 (Nat.le_trans hch hi))))
      (fun idx hi => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu2_t hi)))
      (List.getElem?_set_self (hscrl.symm ▸ Nat.lt_of_lt_of_le hu_off.2.1 hoc))
      (fun v _ hvu => List.getElem?_set_ne fun h => hvu (Nat.add_right_cancel h).symm)
  refine ⟨fun hne => (hpt_all hne).2.1, hlen', hlay_out, hseq_out, hht_out,
    ⟨h1, h2, h3, fun v hv => ?_, fun v hv => hoff v (List.mem_cons_of_mem u hv), hu_nd.2, ?_,
      fun k => if k = bdst then chains bdst ++ [u] else chains k, ?_,
      wl_chains_append_disj hdisj hu_not_ch, ?_⟩⟩
  · have hv_t : v < tail_off := Nat.lt_of_lt_of_le (add_lt_of_add2_lt hv.2.1) hot
    have hv0 : scr'[v]? = scr[v]? := by
      dsimp only [scr', scr2, scr1]
      rw [List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le hv_t (Nat.le_refl _))),
        set_ite_getElem?_ne (fun _ => Nat.ne_of_gt (lt_add_of_lt_le hv_t htb_le))
          (fun hne => mod3_add_ne (hpt_all hne).2.1.1 (hpt_all hne).2.1.2.2 hv.2.2 rfl),
        List.getElem?_set_ne (mod3_add_ne hu_off.1 hu_off.2.2 hv.2.2 rfl)]
    rw [hv0]; obtain ⟨hgn, hin⟩ := hnd_ok v hv
    exact ⟨hgn, congGateInSeq_frame hpre_g hin⟩
  · rw [hnxt_eq]
    refine congOccNext_frame (fun v hv => hne_v2 v (hoff v (List.mem_cons_of_mem u hv))
      (fun heq => hu_nd.1 (heq ▸ hv))
      (fun hne heq => hdisj_r bdst hbdst pt.toNat (hpt_all hne).1
        (List.mem_cons_of_mem u (heq ▸ hv)))) hnxt_u.2
  · intro k hk
    by_cases hkd : k = bdst
    · subst k; simp only [↓reduceIte]
      refine ⟨fun z hz => ?_, hch_d.1, hch_d.2.1, hch_d.2.2⟩
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact (hch_fn bdst hbdst).1 z hz1
      · rw [List.mem_singleton.mp hz2]; exact hu_off
    · simp only [hkd, ↓reduceIte]
      obtain ⟨hoff_k, hnd_k, hnxt_k, htl_k⟩ := hch_fn k hk
      obtain ⟨hbkt_k, htl_k_eq⟩ := hch_o k hk hkd
      refine ⟨hoff_k, hnd_k, ?_, by rw [htl_k_eq]; exact htl_k⟩
      rw [hbkt_k]
      exact congOccNext_frame (fun v hv => hne_v2 v (hoff_k v hv)
        (fun heq => hu_not_ch k hk (heq ▸ hv))
        (fun hpt_ns heq => hdisj k hk bdst hbdst hkd v hv (heq ▸ (hpt_all hpt_ns).1))) hnxt_k
  · intro k hk v hvk hvr
    by_cases hkd : k = bdst
    · subst k; simp only [↓reduceIte] at hvk
      rcases List.mem_append.mp hvk with hvk' | hvk'
      · exact hdisj_r bdst hbdst v hvk' (List.mem_cons_of_mem u hvr)
      · rw [List.mem_singleton.mp hvk'] at hvr; exact hu_nd.1 hvr
    · simp only [hkd, ↓reduceIte] at hvk
      exact hdisj_r k hk v hvk (List.mem_cons_of_mem u hvr)

/-- Append fresh node at `occ_end` to bucket `bs` in `worklist_extract`, advancing `occ_end + 3`. -/
public theorem wl_push_fresh_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end bs : Nat}
    {scr : List (BitVec 32)} {gn raw_r : BitVec 32}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr)
    (hocc3 : occ_end + 3 ≤ co) (hbs : bs < occ_bkt) (hgn : gn.toNat < g_len)
    (hin_gn : CongGateInSeq scr g_len gn.toNat 0) :
    let pt := scr[tail_off + bs]?.getD 0xFFFFFFFF#32
    let scr1 := ((scr.set occ_end gn).set (occ_end + 1) raw_r).set (occ_end + 2) 0xFFFFFFFF#32
    let scr2 := if pt = 0xFFFFFFFF#32 then scr1.set (bkt_off + bs) (BitVec.ofNat 32 occ_end)
      else scr1.set (pt.toNat + 2) (BitVec.ofNat 32 occ_end)
    let scr' := scr2.set (tail_off + bs) (BitVec.ofNat 32 occ_end)
    (pt ≠ 0xFFFFFFFF#32 → CongOccNodeOff g_len occ_end pt.toNat) ∧
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    CongOccListsOk g_len (occ_end + 3) co occ_bkt bkt_off tail_off scr' := by
  intro pt scr1 scr2 scr'
  obtain ⟨hcq, hqi, hit, htb, hbh, hhc⟩ := lay_chains hlay
  have hct := lay_co_le_tail hcq hqi hit; have htb_le := le_of_add_le htb
  have hch := lay_co_le_ht hcq hqi hit htb hbh; have hcap := le_of_add_le hhc
  rcases hocc with ⟨h1, h2, h3, hnd_ok, chains, hch_fn, hdisj⟩
  have hot3 : occ_end + 3 ≤ tail_off := Nat.le_trans hocc3 hct
  have hot : occ_end ≤ tail_off := Nat.le_trans (Nat.le_add_right _ 3) hot3
  have hoc3 : occ_end + 3 ≤ h.scratch_cap.toNat := Nat.le_trans hocc3 (Nat.le_trans hch hcap)
  have hoe2_lt : occ_end + 2 < occ_end + 3 := Nat.lt_succ_self (occ_end + 2)
  have hoe2_t : occ_end + 2 < tail_off := Nat.lt_of_lt_of_le hoe2_lt hot3
  have hoe0_t : occ_end < tail_off := add_lt_of_add2_lt hoe2_t
  have hlen1 : scr1.length = h.scratch_cap.toNat := by
    rw [List.length_set, List.length_set, List.length_set, hscrl]
  have hscr1_ne : ∀ idx, occ_end ≠ idx → occ_end + 1 ≠ idx → occ_end + 2 ≠ idx →
      scr1[idx]? = scr[idx]? := fun idx h0 h1' h2' => by
    dsimp only [scr1]
    rw [List.getElem?_set_ne h2', List.getElem?_set_ne h1', List.getElem?_set_ne h0]
  have hscr1_lt : ∀ idx, idx < occ_end → scr1[idx]? = scr[idx]? := fun idx hi =>
    hscr1_ne idx (Nat.ne_of_gt hi)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 1)))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)))
  have hscr1_ge : ∀ idx, occ_end + 3 ≤ idx → scr1[idx]? = scr[idx]? := fun idx hi =>
    hscr1_ne idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_of_add2_lt hoe2_lt) hi))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le (add1_lt_of_add2_lt hoe2_lt) hi))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hoe2_lt hi))
  have hoe_not_ch : ∀ k < occ_bkt, occ_end ∉ chains k := fun k hk hmem =>
    Nat.lt_irrefl occ_end (add_lt_of_add2_lt ((hch_fn k hk).1 occ_end hmem).2.1)
  obtain ⟨hpt_all, hlen', hpre_g, hlay_out, hseq_out, hht_out, hne_v2, hch_d, hch_o⟩ :=
    wl_append_bkt_core (w := occ_end) (scr1 := scr1) hsc_lt hlay hscrl hlen1 hseq hht h1 h2 hbs
      hch_fn hoe2_t hoe_not_ch
      (fun idx hidx => by
        rcases hidx with hi | ⟨hi, _⟩ | hi
        · exact hscr1_lt idx (Nat.lt_of_lt_of_le hi h1)
        · exact hscr1_ge idx (Nat.le_trans hocc3 hi)
        · exact hscr1_ge idx (Nat.le_trans hocc3 (Nat.le_trans hch hi)))
      (fun idx hi => hscr1_ge idx (Nat.le_trans hot3 hi))
      (List.getElem?_set_self (by
        rw [List.length_set, List.length_set, hscrl]; exact Nat.lt_of_lt_of_le hoe2_lt hoc3))
      (fun v hv _ => hscr1_lt (v + 2) hv.2.1)
  have h3' : (occ_end + 3 - g_len) % 3 = 0 := by
    rw [Nat.sub_add_comm h1, Nat.add_mod_right]; exact h3
  refine ⟨fun hne => (hpt_all hne).2.1, hlen', hlay_out, hseq_out, hht_out,
    ⟨Nat.le_trans h1 (Nat.le_add_right occ_end 3), hocc3, h3', fun v hv => ?_,
      fun k => if k = bs then chains bs ++ [occ_end] else chains k, ?_,
      wl_chains_append_disj hdisj hoe_not_ch⟩⟩
  · by_cases hvo : v = occ_end
    · subst v
      have hv0 : scr'[occ_end]? = some gn := by
        dsimp only [scr', scr2, scr1]
        rw [List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le hoe0_t (Nat.le_refl _))),
          set_ite_getElem?_ne (fun _ => Nat.ne_of_gt (lt_add_of_lt_le hoe0_t htb_le))
            (fun hne => Nat.ne_of_lt (hpt_all hne).2.1.2.1),
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self occ_end)
            (Nat.le_succ (occ_end + 1)))),
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self occ_end)),
          List.getElem?_set_self (hscrl.symm ▸ Nat.lt_of_lt_of_le (add_lt_of_add2_lt hoe2_lt) hoc3)]
      rw [hv0, Option.getD_some]; exact ⟨hgn, congGateInSeq_frame hpre_g hin_gn⟩
    · have hv_old := occNodeOff_prev h1 h3 hv hvo
      have hv_t : v < tail_off := Nat.lt_of_lt_of_le (add_lt_of_add2_lt hv_old.2.1) hot
      have hv0 : scr'[v]? = scr[v]? := by
        dsimp only [scr', scr2]
        rw [List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le hv_t (Nat.le_refl _))),
          set_ite_getElem?_ne (fun _ => Nat.ne_of_gt (lt_add_of_lt_le hv_t htb_le))
            (fun hne => mod3_add_ne (hpt_all hne).2.1.1 (hpt_all hne).2.1.2.2 hv_old.2.2 rfl),
          hscr1_lt v (add_lt_of_add2_lt hv_old.2.1)]
      rw [hv0]; obtain ⟨hgn_v, hin_v⟩ := hnd_ok v hv_old
      exact ⟨hgn_v, congGateInSeq_frame hpre_g hin_v⟩
  · intro k hk
    by_cases hkb : k = bs
    · subst k; simp only [↓reduceIte]
      refine ⟨fun z hz => ?_, hch_d.1, hch_d.2.1, hch_d.2.2⟩
      rcases List.mem_append.mp hz with hz1 | hz2
      · have hz_o := (hch_fn bs hbs).1 z hz1
        exact ⟨hz_o.1, Nat.lt_of_lt_of_le hz_o.2.1 (Nat.le_add_right occ_end 3), hz_o.2.2⟩
      · rw [List.mem_singleton.mp hz2]; exact ⟨h1, hoe2_lt, h3⟩
    · simp only [hkb, ↓reduceIte]
      obtain ⟨hoff_k, hnd_k, hnxt_k, htl_k⟩ := hch_fn k hk
      obtain ⟨hbkt_k, htl_k_eq⟩ := hch_o k hk hkb
      refine ⟨fun z hz => by
        have hz_o := hoff_k z hz
        exact ⟨hz_o.1, Nat.lt_of_lt_of_le hz_o.2.1 (Nat.le_add_right occ_end 3), hz_o.2.2⟩,
        hnd_k, ?_, by rw [htl_k_eq]; exact htl_k⟩
      rw [hbkt_k]
      exact congOccNext_frame (fun v hv => hne_v2 v (hoff_k v hv)
        (fun heq => hoe_not_ch k hk (heq ▸ hv))
        (fun hpt_ns heq => hdisj k hk bs hbs hkb v hv (heq ▸ (hpt_all hpt_ns).1))) hnxt_k

/-! ## 3. `WlStOk` & `EvHeap` Carving / Packing Helpers -/

@[expose] public def WlStOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat)
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs ∧
  CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
  CongCtrlLayout h vs.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
    ht_off ht_sz ∧
  CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len 0 ∧
  CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
    g_len ht_off ht_sz ∧
  CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off vs.scratch_buf

public theorem wl_carve_repr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (array (t := i32) h.repr vs.repr ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m := by
  have hc := ev_carve_single_heap (a := .repr) (d_true rfl) hm
  dsimp only [arrAtom] at hc; fperm hc

public theorem wl_pack_set_repr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.repr repr' ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congEvalGateArrs.filter (· ≠ .repr)) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .repr repr') R m := by
  refine ev_set_single_heap (a := .repr) (d_true rfl) rfl (v := repr') ?_
  dsimp only [arrAtom]
  rw [show (vs.set .repr repr').repr = repr' from ArrVals.get_set_self vs .repr repr']; fperm hm

public theorem wl_carve_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m := by
  have hc := ev_carve_single_heap (a := .scratch_buf) (d_true rfl) hm
  dsimp only [arrAtom] at hc
  exact hc

public theorem wl_pack_set_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {rs' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_res_sz rs').At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m) :
    EvHeap (h.set_res_sz rs') hp (vs.set .scratch_buf scr') R m := by
  refine ev_set_single_heap (a := .scratch_buf) (d_true rfl) rfl (v := scr') ?_
  dsimp only [arrAtom]
  rw [show (vs.set .scratch_buf scr').scratch_buf = scr' from
    ArrVals.get_set_self vs .scratch_buf scr']
  exact hm

public theorem wl_carve_scr_vals_trl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail vs.trail ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs ⋆ R)) m := by
  have hc := ev_carve_heap (sub := [.scratch_buf, .values, .trail]) (d_true rfl) (d_true rfl) hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hc
  rw [Std.ExtHashMap.sep_emp] at hc
  fperm hc

public theorem wl_pack_scr_vals_trl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail vs.trail ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  let vs' := vs.set .scratch_buf scr'
  have hrem : ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs' =
      ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .values, .trail])) vs :=
    ArrSet.congr_vals fun a ha => by
      have hns : a ≠ .scratch_buf := fun heq => by
        have := (List.mem_filter.mp ha).2; rw [heq] at this; cases this
      exact ArrVals.get_set_ne vs hns scr'
  dsimp only [EvHeap]
  rw [ArrSet.carve [.scratch_buf, .values, .trail] (d_true rfl) congEvalGateArrs_nodup (d_true rfl)]
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
  rw [Std.ExtHashMap.sep_emp, hrem,
    show vs'.scratch_buf = scr' from ArrVals.get_set_self vs .scratch_buf scr',
    show vs'.values = vs.values from
      ArrVals.get_set_ne (a := .scratch_buf) (b := .values) vs (fun h => by cases h) scr',
    show vs'.trail = vs.trail from
      ArrVals.get_set_ne (a := .scratch_buf) (b := .trail) vs (fun h => by cases h) scr']
  fperm hm

/-! ## 4. `WlStOk` State Transitions -/

public theorem wlStOk_with_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ht_sz'
      occ_end occ_end' : Nat} {scr' : List (BitVec 32)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hl : scr'.length = h.scratch_cap.toNat)
    (hlay' : CongCtrlLayout h scr' g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz')
    (hseq' : CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat scr' g_len 0)
    (hht' : CongHtInv congAndArityMax F_cur h.cur_vars.toNat scr' scr' g_len ht_off ht_sz')
    (hocc' : CongOccListsOk g_len occ_end' ctrl_off occ_bkt bkt_off tail_off scr')
    (rs' : BitVec 64 := h.res_sz) :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz'
      occ_end' h0 (h.set_res_sz rs') vs0 (vs.set .scratch_buf scr') := by
  rcases hok with ⟨hst, hmk, _, _, _, _⟩
  let h' := h.set_res_sz rs'
  let vs' := vs.set .scratch_buf scr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen' : ArrLensOk h' congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs
      rw [show vs'.get .scratch_buf = scr' from ArrVals.get_set_self vs .scratch_buf scr']
      exact hl
    · rw [hun a hs]; exact hst.arr_lens a ha
  have hcore' := cg_congDenseCore_congr (h' := h') hst.core rfl rfl rfl rfl rfl rfl
    hst.core.cur_level_zero rfl rfl hst.core.witness.inconsistent_sound
    (hun .values (fun h => by cases h)) (hun .level (fun h => by cases h))
    (hun .reason (fun h => by cases h)) (hun .trail (fun h => by cases h))
    (hun .trail_pos (fun h => by cases h)) (hun .frame_trail (fun h => by cases h))
    (hun .arena (fun h => by cases h)) (hun .watch_vec (fun h => by cases h))
    (hun .watch_stk (fun h => by cases h))
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [show vs'.arena = vs.arena from hun .arena (fun h => by cases h)]; exact hst.arena_refs
  have hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
    rw [show vs'.repr = vs.repr from hun .repr (fun h => by cases h)]; exact hst.repr_inv
  have hmk' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark := by
    rw [show vs'.lit_mark = vs.lit_mark from hun .lit_mark (fun h => by cases h)]; exact hmk
  have hsb : vs'.scratch_buf = scr' := ArrVals.get_set_self vs .scratch_buf scr'
  have hgu' : vs'.glue_used[23]? = vs0.glue_used[23]? := by
    rw [show vs'.glue_used = vs.glue_used from hun .glue_used (fun h => by cases h)]
    exact hst.glue_used23_eq
  exact ⟨⟨hlen', hcore', hst.hdr.trans hhdr, hrefs', hrepr', hgu'⟩, hmk',
    hsb ▸ hlay', hsb ▸ hseq', hsb ▸ hht', hsb ▸ hocc'⟩

public theorem wlStOk_of_eval {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_ev ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals}
    (hok : WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h vs0 vs)
    (hin_ev : CongGateInSeq vs.scratch_buf g_len g_ev 0)
    (hcfg' : h.CfgEq h') (hlen' : ArrLensOk h' congEvalGateArrs vs')
    (hcore' : CongDenseCore F0 F_cur h' vs')
    (hclr' : CongLitMarksClear h'.max_vars.toNat vs'.lit_mark)
    (hcv' : h'.cur_vars = h.cur_vars) (hfl' : h'.fuel = h.fuel)
    (har' : h'.arena_len = h.arena_len) (htp' : h'.tmp_len = h.tmp_len)
    (hmc' : h'.min_clr_len = h.min_clr_len) (hex' : h'.extend_len = h.extend_len)
    (hdl' : h'.delayed_len = h.delayed_len) (hd' : h'.d = h.d)
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrepr' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr)
    (hpref' : ∀ idx < g_len,
      (idx < g_ev ∨ g_ev + 2 + congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32) ≤ idx) →
      vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hseq' : CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0)
    (hstr' : congGateStride (vs'.scratch_buf[g_ev + 1]?.getD 0#32) =
      congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32))
    (hht' : CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
      g_len ht_off ht_sz)
    (hlay' : CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz)
    (hfr' : ∀ idx < h.scratch_cap.toNat, idx < ht_off →
      (idx < g_ev ∨ g_ev + 2 + congGateStride (vs.scratch_buf[g_ev + 1]?.getD 0#32) ≤ idx) →
      idx ≠ ctrl_off + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hgu' : vs'.glue_used[23]? = vs.glue_used[23]?) :
    WlStOk F0 F_cur g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz
      occ_end h0 h' vs0 vs' := by
  rcases hok with ⟨hst, _, hlays, hseqs, _, hoccs⟩
  have hhdr : UnitHdrFrame h h' := ⟨hcfg', hcv', hfl', har', htp', hmc', hex', hdl', hd'⟩
  have hst' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' :=
    ⟨hlen', hcore', hst.hdr.trans hhdr, hrefs'.trans hst.arena_refs, hrepr',
      hgu'.trans hst.glue_used23_eq⟩
  have hocc' := congOccListsOk_of_ev_frame hoccs hlays hseqs hin_ev hpref' hstr' hfr'
  exact ⟨hst', hclr', hlay', hseq', hht', hocc'⟩

/-! ## 5. Control Arithmetic, Growth, Rehash Clear & Exit WP Helpers -/

public theorem wl_ctrl_eqs {h : FullHdr} {scr : List (BitVec 32)} {g_len : Nat}
    {ctrl_off : BitVec 64} {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound) (hscrl : scr.length = h.scratch_cap.toNat)
    (hlay : CongCtrlLayout h scr g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz) :
    (∀ k : Nat, k ≤ 11 → (ctrl_off + BitVec.ofNat 64 k).toNat = ctrl_off.toNat + k) ∧
    (BitVec.ofNat 64 ht_off).toNat = ht_off ∧ (BitVec.ofNat 64 ht_sz).toNat = ht_sz ∧
    (BitVec.ofNat 64 bkt_off).toNat = bkt_off ∧ (BitVec.ofNat 64 tail_off).toNat = tail_off ∧
    (BitVec.ofNat 64 inq_off).toNat = inq_off ∧ (BitVec.ofNat 64 q_off).toNat = q_off ∧
    scr[ctrl_off.toNat]?.getD 0#32 = BitVec.ofNat 32 occ_bkt ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 1]?.getD 0#32) = BitVec.ofNat 64 bkt_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 2]?.getD 0#32) = BitVec.ofNat 64 inq_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 3]?.getD 0#32) = BitVec.ofNat 64 q_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 6]?.getD 0#32) = BitVec.ofNat 64 ht_off ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 7]?.getD 0#32) = BitVec.ofNat 64 ht_sz ∧
    BitVec.setWidth 64 (scr[ctrl_off.toNat + 9]?.getD 0#32) = BitVec.ofNat 64 tail_off := by
  have hsc32 : h.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hsc_lt (d_true rfl)
  rcases hlay with ⟨_, _, hc12, _, _, hs0, hs1, hs2, hs3, hs6, hs7, hs9,
    _, _, _, _, hcq, hqi, hit, htb, hbh, hht_cap, _, _, _⟩
  have hht_le : ht_off ≤ h.scratch_cap.toNat := le_of_add_le hht_cap
  have hsz_le : ht_sz ≤ h.scratch_cap.toNat := Nat.le_trans (Nat.le_add_left ht_sz ht_off) hht_cap
  have hbk_le : bkt_off ≤ h.scratch_cap.toNat := Nat.le_trans (le_of_add_le hbh) hht_le
  have htl_le : tail_off ≤ h.scratch_cap.toNat := Nat.le_trans (le_of_add_le htb) hbk_le
  have hin_le : inq_off ≤ h.scratch_cap.toNat :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right inq_off _) hit) htl_le
  have hq_le : q_off ≤ h.scratch_cap.toNat :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right q_off _) hqi) hin_le
  have hlt32 : ∀ {n}, n ≤ h.scratch_cap.toNat → n < 2 ^ 32 := fun hn => Nat.lt_of_le_of_lt hn hsc32
  have hadd : ∀ k : Nat, k ≤ 11 → (ctrl_off + BitVec.ofNat 64 k).toNat = ctrl_off.toNat + k :=
    fun k hk => by
      have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (d_true rfl)
      have hsum : ctrl_off.toNat + k < 2 ^ 64 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left
          (Nat.le_trans hk (d_true rfl)) ctrl_off.toNat) hc12) hsc32) (d_true rfl)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsum]
  have hof : ∀ {n}, n < 2 ^ 32 → (BitVec.ofNat 64 n).toNat = n := fun hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (d_true rfl))]
  have hzw : ∀ {n}, n < 2 ^ 32 → BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n :=
    fun hn => by
      apply BitVec.eq_of_toNat_eq
      rw [wl_zext32_toNat, wl_bv32_ofNat_toNat_lt hn, hof hn]
  have _ := hscrl
  exact ⟨hadd, hof (hlt32 hht_le), hof (hlt32 hsz_le), hof (hlt32 hbk_le),
    hof (hlt32 htl_le), hof (hlt32 hin_le), hof (hlt32 hq_le),
    hs0, by rw [hs1]; exact hzw (hlt32 hbk_le),
    by rw [hs2]; exact hzw (hlt32 hin_le), by rw [hs3]; exact hzw (hlt32 hq_le),
    by rw [hs6]; exact hzw (hlt32 hht_le), by rw [hs7]; exact hzw (hlt32 hsz_le),
    by rw [hs9]; exact hzw (hlt32 htl_le)⟩

public theorem wl_do_grow_ctrl {h : FullHdr} {scr : List (BitVec 32)}
    {g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off : Nat} {ht_sz : BitVec 64}
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz.toNat)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hpre : ht_sz.toNat < 8388608 ∧ ht_off + (ht_sz <<< 1#64).toNat ≤ h.scratch_cap.toNat) :
    let ht_sz2 := ht_sz <<< 1#64
    let scr' := scr.set (co + 7) (BitVec.setWidth 32 ht_sz2)
    0 < ht_sz2.toNat ∧ ht_sz2.toNat < 2 ^ 30 ∧ ht_off + ht_sz2.toNat ≤ h.scratch_cap.toNat ∧
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz2.toNat := by
  intro ht_sz2 scr'
  have hsh : ht_sz2.toNat = 2 * ht_sz.toNat := wl_bv64_shl1_lt (Nat.lt_trans hpre.1 (d_true rfl))
  rcases hlay with ⟨hc0, hc1, hc12, hgc, hgm, s0, s1, s2, s3, s6, _, s9, ho_pos, ho_max, hpow,
    hht_pos, hcq, hqi, hit, htb, hbh, _, hqh, hql, hqok⟩
  have hno : ∀ idx, idx ≠ co + 7 → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hno_k : ∀ {k}, decide (k ≠ 7) = true → scr'[co + k]? = scr[co + k]? :=
    fun hk => hno _ (add_ne_add_of_ne (d_true hk))
  have h7 : scr'[co + 7]?.getD 0#32 = BitVec.ofNat 32 ht_sz2.toNat := by
    dsimp only [scr']
    rw [List.getElem?_set_self (hscrl.symm ▸ Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (d_true rfl) co) hc12), Option.getD_some]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  have hpos2 : 0 < ht_sz2.toNat := hsh ▸ Nat.mul_pos (d_true rfl) hht_pos
  have hlt30 : ht_sz2.toNat < 2 ^ 30 :=
    hsh ▸ Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpre.1 (d_true rfl)) (d_true rfl)
  refine ⟨hpos2, hlt30, hpre.2, by rw [List.length_set, hscrl],
    ⟨hc0, hc1, hc12, hgc, hgm,
     by rw [hno co (Nat.ne_of_lt (Nat.lt_add_of_pos_right (d_true rfl)))]; exact s0,
     by rw [hno_k rfl]; exact s1, by rw [hno_k rfl]; exact s2,
     by rw [hno_k rfl]; exact s3, by rw [hno_k rfl]; exact s6, h7,
     by rw [hno_k rfl]; exact s9, ho_pos, ho_max, hpow, hpos2,
     hcq, hqi, hit, htb, hbh, hpre.2,
     by rw [hno_k rfl]; exact hqh, by rw [hno_k rfl]; exact hql,
     fun k hk => by
       rw [hno_k rfl] at hk; rw [hno_k rfl]
       rw [hno (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt)
         (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) co)
           (Nat.le_trans hcq (Nat.le_add_right q_off _))))]
       exact hqok k hk⟩⟩

public theorem wl_set_mode_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {scr : List (BitVec 32)} {mval : BitVec 32} (j : Nat) (hj : j = 10 ∨ j = 11)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr) :
    let scr' := scr.set (co + j) mval
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr' := by
  intro scr'
  have hj_lt12 : j < 12 := by rcases hj with rfl | rfl <;> exact d_true rfl
  have hj_ge10 : 10 ≤ j := by rcases hj with rfl | rfl <;> exact d_true rfl
  rcases hlay with ⟨hc0, hc1, hc12, hgl, hgm, s0, s1, s2, s3, s6, s7, s9, ho_pos, ho_max, hpow,
    hht_pos, hcq, hqi, hit, htb, hbh, hhc, hqh, hql, hqok⟩
  have hne : ∀ idx, idx ≠ co + j → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hne_k : ∀ {k}, decide (k < 10) = true → scr'[co + k]? = scr[co + k]? :=
    fun hk => hne _ (add_ne_add_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true hk) hj_ge10)))
  have hcoj_q : co + j < q_off := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt12 co) hcq
  have hcoj_t : co + j < tail_off :=
    Nat.lt_of_lt_of_le hcoj_q (Nat.le_trans (Nat.le_add_right q_off _) (lay_q_le_tail hqi hit))
  have hcoj_b : co + j < bkt_off := Nat.lt_of_lt_of_le hcoj_t (le_of_add_le htb)
  have hcoj_h : co + j < ht_off := Nat.lt_of_lt_of_le hcoj_b (le_of_add_le hbh)
  have hocc_c := hocc.2.1
  have hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi =>
    hne idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans hgl (Nat.le_add_right co j))))
  have hlay_out : CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    ⟨hc0, hc1, hc12, hgl, hgm,
      by rw [hne co (Nat.ne_of_lt (Nat.lt_add_of_pos_right
        (Nat.lt_of_lt_of_le (d_true rfl) hj_ge10)))]; exact s0,
      by rw [hne_k rfl]; exact s1, by rw [hne_k rfl]; exact s2,
      by rw [hne_k rfl]; exact s3, by rw [hne_k rfl]; exact s6,
      by rw [hne_k rfl]; exact s7, by rw [hne_k rfl]; exact s9,
      ho_pos, ho_max, hpow, hht_pos, hcq, hqi, hit, htb, hbh, hhc,
      by rw [hne_k rfl]; exact hqh, by rw [hne_k rfl]; exact hql,
      fun k hk => by
        rw [hne_k rfl] at hk; rw [hne_k rfl]
        rw [hne (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt)
          (Nat.ne_of_gt (lt_add_of_lt_le hcoj_q (Nat.le_refl _)))]
        exact hqok k hk⟩
  refine ⟨by rw [List.length_set, hscrl], hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    wl_ht_frame hht hpre (fun k _ => hne (ht_off + k)
      (Nat.ne_of_gt (lt_add_of_lt_le hcoj_h (Nat.le_refl _)))),
    congOccListsOk_frame hocc
      (fun idx hi => hne idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi
        (Nat.le_trans hocc_c (Nat.le_add_right co j)))))
      (fun b _ => hne (bkt_off + b) (Nat.ne_of_gt (lt_add_of_lt_le hcoj_b (Nat.le_refl _))))
      (fun b _ => hne (tail_off + b) (Nat.ne_of_gt (lt_add_of_lt_le hcoj_t (Nat.le_refl _))))⟩

public theorem wl_rehash_clear_step {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {scrh : List (BitVec 32)} {ih : BitVec 64}
    (hsc_lt : h.scratch_cap.toNat < dimacsBound)
    (hlay : CongCtrlLayout h scrh g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hscrl : scrh.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scrh g_len 0)
    (hht : ∀ k < ih.toNat, scrh[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hocc : CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh)
    (hih_lt : ih.toNat < ht_sz) :
    let scrh' := scrh.set (ht_off + ih.toNat) 0xFFFFFFFF#32
    (BitVec.ofNat 64 ht_off + ih).toNat = ht_off + ih.toNat ∧
    (BitVec.ofNat 64 ht_off + ih).toNat < scrh.length ∧
    (ih + 1#64).toNat = ih.toNat + 1 ∧ scrh'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scrh' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scrh' g_len 0 ∧
    (∀ k < ih.toNat + 1, scrh'[ht_off + k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
    CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh' := by
  intro scrh'
  have hsc64 : h.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc_lt (d_true rfl)
  obtain ⟨hcq, hqi, hit, htb, hbh, hht_cap⟩ := lay_chains hlay
  have hhti_cap : ht_off + ih.toNat < h.scratch_cap.toNat := add_lt_le hih_lt hht_cap
  have hht_lt64 : ht_off < 2 ^ 64 := Nat.lt_of_le_of_lt (le_of_add_le hht_cap) hsc64
  have hhti_n : (BitVec.ofNat 64 ht_off + ih).toNat = ht_off + ih.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hht_lt64,
      Nat.mod_eq_of_lt (Nat.lt_trans hhti_cap hsc64)]
  have hih1_n : (ih + 1#64).toNat = ih.toNat + 1 := by
    have h1 : ih.toNat + 1 ≤ h.scratch_cap.toNat :=
      Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left ih.toNat ht_off)
        hhti_cap)) (Nat.le_refl _)
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hsc64)]
  have hlen' : scrh'.length = h.scratch_cap.toNat := by rw [List.length_set, hscrl]
  have hno : ∀ idx, idx < ht_off → scrh'[idx]? = scrh[idx]? :=
    fun idx hidx => List.getElem?_set_ne (Nat.ne_of_gt (lt_add_of_lt_le hidx (Nat.le_refl _)))
  have hch := lay_co_le_ht hcq hqi hit htb hbh
  have hq_ht : q_off + occ_bkt ≤ ht_off :=
    Nat.le_trans (lay_q_le_tail hqi hit) (lay_tail_le_ht htb hbh)
  have hocc_h : occ_end ≤ ht_off := Nat.le_trans hocc.2.1 hch
  have hpre : ∀ idx < g_len, scrh'[idx]? = scrh[idx]? :=
    fun idx hi => hno idx (Nat.lt_of_lt_of_le hi (Nat.le_trans hocc.1 hocc_h))
  refine ⟨hhti_n, hhti_n.symm ▸ hscrl.symm ▸ hhti_cap, hih1_n, hlen',
    wl_ctrl_same_of_agree hlay (hlen'.trans hscrl.symm)
      (fun idx hk => hno idx (Nat.lt_of_lt_of_le hk.2 hq_ht)),
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq, fun k hk => ?_,
    congOccListsOk_frame hocc (fun idx hi => hno idx (Nat.lt_of_lt_of_le hi hocc_h))
      (fun b hb => hno (bkt_off + b) (add_lt_le hb hbh))
      (fun b hb => hno (tail_off + b) (Nat.lt_of_lt_of_le (add_lt_le hb htb) (le_of_add_le hbh)))⟩
  by_cases hki : k = ih.toNat
  · subst hki; dsimp only [scrh']
    rw [List.getElem?_set_self (hscrl.symm ▸ hhti_cap), Option.getD_some]
  · dsimp only [scrh']
    rw [List.getElem?_set_ne (add_ne_add_of_ne (Ne.symm hki))]
    exact hht k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)

public theorem wl_exit_ret_wp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 sout_h : FullHdr} {vs0 sout_vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Γ : Env} {mout : Mem 64}
    (hst : CongCoreState F0 F_cur congEvalGateArrs h0 sout_h vs0 sout_vs)
    (hclr : CongLitMarksClear sout_h.max_vars.toNat sout_vs.lit_mark)
    (hmout : EvHeap sout_h hp sout_vs R mout)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
      CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun _Js => .cons (fun p => .ret (.var p.fst, ())) .nil)
      fun Js => .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p =>
        .load i64 (.var p.fst) fun ld =>
        .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p =>
        .jnz (.var p.fst) (.jump Js.fst (.imm 20, ())) (.jump Js.fst (.imm 1, ()))) mout := by
  refine wp_join_group
    (fun p mret => mret = mout ∧ (p.1 = 1#64 ∨ p.1 = 20#64) ∧ (p.1 = 20#64 → F0.Unsat))
    (fun _ p mret h => by
      rcases p with ⟨r, ⟨⟩⟩; rcases h with ⟨hmret, hr, huns⟩
      subst hmret
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hQ r sout_h sout_vs mret hst.hdr.cfg hst.arr_lens hst.core hclr
            hst.hdr.cur_vars hst.hdr.fuel hst.hdr.arena_len hst.hdr.tmp_len
            hst.hdr.min_clr_len hst.hdr.extend_len hst.hdr.delayed_len hst.hdr.d_eq
            hst.arena_refs hst.repr_inv hr huns hst.glue_used23_eq hmout)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨rfl, Or.inr rfl, fun _ => cg_unsat_of_inconsistent hst.core.witness hc⟩
        · ftactic =>
            exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
