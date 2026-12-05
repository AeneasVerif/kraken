/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic

/-!
# Pure BFS Invariants & Soundness for `kissat_vivify_deduce` (`Proofs.Vivify.DeduceTheory`)

Queue (`VivQueueOk`), closure (`VivClosedOk`), learned-clause (`VivOutOk`), and seed
(`VivSeedOk`) invariants of the backward implication-graph BFS in `kissat_vivify_deduce`, their
step lemmas, the entailment theorem `ded_phase2_sound`, and subsumption-witness helpers.
All predicates are stated over the *entry* state `(h, vs)` (trail, levels, reasons, values, and
arena literals are invariant across `deduce` modulo `VivArenaGluePres`).

Zero `Src.*` / `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify

/-! ## 1. `BitVec` & List Helpers -/

public theorem ded_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := litVar_litNeg l

public theorem ded_bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem ded_bv32_xor1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  rw [ded_bv32_xor1_toNat]
  have h1 := ded_xor1_div2 x.toNat
  omega

public theorem ded_bv32_xor1_div2 (x : BitVec 32) : (x ^^^ 1#32).toNat / 2 = x.toNat / 2 := by
  rw [ded_bv32_xor1_toNat]; exact litVar_litNeg x.toNat

public theorem ded_bv32_lshr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  have h1 : x >>> 1#32 = x >>> (1 : Nat) := rfl
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem ded_bv32_setWidth64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem ded_bv8_zext32_eq0_iff : ∀ x : BitVec 8, x.setWidth 32 = 0#32 ↔ x = 0#8 := by
  decide

public theorem ded_mem_map_take_iff {xs : List (BitVec 32)} {n x : Nat} (hn : n ≤ xs.length) :
    x ∈ (xs.take n).map BitVec.toNat ↔ ∃ i < n, (xs[i]?.getD 0#32).toNat = x := by
  rw [List.mem_map]; constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hlt : i < n := by rw [List.length_take] at hi; omega
    exact ⟨i, hlt, by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  · rintro ⟨i, hi, heq⟩
    refine ⟨xs[i]'(by omega), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
    · rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at heq

public theorem ded_nodup_map_inj_on {α β : Type} {f : α → β} :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => .nil
  | a :: l, hnd, hinj => by
    have ⟨han, hndl⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      ded_nodup_map_inj_on l hndl fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact han ((hinj b (by simp [hb]) a (by simp) hfb) ▸ hb)

public theorem ded_nodup_lt_length_le :
    ∀ (l : List Nat) (n : Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | [], _, _, _ => Nat.zero_le _
  | a :: _, 0, _, h => absurd (h a (by simp)) (by omega)
  | a :: l, n + 1, hnd, h => by
    have ha := h a (by simp)
    have ⟨han, hndl⟩ := List.nodup_cons.mp hnd
    by_cases htop : a = n
    · have hl := ded_nodup_lt_length_le l n hndl fun x hx => by
        have := h x (by simp [hx]); have : x ≠ a := fun e => han (e ▸ hx); omega
      simp [hl]
    · let l' := l.map fun x => if x = n then a else x
      have hnd' : l'.Nodup := by
        refine ded_nodup_map_inj_on l hndl fun x hx y hy heq => ?_
        by_cases hxn : x = n <;> by_cases hyn : y = n <;>
          simp only [hxn, hyn, ↓reduceIte] at heq
        · rw [hxn, hyn]
        · exact absurd (heq ▸ hy) han
        · exact absurd (heq.symm ▸ hx) han
        · exact heq
      have hlt' : ∀ y ∈ l', y < n := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        by_cases hxn : x = n
        · simp only [hxn, ↓reduceIte]; omega
        · simp only [hxn, ↓reduceIte]; have := h x (by simp [hx]); omega
      have hl' := ded_nodup_lt_length_le l' n hnd' hlt'
      simp only [l', List.length_map] at hl'
      simp only [List.length_cons]; omega

public theorem ded_queue_missing_lt {n m x : Nat} {xs : List (BitVec 32)}
    (hm : m ≤ xs.length) (hlt : ∀ i < m, (xs[i]?.getD 0#32).toNat < n)
    (hnd : ((xs.take m).map BitVec.toNat).Nodup) (hx : x < n)
    (hmiss : ∀ i < m, (xs[i]?.getD 0#32).toNat ≠ x) : m < n := by
  refine inj_lt_of_missing (fun i => (xs[i]?.getD 0#32).toNat) (fun i j hi hj heq => ?_) hlt
    hx hmiss
  have hlen : ((xs.take m).map BitVec.toNat).length = m := by
    rw [List.length_map, List.length_take]; omega
  have hpw := List.pairwise_iff_getElem.mp hnd
  rw [← hlen] at hi hj
  by_cases hne : i = j
  · exact hne
  · rcases Nat.lt_or_gt_of_ne hne with hlt_ij | hgt_ij
    · exact absurd (by
        simp only [List.getElem_map, List.getElem_take]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
        exact heq) (hpw i j hi hj hlt_ij)
    · exact absurd (by
        simp only [List.getElem_map, List.getElem_take]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
        exact heq.symm) (hpw j i hj hi hgt_ij)

/-! ## 2. Queue Invariant `VivQueueOk` -/

/-- BFS queue `ws1[0 ..< qlen)` of distinct positive-level assigned variables, with `mrk`
marking exactly the queued variables. -/
public structure VivQueueOk (h : FullHdr) (vs : ArrVals) (mrk : List (BitVec 8))
    (ws1 : List (BitVec 32)) (qlen : Nat) : Prop where
  mrk_len : mrk.length = h.max_vars.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  qlen_le : qlen ≤ h.cur_vars.toNat
  cv_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  lt : ∀ i < qlen, (ws1[i]?.getD 0#32).toNat < h.cur_vars.toNat
  nodup : ((ws1.take qlen).map BitVec.toNat).Nodup
  lvl_trl : ∀ i < qlen,
    0 < (vs.level[(ws1[i]?.getD 0#32).toNat]?.getD 0#32).toNat ∧
    ∃ idx < h.trail_end.toNat,
      (vs.trail[idx]?.getD 0#32).toNat / 2 = (ws1[i]?.getD 0#32).toNat
  mrk_iff : ∀ v < h.cur_vars.toNat,
    mrk[v]?.getD 0#8 = 1#8 ↔ v ∈ (ws1.take qlen).map BitVec.toNat
  mrk_dom : ∀ v < h.cur_vars.toNat, mrk[v]?.getD 0#8 = 0#8 ∨ mrk[v]?.getD 0#8 = 1#8
  mrk_hi : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrk[v]?.getD 0#8 = 0#8

public theorem ded_queue_init {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hz : VivMrkZero h.max_vars.toNat mrk)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) :
    VivQueueOk h vs mrk ws1 0 := by
  refine ⟨hmrk_len, hws1_len, Nat.zero_le _, hcv, fun i hi => absurd hi (Nat.not_lt_zero _),
    by simp,
    fun i hi => absurd hi (Nat.not_lt_zero _), fun v hv => ?_, fun v hv => ?_,
    fun v _ hv => hz v hv⟩
  · simp [hz v (by omega)]
  · exact Or.inl (hz v (by omega))

public theorem ded_push_queue_lt {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} {qlen : Nat} (hq : VivQueueOk h vs mrk ws1 qlen)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) {v : Nat} (hv : v < h.cur_vars.toNat)
    (hm0 : mrk[v]?.getD 0#8 = 0#8) : qlen < h.cur_vars.toNat := by
  have hql := hq.qlen_le; have hsl := hq.ws1_len
  have hlen : qlen ≤ ws1.length := by omega
  refine ded_queue_missing_lt hlen hq.lt hq.nodup hv fun i hi heq => ?_
  have h1 := (hq.mrk_iff v hv).mpr ((ded_mem_map_take_iff hlen).mpr ⟨i, hi, heq⟩)
  rw [hm0] at h1; cases h1

public theorem ded_push_queue_step {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} {qlen : Nat} (hq : VivQueueOk h vs mrk ws1 qlen)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) {v : BitVec 32} (hv : v.toNat < h.cur_vars.toNat)
    (hlvl : 0 < (vs.level[v.toNat]?.getD 0#32).toNat) (hm0 : mrk[v.toNat]?.getD 0#8 = 0#8)
    (htrl : ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 = v.toNat) :
    let mrk' := mrk.set v.toNat 1#8
    let ws1' := ws1.set qlen v
    qlen < h.cur_vars.toNat ∧ VivQueueOk h vs mrk' ws1' (qlen + 1) ∧
    (∀ j < qlen, ws1'[j]? = ws1[j]?) ∧
    ∀ x, x ∈ (ws1.take qlen).map BitVec.toNat →
      x ∈ (ws1'.take (qlen + 1)).map BitVec.toNat := by
  have hq_lt : qlen < h.cur_vars.toNat := ded_push_queue_lt hq hcv hv hm0
  have hmrk_len : mrk.length = h.max_vars.toNat := hq.mrk_len
  have hws1_len : ws1.length = 2 * h.max_vars.toNat := hq.ws1_len
  have hv_mrk : v.toNat < mrk.length := by omega
  have hq_ws1 : qlen < ws1.length := by omega
  have hnot : v.toNat ∉ (ws1.take qlen).map BitVec.toNat := fun hmem => by
    have h1 := (hq.mrk_iff v.toNat hv).mpr hmem; rw [hm0] at h1; cases h1
  have htake : (ws1.set qlen v).take (qlen + 1) = ws1.take qlen ++ [v] := by
    refine List.ext_getElem (by simp [List.length_take]; try omega) fun i hi _ => ?_
    simp only [List.length_take, List.length_set] at hi
    rw [List.getElem_take]
    by_cases hlt : i < qlen
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have hieq : i = qlen := by omega
      simp only [hieq]
      rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (by omega : qlen ≤ ws1.length)]
  have hmap : ((ws1.set qlen v).take (qlen + 1)).map BitVec.toNat =
      (ws1.take qlen).map BitVec.toNat ++ [v.toNat] := by rw [htake, List.map_append]; rfl
  refine ⟨hq_lt, ⟨by simp [hmrk_len], by simp [hws1_len], by omega, hq.cv_le, fun i hi => ?_, ?_,
      fun i hi => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu1 hu2 => ?_⟩,
      fun j hj => List.getElem?_set_ne (by omega),
      fun x hx => by rw [hmap]; exact List.mem_append.mpr (Or.inl hx)⟩
  · rcases (by omega : i < qlen ∨ i = qlen) with hi' | rfl
    · rw [List.getElem?_set_ne (by omega)]; exact hq.lt i hi'
    · rw [List.getElem?_set_self hq_ws1, Option.getD_some]; exact hv
  · rw [hmap, List.nodup_append]
    exact ⟨hq.nodup, List.nodup_cons.mpr ⟨by simp, .nil⟩, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun heq => hnot (heq ▸ ha)⟩
  · rcases (by omega : i < qlen ∨ i = qlen) with hi' | rfl
    · rw [List.getElem?_set_ne (by omega)]; exact hq.lvl_trl i hi'
    · rw [List.getElem?_set_self hq_ws1, Option.getD_some]; exact ⟨hlvl, htrl⟩
  · rw [hmap]; simp only [List.mem_append, List.mem_singleton]
    by_cases huv : u = v.toNat
    · subst huv; rw [List.getElem?_set_self hv_mrk, Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm huv), hq.mrk_iff u hu]; simp [huv]
  · by_cases huv : u = v.toNat
    · subst huv; right; rw [List.getElem?_set_self hv_mrk, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm huv)]; exact hq.mrk_dom u hu
  · rw [List.getElem?_set_ne (by omega)]; exact hq.mrk_hi u hu1 hu2

/-! ## 3. Closure, Output & Seed Invariants -/

/-- Every processed queue entry `ws1[k]` (`k < qi`) has its antecedents covered: decisions
contribute their negation to `ws2[0 ..< olen)` (unless `taut`), binary reasons cover the other
literal's variable, and large reasons cover all other literal variables (`level 0` or queued). -/
@[expose] public def VivClosedOk (h : FullHdr) (vs : ArrVals) (implied : BitVec 32)
    (ws1 ws2 : List (BitVec 32)) (qi qlen olen : Nat) (taut : Bool) : Prop :=
  ∀ k < qi, ∀ idx < h.trail_end.toNat,
    (vs.trail[idx]?.getD 0#32).toNat / 2 = (ws1[k]?.getD 0#32).toNat →
      if vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then
        taut = false →
          (vs.trail[idx]?.getD 0#32).toNat ≠ implied.toNat ∧
          ((vs.trail[idx]?.getD 0#32).toNat ^^^ 1) ∈ (ws2.take olen).map BitVec.toNat
      else if
          (vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
          then
        let ov := (vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&&
          0x7FFFFFFF#32).toNat / 2
        (vs.level[ov]?.getD 0#32).toNat = 0 ∨ ov ∈ (ws1.take qlen).map BitVec.toNat
      else
        ∀ q ∈ arenaClauseLits vs.arena
            (vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32).toNat,
          q ≠ (vs.trail[idx]?.getD 0#32).toNat →
          (vs.level[q / 2]?.getD 0#32).toNat = 0 ∨
            q / 2 ∈ (ws1.take qlen).map BitVec.toNat

/-- Learned-clause invariant on `ws2[0 ..< olen)`: in-range, variable-distinct literals over
processed queue variables (plus the leading `implied` literal). -/
@[expose] public def VivOutOk (h : FullHdr) (vs : ArrVals) (implied : BitVec 32)
    (ws1 ws2 : List (BitVec 32)) (qi olen : Nat) (taut : Bool) : Prop :=
  taut = false →
    olen ≤ h.cur_vars.toNat ∧
    (∀ i < olen, (ws2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    (((ws2.take olen).map BitVec.toNat).map (· / 2)).Nodup ∧
    (∀ i < olen,
      let v := (ws2[i]?.getD 0#32).toNat / 2
      (implied ≠ 0xFFFFFFFF#32 ∧ i = 0 ∧ v = implied.toNat / 2) ∨
      v ∈ (ws1.take qi).map BitVec.toNat) ∧
    (implied ≠ 0xFFFFFFFF#32 → 0 < olen ∧ ws2[0]? = some implied) ∧
    (∀ j < qi,
      implied = 0xFFFFFFFF#32 ∨ (ws1[j]?.getD 0#32).toNat ≠ implied.toNat / 2 ∨
      vs.reason[(ws1[j]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)

/-- Seed coverage: the implied literal is in the output, or every literal of the conflict /
falsified clause has a `level 0` or queued variable. -/
@[expose] public def VivSeedOk (h : FullHdr) (vs : ArrVals) (cref implied : BitVec 32)
    (ws1 ws2 : List (BitVec 32)) (qlen olen : Nat) (taut : Bool) : Prop :=
  taut = false →
    if implied ≠ 0xFFFFFFFF#32 then
      implied.toNat ∈ (ws2.take olen).map BitVec.toNat
    else if h.confl_type = 1#64 then
      let a := h.confl_lit0.toNat
      let b := h.confl_lit1.toNat
      ((vs.level[a / 2]?.getD 0#32).toNat = 0 ∨ a / 2 ∈ (ws1.take qlen).map BitVec.toNat) ∧
      ((vs.level[b / 2]?.getD 0#32).toNat = 0 ∨ b / 2 ∈ (ws1.take qlen).map BitVec.toNat)
    else
      let src := if h.confl_type = 2#64 then h.confl_ref.toNat else cref.toNat
      ∀ l ∈ arenaClauseLits vs.arena src,
        (vs.level[l / 2]?.getD 0#32).toNat = 0 ∨ l / 2 ∈ (ws1.take qlen).map BitVec.toNat

public theorem ded_closed_mono_q {h : FullHdr} {vs : ArrVals} {implied : BitVec 32}
    {ws1 ws1' ws2 : List (BitVec 32)} {qi qlen qlen' olen : Nat} {taut : Bool}
    (hc : VivClosedOk h vs implied ws1 ws2 qi qlen olen taut)
    (hqi : qi ≤ qlen) (hql : qlen ≤ qlen') (hl1 : qlen ≤ ws1.length)
    (hql' : qlen' ≤ ws1'.length) (heq : ∀ j < qlen, ws1'[j]? = ws1[j]?) :
    VivClosedOk h vs implied ws1' ws2 qi qlen' olen taut := by
  intro k hk idx hidx htrl
  have hkeq : ws1'[k]? = ws1[k]? := heq k (by omega)
  have hmem : ∀ x, x ∈ (ws1.take qlen).map BitVec.toNat →
      x ∈ (ws1'.take qlen').map BitVec.toNat := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (ded_mem_map_take_iff hl1).mp hx
    exact (ded_mem_map_take_iff hql').mpr ⟨j, by omega, by rw [heq j hj]⟩
  have hc' := hc k hk idx hidx (by rwa [← hkeq])
  rw [hkeq]
  by_cases h1 :
      vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  · rw [ite_eq_left h1] at hc' ⊢; exact hc'
  · rw [ite_eq_right h1] at hc' ⊢
    by_cases h2 :
        (vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left h2] at hc' ⊢; exact hc'.elim Or.inl (fun hm => Or.inr (hmem _ hm))
    · rw [ite_eq_right h2] at hc' ⊢
      intro q hq hqp; exact (hc' q hq hqp).elim Or.inl (fun hm => Or.inr (hmem _ hm))

public theorem ded_out_mono_qi {h : FullHdr} {vs : ArrVals} {implied : BitVec 32}
    {ws1 ws2 : List (BitVec 32)} {qi qlen olen : Nat} {taut : Bool}
    (ho : VivOutOk h vs implied ws1 ws2 qi olen taut)
    (hqi1 : qi + 1 ≤ qlen) (hq_len : qlen ≤ ws1.length)
    (hne : implied = 0xFFFFFFFF#32 ∨ (ws1[qi]?.getD 0#32).toNat ≠ implied.toNat / 2 ∨
      vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    VivOutOk h vs implied ws1 ws2 (qi + 1) olen taut := by
  intro hf; obtain ⟨hle, hlt, hnd, hmem, himp, hnot⟩ := ho hf
  refine ⟨hle, hlt, hnd, fun i hi => ?_, himp, fun j hj => ?_⟩
  · refine (hmem i hi).elim Or.inl fun hm => Or.inr ?_
    obtain ⟨k, hk, heq⟩ := (ded_mem_map_take_iff (by omega)).mp hm
    exact (ded_mem_map_take_iff (by omega)).mpr ⟨k, by omega, heq⟩
  · rcases (by omega : j < qi ∨ j = qi) with hj' | rfl
    · exact hnot j hj'
    · exact hne

public theorem ded_out_mono_qlen {h : FullHdr} {vs : ArrVals} {implied : BitVec 32}
    {ws1 ws1' ws2 : List (BitVec 32)} {qi qlen olen : Nat} {taut : Bool}
    (ho : VivOutOk h vs implied ws1 ws2 qi olen taut) (hqi : qi ≤ qlen)
    (hl1 : qlen ≤ ws1.length) (hl2 : qlen ≤ ws1'.length)
    (heq : ∀ j < qlen, ws1'[j]? = ws1[j]?) :
    VivOutOk h vs implied ws1' ws2 qi olen taut := by
  intro hf; obtain ⟨hle, hlt, hnd, hmem, himp, hnot⟩ := ho hf
  have htake : ws1'.take qi = ws1.take qi := List.ext_getElem
    (by simp [List.length_take]; omega) fun i hi _ => by
      simp only [List.length_take] at hi
      rw [List.getElem_take, List.getElem_take]
      have h := heq i (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
  exact ⟨hle, hlt, hnd, fun i hi => by rw [htake]; exact hmem i hi, himp,
    fun j hj => by rw [heq j (by omega)]; exact hnot j hj⟩

public theorem ded_out_push_lt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)} {ws1 ws2 : List (BitVec 32)}
    {implied : BitVec 32} {qi qlen olen : Nat}
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hq : VivQueueOk h vs mrk ws1 qlen)
    (hqi : qi < qlen) (ho : VivOutOk h vs implied ws1 ws2 qi olen false)
    (himp : implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    {idx : Nat} (hidx : idx < h.trail_end.toNat)
    (htrl : (vs.trail[idx]?.getD 0#32).toNat / 2 = (ws1[qi]?.getD 0#32).toNat)
    (hne_imp : implied ≠ 0xFFFFFFFF#32 → (vs.trail[idx]?.getD 0#32) ≠ implied)
    (hws2 : olen ≤ ws2.length) :
    let v := (ws1[qi]?.getD 0#32).toNat
    olen < h.cur_vars.toNat ∧ v < h.cur_vars.toNat ∧
    (implied ≠ 0xFFFFFFFF#32 → v ≠ implied.toNat / 2) ∧
    v ∉ ((ws2.take olen).map BitVec.toNat).map (· / 2) := by
  intro v
  have hql := hq.qlen_le; have hws1_l := hq.ws1_len; have hcvq := hq.cv_le
  obtain ⟨hle, hlt, hnd, hmem, _, _⟩ := ho rfl
  have hv_lt : v < h.cur_vars.toNat := hq.lt qi hqi
  have hv_ne_imp : implied ≠ 0xFFFFFFFF#32 → v ≠ implied.toNat / 2 := by
    intro hne heq
    obtain ⟨hil, hiv⟩ := himp hne
    have hv_pos : 0 < (vs.level[v]?.getD 0#32).toNat := (hq.lvl_trl qi hqi).1
    obtain ⟨idx0, hidx0, heq0⟩ := hw.vals_pos_on_trail implied.toNat hil hiv (heq ▸ hv_pos)
    have hidx_eq : idx = idx0 := hw.trail_vars_nodup idx idx0 hidx hidx0 (by
      rw [htrl, show (ws1[qi]?.getD 0#32).toNat = v from rfl, heq, ← heq0])
    rw [← hidx_eq] at heq0; exact hne_imp hne (BitVec.eq_of_toNat_eq heq0)
  have hv_not_qi : v ∉ (ws1.take qi).map BitVec.toNat := by
    intro hm
    obtain ⟨j, hj, hj_eq⟩ := (ded_mem_map_take_iff (by omega)).mp hm
    have hql' : ((ws1.take qlen).map BitVec.toNat).length = qlen := by
      rw [List.length_map, List.length_take]; omega
    have hj_lt : j < ((ws1.take qlen).map BitVec.toNat).length := by omega
    have hq_lt : qi < ((ws1.take qlen).map BitVec.toNat).length := by omega
    have hpair := List.pairwise_iff_getElem.mp hq.nodup j qi hj_lt hq_lt hj
    simp only [List.getElem_map, List.getElem_take] at hpair
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hj_eq
    have hqi_eq : v = ws1[qi].toNat := by
      dsimp only [v]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hpair (hj_eq.trans hqi_eq)
  have hv_not : v ∉ ((ws2.take olen).map BitVec.toNat).map (· / 2) := by
    intro hm; obtain ⟨_, hm', hw_eq⟩ := List.mem_map.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi' : i < olen := by rw [List.length_take] at hi; omega
    have hmi := hmem i hi'
    rw [List.getElem_take] at hw_eq
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hmi
    rcases hmi with ⟨hne, _, heq⟩ | hm_qi
    · exact hv_ne_imp hne (by rw [← hw_eq, heq])
    · rw [hw_eq] at hm_qi; exact hv_not_qi hm_qi
  have hnd' : (v :: ((ws2.take olen).map BitVec.toNat).map (· / 2)).Nodup :=
    List.nodup_cons.mpr ⟨hv_not, hnd⟩
  have hlt' : ∀ x ∈ (v :: ((ws2.take olen).map BitVec.toNat).map (· / 2)),
      x < h.cur_vars.toNat := fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hv_lt
    · obtain ⟨_, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hi' : i < olen := by rw [List.length_take] at hi; omega
      have hb_lt := hlt i hi'
      rw [List.getElem_take]
      have hbi : (ws2[i]'(by omega)).toNat = (ws2[i]?.getD 0#32).toNat := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      omega
  have hlen_le := ded_nodup_lt_length_le _ _ hnd' hlt'
  simp only [List.length_cons, List.length_map, List.length_take] at hlen_le
  exact ⟨by omega, hv_lt, hv_ne_imp, hv_not⟩

public theorem ded_out_push_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)} {ws1 ws2 : List (BitVec 32)}
    {implied : BitVec 32} {qi qlen olen : Nat}
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hq : VivQueueOk h vs mrk ws1 qlen)
    (hqi : qi < qlen) (ho : VivOutOk h vs implied ws1 ws2 qi olen false)
    (hc : VivClosedOk h vs implied ws1 ws2 qi qlen olen false)
    (himp : implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    {idx : Nat} (hidx : idx < h.trail_end.toNat)
    (htrl : (vs.trail[idx]?.getD 0#32).toNat / 2 = (ws1[qi]?.getD 0#32).toNat)
    (hrsn : vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hne_imp : implied ≠ 0xFFFFFFFF#32 → (vs.trail[idx]?.getD 0#32) ≠ implied)
    (hws2 : ws2.length = 2 * h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * dimacsBound) :
    let tl := vs.trail[idx]?.getD 0#32
    let ws2' := ws2.set olen (tl ^^^ 1#32)
    olen < h.cur_vars.toNat ∧ olen < ws2.length ∧
    VivOutOk h vs implied ws1 ws2' (qi + 1) (olen + 1) false ∧
    VivClosedOk h vs implied ws1 ws2' (qi + 1) qlen (olen + 1) false ∧
    (∀ j < olen, ws2'[j]? = ws2[j]?) := by
  intro tl ws2'
  have hql := hq.qlen_le; have hws1_l := hq.ws1_len; have hcvq := hq.cv_le
  have hcv_le := hq.qlen_le
  obtain ⟨_, hlt, hnd, hmem, himp_out, hnot_qi⟩ := ho rfl
  obtain ⟨hol_lt, _, hv_ne_imp, hv_not⟩ :=
    ded_out_push_lt hw hq hqi ho himp hidx htrl hne_imp (by omega)
  have hol_ws2 : olen < ws2.length := by
    have : h.cur_vars.toNat ≤ h.max_vars.toNat := by
      have := hq.lt; have := hq.mrk_len; omega
    omega
  have htake2 : ws2'.take (olen + 1) = ws2.take olen ++ [tl ^^^ 1#32] := by
    refine List.ext_getElem (by simp [ws2', List.length_take]; try omega) fun i hi _ => ?_
    simp only [List.length_take, List.length_set, ws2'] at hi
    rw [List.getElem_take]
    by_cases hlt_i : i < olen
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have hieq : i = olen := by omega
      simp only [hieq]
      rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (by omega : olen ≤ ws2.length)]
  have htl_lt : tl.toNat < 2 * h.cur_vars.toNat := hw.trail_lits_lt idx hidx
  have hxor_lt : (tl ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := ded_bv32_xor1_lt htl_lt
  have hdiv_eq : (tl ^^^ 1#32).toNat / 2 = (ws1[qi]?.getD 0#32).toNat := by
    rw [ded_bv32_xor1_div2, ← htrl]
  have hq_ws1 : qi < ws1.length := by omega
  have htake1 : ws1.take (qi + 1) = ws1.take qi ++ [ws1[qi]'hq_ws1] := by
    refine List.ext_getElem (by simp [List.length_take, hws1_l]; try omega) fun i hi _ => ?_
    simp only [List.length_take, hws1_l] at hi
    rw [List.getElem_take]
    by_cases hlt_i : i < qi
    · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have hieq : i = qi := by omega
      simp only [hieq]; rw [List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (by omega : qi ≤ ws1.length)]
  refine ⟨hol_lt, hol_ws2, fun _ => ⟨by omega, fun i hi => ?_, ?_, fun i hi => ?_,
      fun hne => ?_, fun j hj => ?_⟩, fun k hk idx' hidx' htrl' => ?_,
      fun j hj => List.getElem?_set_ne (by omega)⟩
  · rcases (by omega : i < olen ∨ i = olen) with hi' | rfl
    · rw [List.getElem?_set_ne (by omega)]; exact hlt i hi'
    · rw [List.getElem?_set_self hol_ws2, Option.getD_some]; exact hxor_lt
  · rw [htake2, List.map_append, List.map_append, List.nodup_append]
    refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, .nil⟩, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    rw [hdiv_eq]; exact fun heq => hv_not (heq ▸ ha)
  · rcases (by omega : i < olen ∨ i = olen) with hi' | rfl
    · rw [List.getElem?_set_ne (by omega)]
      refine (hmem i hi').elim Or.inl fun hm => Or.inr ?_
      rw [htake1, List.map_append]; exact List.mem_append.mpr (Or.inl hm)
    · right; rw [List.getElem?_set_self hol_ws2, Option.getD_some, hdiv_eq, htake1,
        List.map_append]
      exact List.mem_append.mpr (Or.inr (by simp [List.getElem?_eq_getElem hq_ws1]))
  · obtain ⟨_, hw0⟩ := himp_out hne
    exact ⟨by omega, by dsimp only [ws2']; rw [List.getElem?_set_ne (by omega)]; exact hw0⟩
  · rcases (by omega : j < qi ∨ j = qi) with hj' | rfl
    · exact hnot_qi j hj'
    · by_cases hne : implied = 0xFFFFFFFF#32
      · exact Or.inl hne
      · exact Or.inr (Or.inl (hv_ne_imp hne))
  · have hmem2 : ∀ l, l ∈ (ws2.take olen).map BitVec.toNat →
        l ∈ (ws2'.take (olen + 1)).map BitVec.toNat := fun l hl => by
      rw [htake2, List.map_append]; exact List.mem_append.mpr (Or.inl hl)
    rcases (by omega : k < qi ∨ k = qi) with hk' | rfl
    · have hc' := hc k hk' idx' hidx' htrl'
      by_cases hrsn_k :
          vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · simp only [hrsn_k, ↓reduceIte] at hc' ⊢
        exact fun hf => ⟨(hc' hf).1, hmem2 _ (hc' hf).2⟩
      · simp only [hrsn_k, ↓reduceIte] at hc' ⊢; exact hc'
    · rw [ite_eq_left hrsn]; intro _
      have hidx_eq : idx' = idx := hw.trail_vars_nodup idx' idx hidx' hidx (by rw [htrl', htrl])
      subst hidx_eq
      refine ⟨fun heq => hne_imp ?_ (BitVec.eq_of_toNat_eq heq), ?_⟩
      · intro himp0; simp [himp0] at heq
        have := hw.trail_lits_lt idx' hidx'
        unfold dimacsBound at hmx; omega
      · rw [htake2, List.map_append, ← ded_bv32_xor1_toNat tl]
        simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, or_true]

public theorem ded_closed_step_bin {h : FullHdr} {vs : ArrVals} {implied : BitVec 32}
    {ws1 ws2 : List (BitVec 32)} {qi qlen olen : Nat} {taut : Bool}
    (hc : VivClosedOk h vs implied ws1 ws2 qi qlen olen taut)
    (htrl_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
      (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j)
    {idx0 : Nat} (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = (ws1[qi]?.getD 0#32).toNat)
    (hrsn_ne : vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hbin : (vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32)
    (hcov : (vs.level[(vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&&
        0x7FFFFFFF#32).toNat / 2]?.getD 0#32).toNat = 0 ∨
      (vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2 ∈
        (ws1.take qlen).map BitVec.toNat) :
    VivClosedOk h vs implied ws1 ws2 (qi + 1) qlen olen taut := by
  intro k hk idx hidx htrl
  rcases (by omega : k < qi ∨ k = qi) with hk' | hk_eq
  · exact hc k hk' idx hidx htrl
  · rw [hk_eq] at htrl ⊢
    have := htrl_nodup idx idx0 hidx hidx0 (htrl.trans htrl0.symm)
    subst this; rw [ite_eq_right hrsn_ne, ite_eq_left hbin]; exact hcov

public theorem ded_closed_step_large {h : FullHdr} {vs : ArrVals} {implied : BitVec 32}
    {ws1 ws2 : List (BitVec 32)} {qi qlen olen : Nat} {taut : Bool}
    (hc : VivClosedOk h vs implied ws1 ws2 qi qlen olen taut)
    (htrl_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
      (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j)
    {idx0 : Nat} (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = (ws1[qi]?.getD 0#32).toNat)
    (hrsn_ne : vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlg : (vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32)
    (hcov : ∀ q ∈ arenaClauseLits vs.arena
        (vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32).toNat,
      q / 2 ≠ (ws1[qi]?.getD 0#32).toNat →
      (vs.level[q / 2]?.getD 0#32).toNat = 0 ∨ q / 2 ∈ (ws1.take qlen).map BitVec.toNat)
    (hreason : ∀ q ∈ arenaClauseLits vs.arena
        (vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32).toNat,
      q = (vs.trail[idx0]?.getD 0#32).toNat ∨
      ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < idx0, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1) :
    VivClosedOk h vs implied ws1 ws2 (qi + 1) qlen olen taut := by
  intro k hk idx hidx htrl
  rcases (by omega : k < qi ∨ k = qi) with hk' | hk_eq
  · exact hc k hk' idx hidx htrl
  · rw [hk_eq] at htrl ⊢
    have := htrl_nodup idx idx0 hidx hidx0 (htrl.trans htrl0.symm)
    subst this; rw [ite_eq_right hrsn_ne, ite_eq_right (by simp [hlg])]
    intro q hq hqp
    rcases hreason q hq with hsame | ⟨hl0, _⟩ | ⟨m, hm_lt, hmeq⟩
    · exact absurd hsame hqp
    · exact Or.inl hl0
    · have hq_ne_v : q / 2 ≠ (ws1[qi]?.getD 0#32).toNat := by
        intro heqv; have hmi : m = idx := htrl_nodup m idx (by omega) hidx (by
          rw [hmeq, ded_xor1_div2 q, heqv, ← htrl0])
        omega
      exact hcov q hq hq_ne_v

public theorem ded_closed_taut {h : FullHdr} {vs : ArrVals} {implied : BitVec 32}
    {ws1 ws2 ws2' : List (BitVec 32)} {qi qlen olen olen' : Nat} {taut : Bool}
    (hcb : VivClosedOk h vs implied ws1 ws2 qi qlen olen taut)
    (hrsn : vs.reason[(ws1[qi]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    VivClosedOk h vs implied ws1 ws2' (qi + 1) qlen olen' true := by
  intro k hk idx hidx ht
  rcases (by omega : k < qi ∨ k = qi) with hk' | rfl
  · have hk2 := hcb k hk' idx hidx ht
    by_cases hr : vs.reason[(ws1[k]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · simp only [hr, ↓reduceIte]; intro h1; cases h1
    · simp only [hr, ↓reduceIte] at hk2 ⊢; exact hk2
  · simp only [hrsn, ↓reduceIte]; intro h1; cases h1

public theorem ded_seed_mono_ws2 {h : FullHdr} {vs : ArrVals} {cref implied : BitVec 32}
    {ws1 ws2 ws2' : List (BitVec 32)} {qlen olen olen' : Nat}
    (hsd : VivSeedOk h vs cref implied ws1 ws2 qlen olen false)
    (hle : olen ≤ olen') (hlen : olen ≤ ws2.length) (hlen' : olen' ≤ ws2'.length)
    (hpre : ∀ j < olen, ws2'[j]? = ws2[j]?) :
    VivSeedOk h vs cref implied ws1 ws2' qlen olen' false := by
  intro _; have hs := hsd rfl
  by_cases hi : implied = 0xFFFFFFFF#32
  · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte] at hs ⊢; exact hs
  · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte] at hs ⊢
    obtain ⟨j, hj, hjeq⟩ := (ded_mem_map_take_iff hlen).mp hs
    exact (ded_mem_map_take_iff hlen').mpr ⟨j, by omega, by rw [hpre j hj, hjeq]⟩

public theorem ded_seed_mono_q {h : FullHdr} {vs : ArrVals} {cref implied : BitVec 32}
    {ws1 ws1' ws2 : List (BitVec 32)} {qlen qlen' olen : Nat} {taut : Bool}
    (hsd : VivSeedOk h vs cref implied ws1 ws2 qlen olen taut)
    (hql : qlen ≤ qlen') (hql' : qlen' ≤ ws1'.length) (hl1 : qlen ≤ ws1.length)
    (heq : ∀ j < qlen, ws1'[j]? = ws1[j]?) :
    VivSeedOk h vs cref implied ws1' ws2 qlen' olen taut := by
  intro hf; have hsd' := hsd hf
  have hmem : ∀ x, x ∈ (ws1.take qlen).map BitVec.toNat →
      x ∈ (ws1'.take qlen').map BitVec.toNat := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (ded_mem_map_take_iff hl1).mp hx
    exact (ded_mem_map_take_iff hql').mpr ⟨j, by omega, by rw [heq j hj]⟩
  by_cases himp : implied = 0xFFFFFFFF#32 <;>
    simp only [himp, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hsd' ⊢
  · by_cases hct : h.confl_type = 1#64 <;> simp only [hct, ↓reduceIte] at hsd' ⊢
    · exact ⟨hsd'.1.elim Or.inl (fun hm => Or.inr (hmem _ hm)),
        hsd'.2.elim Or.inl (fun hm => Or.inr (hmem _ hm))⟩
    · exact fun l hl => (hsd' l hl).elim Or.inl (fun hm => Or.inr (hmem _ hm))
  · exact hsd'

/-! ## 4. Mark-Clearing Loop Helpers -/

public theorem ded_clear_mrk_init {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} {qlen : Nat} (hq : VivQueueOk h vs mrk ws1 qlen) :
    ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8 ∨
      ∃ k, 0 ≤ k ∧ k < qlen ∧ (ws1[k]?.getD 0#32).toNat = v := by
  intro v hv
  by_cases hv_cv : v < h.cur_vars.toNat
  · rcases hq.mrk_dom v hv_cv with h0 | h1
    · exact Or.inl h0
    · obtain ⟨k, hk, heq⟩ :=
        (ded_mem_map_take_iff (by
          have := hq.ws1_len; have := hq.qlen_le; have := hq.cv_le; omega)).mp
          ((hq.mrk_iff v hv_cv).mp h1)
      exact Or.inr ⟨k, Nat.zero_le _, hk, heq⟩
  · exact Or.inl (hq.mrk_hi v (by omega) hv)

public theorem ded_clear_mrk_step {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} {qi qlen : Nat}
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_lt : ∀ i < qlen, (ws1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hqi : qi < qlen)
    (hinv : ∀ v < h.max_vars.toNat,
      mrk[v]?.getD 0#8 = 0#8 ∨ ∃ k, qi ≤ k ∧ k < qlen ∧ (ws1[k]?.getD 0#32).toNat = v) :
    let v := (ws1[qi]?.getD 0#32).toNat
    v < mrk.length ∧
    ∀ u < h.max_vars.toNat, (mrk.set v 0#8)[u]?.getD 0#8 = 0#8 ∨
      ∃ k, qi + 1 ≤ k ∧ k < qlen ∧ (ws1[k]?.getD 0#32).toNat = u := by
  intro v; have hv_lt : v < h.max_vars.toNat := by have := hws1_lt qi hqi; omega
  refine ⟨by omega, fun u hu => ?_⟩
  by_cases huv : u = v
  · subst huv; left; rw [List.getElem?_set_self (by omega), Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm huv)]
    refine (hinv u hu).elim Or.inl fun ⟨k, hk1, hk2, hkeq⟩ => Or.inr ?_
    exact ⟨k, by have : k ≠ qi := fun e => huv (e ▸ hkeq).symm; omega, hk2, hkeq⟩

/-! ## 5. Entailment Soundness of the Learned Clause -/

public theorem ded_phase2_sound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)} {ws1 ws2 : List (BitVec 32)}
    {cref implied : BitVec 32} {qlen olen : Nat}
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hq : VivQueueOk h vs mrk ws1 qlen)
    (href_c : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_c : arenaClauseGarb vs.arena cref.toNat = false)
    (hc : VivClosedOk h vs implied ws1 ws2 qlen qlen olen false)
    (hsd : VivSeedOk h vs cref implied ws1 ws2 qlen olen false)
    (himp : implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    (hconfl : implied = 0xFFFFFFFF#32 →
      VivConflictOk F_cur h vs ∨ (h.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8))
    (hsd_imp : implied ≠ 0xFFFFFFFF#32 →
      (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0 ∨
      implied.toNat / 2 ∈ (ws1.take qlen).map BitVec.toNat) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((ws2.take olen).map BitVec.toNat)) := by
  rw [CNF.entails_clause_def]; intro α hsat
  refine Classical.byContradiction fun hunsat => ?_
  have hfalse : ∀ l ∈ (ws2.take olen).map BitVec.toNat, ¬ (cnfClause [l]).Sat α := by
    intro l hl hls; apply hunsat; rw [clause_sat_cnfClause_iff]
    exact ⟨l, hl, (sat_cnfClause_singleton α l).mp hls⟩
  have htrail : ∀ idx, idx < h.trail_end.toNat →
      ((vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 ∨
       (vs.trail[idx]?.getD 0#32).toNat / 2 ∈ (ws1.take qlen).map BitVec.toNat) →
      (cnfClause [(vs.trail[idx]?.getD 0#32).toNat]).Sat α := by
    intro idx; induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hidx hcond
      let p := (vs.trail[idx]?.getD 0#32).toNat
      let v := p / 2
      let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
      rcases hcond with hl0 | hv_mem
      · exact (CNF.entails_clause_def.mp
          (hw.vals_level0_sound _ (hw.trail_lits_lt idx hidx) (hw.trail_vals_true idx hidx) hl0))
          α hsat
      · obtain ⟨k, hk, hk_eq⟩ := (ded_mem_map_take_iff (by
          have := hq.ws1_len; have := hq.qlen_le; have := hq.cv_le
          have := hw.trail_lits_lt idx hidx; omega)).mp hv_mem
        have hc_k := hc k hk idx hidx hk_eq.symm
        rw [hk_eq] at hc_k
        by_cases hrsn0 : rsn = 0xFFFFFFFF#32
        · dsimp only [rsn, v, p] at hrsn0
          rw [ite_eq_left hrsn0] at hc_k
          by_cases hp_sat : (cnfClause [p]).Sat α
          · exact hp_sat
          · exact absurd ((sat_cnfClause_litNeg_iff α p).mpr hp_sat)
              (hfalse _ (hc_k rfl).2)
        · by_cases hbin : (rsn &&& 0x80000000#32) ≠ 0#32
          · dsimp only [rsn, v, p] at hrsn0 hbin
            rw [ite_eq_right hrsn0, ite_eq_left hbin] at hc_k
            have hri := hw.reason_inv idx hidx hrsn0
            rw [ite_eq_left hbin] at hri
            obtain ⟨hot_lt, hent, hcase⟩ := hri
            have hnot_ot : ¬ (cnfClause [(rsn &&& 0x7FFFFFFF#32).toNat]).Sat α := by
              have hsat_ot : (cnfClause [(rsn &&& 0x7FFFFFFF#32).toNat ^^^ 1]).Sat α := by
                rcases hcase with ⟨hl0, hff⟩ | ⟨m, hm_lt, hmeq, _⟩
                · exact (CNF.entails_clause_def.mp (hw.vals_level0_sound _
                    (xor1_lt_two_mul hot_lt) ((hw.vals_neg_iff _ hot_lt).mp hff)
                    (by rw [ded_xor1_div2]; exact hl0))) α hsat
                · have hm_cond :
                      (vs.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 ∨
                      (vs.trail[m]?.getD 0#32).toNat / 2 ∈ (ws1.take qlen).map BitVec.toNat := by
                    rw [hmeq, ded_xor1_div2]; exact hc_k
                  rw [← hmeq]; exact ih m hm_lt (by omega) hm_cond
              rw [← sat_cnfClause_litNeg_iff]; simpa [litNeg] using hsat_ot
            have hcl := (clause_sat_cnfClause_iff α _).mp
              (CNF.entails_clause_def.mp hent α hsat)
            rcases hcl with ⟨l, hl, hls⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact (sat_cnfClause_singleton α _).mpr hls
            · exact absurd ((sat_cnfClause_singleton α _).mpr hls) hnot_ot
          · dsimp only [rsn, v, p] at hrsn0 hbin
            rw [ite_eq_right hrsn0, ite_eq_right hbin] at hc_k
            have hri := hw.reason_inv idx hidx hrsn0
            rw [ite_eq_right hbin] at hri
            obtain ⟨href_r, hng_r, hlits_r⟩ := hri
            have hent_r := hw.arena.entails rsn.toNat href_r hng_r
            obtain ⟨q, hq_mem, hq_sat⟩ :=
              (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent_r α hsat)
            by_cases hqp : q = p
            · subst hqp; exact (sat_cnfClause_singleton α _).mpr hq_sat
            · have hsat_q : (cnfClause [q ^^^ 1]).Sat α := by
                rcases hlits_r q hq_mem with hq' | ⟨hl0, hff⟩ | ⟨m, hm_lt, hmeq, _⟩
                · exact absurd hq' hqp
                · have hq_lt := hw.arena.lits_lt rsn.toNat href_r hng_r q hq_mem
                  exact (CNF.entails_clause_def.mp (hw.vals_level0_sound _
                    (xor1_lt_two_mul hq_lt) ((hw.vals_neg_iff _ hq_lt).mp hff)
                    (by rw [ded_xor1_div2]; exact hl0))) α hsat
                · have hm_cond :
                      (vs.level[(vs.trail[m]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 ∨
                      (vs.trail[m]?.getD 0#32).toNat / 2 ∈
                        (ws1.take qlen).map BitVec.toNat := by
                    rw [hmeq, ded_xor1_div2]; exact hc_k q hq_mem hqp
                  rw [← hmeq]; exact ih m hm_lt (by omega) hm_cond
              exact absurd ((sat_cnfClause_singleton α _).mpr hq_sat)
                ((sat_cnfClause_litNeg_iff α q).mp (by simpa [litNeg] using hsat_q))
  have hfals_lit : ∀ l, l < 2 * h.cur_vars.toNat → vs.values[l]?.getD 0#8 = 0xFF#8 →
      ((vs.level[l / 2]?.getD 0#32).toNat = 0 ∨
        l / 2 ∈ (ws1.take qlen).map BitVec.toNat) → ¬ (cnfClause [l]).Sat α := by
    intro l hlt hval hcov hls
    have h1 := (hw.vals_neg_iff l hlt).mp hval
    have hsat_neg : (cnfClause [l ^^^ 1]).Sat α := by
      by_cases hl0 : (vs.level[l / 2]?.getD 0#32).toNat = 0
      · exact (CNF.entails_clause_def.mp (hw.vals_level0_sound _ (xor1_lt_two_mul hlt) h1
          (by rw [ded_xor1_div2]; exact hl0))) α hsat
      · obtain ⟨idx, hidx, heq⟩ := hw.vals_pos_on_trail _ (xor1_lt_two_mul hlt) h1
          (by rw [ded_xor1_div2]; omega)
        have hs := htrail idx hidx (by rw [heq, ded_xor1_div2]; exact hcov)
        rwa [heq] at hs
    exact (sat_cnfClause_litNeg_iff α l).mp (by simpa [litNeg] using hsat_neg) hls
  by_cases himp0 : implied = 0xFFFFFFFF#32
  · have hsd' := hsd rfl; simp only [himp0, ne_eq, not_true_eq_false, ↓reduceIte] at hsd'
    rcases hconfl himp0 with hok | ⟨hct0, hfal_c⟩
    · rcases hok with ⟨hct1, ha_lt, hb_lt, hent_ab, hva, hvb⟩ |
          ⟨hct2, href_cr, hng_cr, hfal_cr⟩
      · simp only [hct1, ↓reduceIte] at hsd'
        obtain ⟨l, hl, hls⟩ := (clause_sat_cnfClause_iff α _).mp
          (CNF.entails_clause_def.mp hent_ab α hsat)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hfals_lit _ ha_lt hva hsd'.1 ((sat_cnfClause_singleton α _).mpr hls)
        · exact hfals_lit _ hb_lt hvb hsd'.2 ((sat_cnfClause_singleton α _).mpr hls)
      · simp only [hct2, ↓reduceIte] at hsd'
        obtain ⟨l, hl, hls⟩ := (clause_sat_cnfClause_iff α _).mp
          (CNF.entails_clause_def.mp (hw.arena.entails _ href_cr hng_cr) α hsat)
        exact hfals_lit l (hw.arena.lits_lt _ href_cr hng_cr l hl) (hfal_cr l hl)
          (hsd' l hl) ((sat_cnfClause_singleton α _).mpr hls)
    · have hne1 : h.confl_type ≠ 1#64 := by rw [hct0]; decide
      have hne2 : h.confl_type ≠ 2#64 := by rw [hct0]; decide
      simp only [hne1, hne2, ↓reduceIte] at hsd'
      obtain ⟨l, hl, hls⟩ := (clause_sat_cnfClause_iff α _).mp
        (CNF.entails_clause_def.mp (hw.arena.entails _ href_c hng_c) α hsat)
      exact hfals_lit l (hw.arena.lits_lt _ href_c hng_c l hl) (hfal_c l hl)
        (hsd' l hl) ((sat_cnfClause_singleton α _).mpr hls)
  · obtain ⟨hl_lt, hv1⟩ := himp himp0
    have hsat_imp : (cnfClause [implied.toNat]).Sat α := by
      by_cases hl0 : (vs.level[implied.toNat / 2]?.getD 0#32).toNat = 0
      · exact (CNF.entails_clause_def.mp (hw.vals_level0_sound _ hl_lt hv1 hl0)) α hsat
      · obtain ⟨idx, hidx, heq⟩ := hw.vals_pos_on_trail _ hl_lt hv1 (by omega)
        have hs := htrail idx hidx (by rw [heq]; exact hsd_imp himp0)
        rwa [heq] at hs
    have hsd' := hsd rfl; simp only [himp0, ne_eq, not_false_eq_true, ↓reduceIte] at hsd'
    exact hfalse implied.toNat hsd' hsat_imp

/-! ## 6. Subsumption Witness & Reason Helpers -/

public theorem ded_subWitness_of_cover {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lm1 : List (BitVec 8)} {sz : Nat} {sub : List Nat}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause sub))
    (hsub_lm : ∀ l ∈ sub, l < 2 * h.cur_vars.toNat ∧
      (lm1[l]?.getD 0#8 ≠ 0#8 ∨
        (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0)))
    (hfalse_or_rsn : ∀ l ∈ sub,
      vs.values[l]?.getD 0#8 ≠ 1#8 ∨ vs.reason[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlm1_dom : ∀ l < 2 * h.max_vars.toNat, lm1[l]?.getD 0#8 ≠ 0#8 →
      ∃ k < sz, (vs.tmp_lits[k]?.getD 0#32).toNat = l) :
    VivDeduceSubWitness F_cur h vs sz := by
  refine ⟨sub, hent, fun l hl => ?_⟩
  obtain ⟨hl_lt, hcase⟩ := hsub_lm l hl
  exact ⟨hl_lt, hcase.elim
    (fun hmk => Or.inl ⟨hlm1_dom l (by omega) hmk, hfalse_or_rsn l hl⟩) Or.inr⟩

public theorem ded_bin_subWitness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {lm1 : List (BitVec 8)} {sz : Nat} {idx0 : Nat}
    {v_bv ot_bv lit0 : BitVec 32}
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlm1_dom : ∀ l < 2 * h.max_vars.toNat, lm1[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (hidx0 : idx0 < h.trail_end.toNat) (hlit0 : lit0 = vs.trail[idx0]?.getD 0#32)
    (htrl0 : lit0.toNat / 2 = v_bv.toNat)
    (hrsn_ne : vs.reason[v_bv.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hot_eq : ot_bv = vs.reason[v_bv.toNat]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32)
    (hbin : vs.reason[v_bv.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32 ≠ 0#32)
    (hok : ∀ l ∈ [lit0.toNat, ot_bv.toNat], l < 2 * h.cur_vars.toNat ∧
      (lm1[l]?.getD 0#8 ≠ 0#8 ∨
        (vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0))) :
    VivDeduceSubWitness F_cur h vs sz := by
  have hrs := hw.reason_inv idx0 hidx0
  have htr_div : (vs.trail[idx0]?.getD 0#32).toNat / 2 = v_bv.toNat := by
    rw [← hlit0]; exact htrl0
  dsimp only at hrs
  rw [htr_div] at hrs
  have hrs' := hrs hrsn_ne
  rw [ite_eq_left hbin] at hrs'
  obtain ⟨_, hent, hcase⟩ := hrs'
  have hent' : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit0.toNat, ot_bv.toNat]) := by
    simpa only [hlit0, hot_eq] using hent
  refine ⟨[lit0.toNat, ot_bv.toNat], hent', fun l hl => ?_⟩
  obtain ⟨hl_lt, hcase_l⟩ := hok l hl
  refine ⟨hl_lt, ?_⟩
  rcases hcase_l with hmk | hlv0
  · refine Or.inl ⟨hlm1_dom l (by omega) hmk, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · right; rwa [htrl0]
    · left
      rcases hcase with ⟨_, hff⟩ | ⟨m1, hm1_lt, hm1_eq, _⟩
      · rw [← hot_eq] at hff; rw [hff]; decide
      · have hv1 := hw.trail_vals_true m1 (by omega)
        rw [hm1_eq, ← hot_eq] at hv1
        have hvf := (hw.vals_neg_iff ot_bv.toNat hl_lt).mpr hv1
        rw [hvf]; decide
  · exact Or.inr hlv0

public theorem ded_large_rsn_facts {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {idx0 : Nat} {v_bv rsn_bv : BitVec 32}
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = v_bv.toNat)
    (hrsn_eq : vs.reason[v_bv.toNat]?.getD 0xFFFFFFFF#32 = rsn_bv)
    (hrsn_ne : rsn_bv ≠ 0xFFFFFFFF#32) (hnbin : rsn_bv &&& 0x80000000#32 = 0#32) :
    rsn_bv.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaClauseGarb vs.arena rsn_bv.toNat = false ∧
    ∀ q ∈ arenaClauseLits vs.arena rsn_bv.toNat,
      q = (vs.trail[idx0]?.getD 0#32).toNat ∨
      ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < idx0, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs.level[q / 2]?.getD 0#32).toNat ≤
          (vs.level[(vs.trail[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
  have hrs := hw.reason_inv idx0 hidx0
  dsimp only at hrs
  rw [htrl0, hrsn_eq] at hrs
  have hnb : ¬ (rsn_bv &&& 0x80000000#32 ≠ 0#32) := fun h => h hnbin
  have hrs' := hrs hrsn_ne
  rw [ite_eq_right hnb] at hrs'
  refine ⟨hrs'.1, hrs'.2.1, fun q hq => ?_⟩
  rcases hrs'.2.2 q hq with rfl | hl0 | ⟨m, hm1, hm2, hm3⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hl0)
  · exact Or.inr (Or.inr ⟨m, hm1, hm2, by rw [htrl0]; exact hm3⟩)

public theorem ded_bin_other_trl {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {idx0 : Nat} {v_bv rsn_bv : BitVec 32}
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = v_bv.toNat)
    (hrsn_eq : vs.reason[v_bv.toNat]?.getD 0xFFFFFFFF#32 = rsn_bv)
    (hrsn_ne : rsn_bv ≠ 0xFFFFFFFF#32) (hbin : rsn_bv &&& 0x80000000#32 ≠ 0#32) :
    let ot_bv := rsn_bv &&& 0x7FFFFFFF#32
    let ov_bv := ot_bv >>> 1#32
    ov_bv.toNat < h.cur_vars.toNat ∧
    (0 < (vs.level[ov_bv.toNat]?.getD 0#32).toNat →
      ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat / 2 = ov_bv.toNat) := by
  intro ot_bv ov_bv
  have hrs := hw.reason_inv idx0 hidx0
  dsimp only at hrs
  rw [htrl0, hrsn_eq] at hrs
  have hrs' := hrs hrsn_ne
  rw [ite_eq_left hbin] at hrs'
  obtain ⟨hot_lt, _, hcase⟩ := hrs'
  have hov_val : ov_bv.toNat = ot_bv.toNat / 2 := ded_bv32_lshr1_toNat _
  refine ⟨by dsimp only [ot_bv] at hov_val ⊢; rw [hov_val]; omega, fun hpos => ?_⟩
  rcases hcase with ⟨hl0, _⟩ | ⟨m1, hm1_lt, hm1_eq, _⟩
  · dsimp only [ot_bv] at hov_val; rw [hov_val, hl0] at hpos; omega
  · exact ⟨m1, Nat.lt_trans hm1_lt hidx0, by rw [hm1_eq, ded_xor1_div2, hov_val]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
