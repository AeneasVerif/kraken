/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# 1-UIP Loop Semantic Invariants & Transitions (`Proofs.Deduce.DeduceLoopHelpers`)

Pure semantic invariants, `DedStateInv` transitions (seed, loop skip/reason, OTFS pigeonhole,
conflict-witness preservation), and `DedFocusMem` `ArrSet` carving helpers for
`kissat_deduce_first_uip_clause` (`0` `public section`, `0` `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure `List`, `BitVec` & `CNF` Helpers -/

public theorem ded_lit_eq_of_div2_eq_falsified {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : DeduceOtfsCoreInvW F0 F_cur h vs) {a b : Nat}
    (ha : a < 2 * h.cur_vars.toNat) (hb : b < 2 * h.cur_vars.toNat)
    (hfa : vs.values[a]?.getD 0#8 = 0xFF#8) (hfb : vs.values[b]?.getD 0#8 = 0xFF#8)
    (hdiv : a / 2 = b / 2) : a = b := by
  have hcases : a = b ∨ a ^^^ 1 = b := by
    have ha_eq := Nat.div_add_mod a 2
    have hb_eq := Nat.div_add_mod b 2
    have hxor_div := nat_xor1_div2 a
    have hxor_eq := Nat.div_add_mod (a ^^^ 1) 2
    have hneq_bit : (a ^^^ 1) % 2 ≠ a % 2 := by
      have htb := Nat.testBit_xor a 1 0
      simp only [Nat.testBit_zero, show (1 : Nat).testBit 0 = true from rfl,
        Bool.bne_true] at htb
      intro heq
      rw [heq] at htb
      cases h : decide (a % 2 = 1) <;> simp [h] at htb
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;> omega
  rcases hcases with rfl | hne
  · rfl
  · have ht := (hw.vals_neg_iff a ha).mp hfa
    rw [hne, hfb] at ht
    cases ht

public theorem ded_clause_entails_of_subset {f : CNF Nat} {c1 c2 : List Nat}
    (h : f.EntailsClause (cnfClause c1)) (hsub : ∀ l ∈ c1, l ∈ c2) :
    f.EntailsClause (cnfClause c2) :=
  entails_of_mem_or_false h fun l hl => Or.inl (hsub l hl)

public theorem ded_clause_entails_strip {f : CNF Nat} {c1 c2 : List Nat}
    (h : f.EntailsClause (cnfClause c1))
    (hstep : ∀ l ∈ c1, l ∈ c2 ∨ f.EntailsClause (cnfClause [l ^^^ 1])) :
    f.EntailsClause (cnfClause c2) := by
  refine entails_of_mem_or_false h fun l hl => ?_
  rcases hstep l hl with hm | hu
  · exact Or.inl hm
  · exact Or.inr (by rw [show Ref.litNeg l = l ^^^ 1 from rfl]; exact hu)

public theorem ded_clause_entails_resolve_step {f : CNF Nat} {p : Nat} {c1 r c2 : List Nat}
    (h1 : f.EntailsClause (cnfClause c1)) (hr : f.EntailsClause (cnfClause r))
    (hc1 : ∀ l ∈ c1, l = p ^^^ 1 ∨ l ∈ c2 ∨ f.EntailsClause (cnfClause [l ^^^ 1]))
    (hr1 : ∀ q ∈ r, q = p ∨ q ∈ c2 ∨ f.EntailsClause (cnfClause [q ^^^ 1])) :
    f.EntailsClause (cnfClause c2) := by
  refine entails_resolve_to (p := p) hr h1 (fun q hq => ?_) (fun l hl => ?_)
  · rcases hr1 q hq with rfl | hm | hu
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (by rw [show Ref.litNeg q = q ^^^ 1 from rfl]; exact hu))
  · rcases hc1 l hl with hp | hm | hu
    · exact Or.inl (by rw [show Ref.litNeg p = p ^^^ 1 from rfl]; exact hp)
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (by rw [show Ref.litNeg l = l ^^^ 1 from rfl]; exact hu))

private theorem ded_filter_length_disjoint_add {α : Type} (p1 p2 : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, ¬ (p1 x = true ∧ p2 x = true)) →
      (xs.filter fun x => p1 x || p2 x).length =
        (xs.filter p1).length + (xs.filter p2).length
  | [], _ => rfl
  | x :: xs, hdisj => by
    have hx := hdisj x List.mem_cons_self
    have ih := ded_filter_length_disjoint_add p1 p2 xs
      fun y hy => hdisj y (List.mem_cons_of_mem _ hy)
    cases h1 : p1 x <;> cases h2 : p2 x <;> simp_all <;> omega

public theorem ded_nodup_map_on {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) (hx : xs.Nodup) :
    (xs.map f).Nodup :=
  List.pairwise_map.mpr
    (hx.imp_of_mem fun {x1 x2} h1 h2 hne heq => hne (hinj x1 h1 x2 h2 heq))

public theorem ded_nodup_length_eq_of_map_bij {α β : Type} (f : α → β)
    {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2)
    (hsurj : ∀ y ∈ ys, ∃ x ∈ xs, f x = y) : xs.length = ys.length := by
  have hmap_nd : (xs.map f).Nodup := ded_nodup_map_on hinj hx
  have hle1 : (xs.map f).length ≤ ys.length :=
    List.Nodup.length_le_of_subset hmap_nd (fun y hy' => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy'; exact hmem x hx')
  have hle2 : ys.length ≤ (xs.map f).length :=
    List.Nodup.length_le_of_subset hy (fun y hy' => by
      obtain ⟨x, hx', rfl⟩ := hsurj y hy'; exact List.mem_map_of_mem hx')
  rw [List.length_map] at hle1 hle2; omega

public theorem ded_nodup_map_filter {α β : Type} {f : α → β} (p : α → Bool) :
    ∀ {lits : List α}, (lits.map f).Nodup → ((lits.filter p).map f).Nodup
  | [], _ => by simp
  | a :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hpa : p a
    · rw [ite_eq_left (by simp [hpa]), List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ded_nodup_map_filter p hnd.2⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      exact hnd.1 (hfb ▸ List.mem_map_of_mem (List.mem_filter.mp hb).1)
    · rw [ite_eq_right (by simp [hpa])]
      exact ded_nodup_map_filter p hnd.2

public theorem ded_nodup_of_map_nodup {α β : Type} {f : α → β} :
    ∀ {lits : List α}, (lits.map f).Nodup → lits.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact List.nodup_cons.mpr
      ⟨fun ha => hnd.1 (List.mem_map_of_mem ha), ded_nodup_of_map_nodup hnd.2⟩

public theorem ded_mem_div2_ne_of_map_nodup {lits : List Nat}
    (hnd : (lits.map (· / 2)).Nodup) {a b : Nat}
    (ha : a ∈ lits) (hb : b ∈ lits) (hne : a ≠ b) : a / 2 ≠ b / 2 := by
  induction lits with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hax <;> rcases List.mem_cons.mp hb with rfl | hbx
    · exact absurd rfl hne
    · intro h; exact hnd.1 (h ▸ List.mem_map_of_mem hbx)
    · intro h; exact hnd.1 (h.symm ▸ List.mem_map_of_mem hax)
    · exact ih hnd.2 hax hbx

public theorem ded_nodup_filter_ne_length (a : Nat) :
    ∀ {l : List Nat}, l.Nodup → a ∈ l →
      l.length = (l.filter fun x => decide (x ≠ a)).length + 1
  | [], _, ha => by simp at ha
  | x :: xs, hnd, ha => by
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa
      have hcongr : xs.filter (fun y => decide (y ≠ x)) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (fun heq => hnd.1 (heq ▸ hy))
      rw [List.filter_cons, ite_eq_right (by simp), hcongr, List.length_cons]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have ih := ded_nodup_filter_ne_length a hnd.2 ha'
      rw [List.filter_cons, ite_eq_left (by simp [hxa]), List.length_cons, List.length_cons, ih]

public theorem ded_filter_length_flip_one {α : Type} (p0 p1 : α → Bool) (m : α) :
    ∀ xs : List α, xs.Nodup → m ∈ xs → p0 m = false → p1 m = true →
      (∀ x ∈ xs, x ≠ m → p1 x = p0 x) →
      (xs.filter p1).length = (xs.filter p0).length + 1
  | [], _, hm, _, _, _ => by simp at hm
  | x :: xs, hnd, hm, hp0, hp1, heq => by
    rw [List.nodup_cons] at hnd
    have htail : ∀ y ∈ xs, y ≠ m → p1 y = p0 y := fun y hy => heq y (List.mem_cons_of_mem _ hy)
    by_cases hxm : x = m
    · subst hxm
      have hsub : xs.filter p1 = xs.filter p0 := List.filter_congr fun y hy =>
        htail y hy (fun h => hnd.1 (h ▸ hy))
      simp [hp0, hp1, hsub]
    · have hm' : m ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hxm)
      have hpx := heq x List.mem_cons_self hxm
      have ih := ded_filter_length_flip_one p0 p1 m xs hnd.2 hm' hp0 hp1 htail
      cases h0x : p0 x <;> simp [hpx, h0x, ih] <;> omega

public theorem ded_bv64_sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  bv_omega

public theorem ded_confl_ref_u32 {r : BitVec 64} (hr : r.toNat < 2 ^ 31) :
    let w := r.setWidth 32
    w.toNat = r.toNat ∧ w ≠ 0xFFFFFFFF#32 ∧ (w &&& pwBinFlag) = 0#32 := by
  intro w
  have hw : w.toNat = r.toNat := bv64_setWidth32_toNat (by omega)
  refine ⟨hw, ?_, (bv32_lt_highbit_iff w).mp (by omega)⟩
  intro heq; have := congrArg BitVec.toNat heq; rw [hw] at this
  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
  omega

/-! ## 2. 1-UIP State Invariants, Header/Lengths Bridges & Static Frame -/

/-- Lower-level literals accumulated in `vs.tmp_lits[1 ..< tl)`. -/
@[expose] public def dedLowerLits (tmp : List (BitVec 32)) (tl : Nat) : List Nat :=
  ((tmp.take tl).drop 1).map BitVec.toNat

/-- Trail indices in `[0 ..< idx)` that are marked in `vs.mark` and at `h.cur_level`. -/
@[expose] public def dedCurTrailIdxs (h : FullHdr) (vs : ArrVals) (idx : Nat) : List Nat :=
  (List.range idx).filter fun j =>
    decide (vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)

/-- Negated current-level trail literals remaining to be resolved. -/
@[expose] public def dedCurLits (h : FullHdr) (vs : ArrVals) (idx : Nat) : List Nat :=
  (dedCurTrailIdxs h vs idx).map fun j => (vs.trail[j]?.getD 0#32).toNat ^^^ 1

/-- Current active resolvent during 1-UIP loop. -/
@[expose] public def dedActiveResolvent (h : FullHdr) (vs : ArrVals) (idx : Nat) : List Nat :=
  dedCurLits h vs idx ++ dedLowerLits vs.tmp_lits h.tmp_len.toNat

/-- Invariant on lower-level literals stored in `vs.tmp_lits[1 ..< h.tmp_len)`. -/
@[expose] public def DedLowerInv (h : FullHdr) (vs : ArrVals) : Prop :=
  (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
    let l := (vs.tmp_lits[j]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8 ∧
      0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
      (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      vs.mark[l / 2]?.getD 0#8 ≠ 0#8) ∧
  (∀ j1 j2, 1 ≤ j1 → j1 < j2 → j2 < h.tmp_len.toNat →
    (vs.tmp_lits[j1]?.getD 0#32).toNat / 2 ≠ (vs.tmp_lits[j2]?.getD 0#32).toNat / 2)

/-- Every marked variable `< cur_vars` has `0 < lvl ≤ cur_level`, and if `< cur_level` appears in
`tmp_lits[1 ..< h.tmp_len)`. -/
@[expose] public def DedMarksCov (h : FullHdr) (vs : ArrVals) : Prop :=
  ∀ v < h.cur_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
    0 < (vs.level[v]?.getD 0#32).toNat ∧ (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
      ((vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat →
        ∃ j, 1 ≤ j ∧ j < h.tmp_len.toNat ∧ (vs.tmp_lits[j]?.getD 0#32).toNat / 2 = v)

/-- Every marked current-level trail position below `lim` lies strictly below `cut`. -/
@[expose] public def DedCurMarksBelow (h : FullHdr) (vs : ArrVals) (lim cut : Nat) : Prop :=
  ∀ j < lim, vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 →
    (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
    j < cut

/-- Header and read-only array fields preserved throughout `kissat_deduce_first_uip_clause`. -/
public structure DedStaticEq (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop where
  hdr : DeduceHdrFrame h0 h
  level : vs.level = vs0.level
  reason : vs.reason = vs0.reason
  trail : vs.trail = vs0.trail
  non_arrs : ∀ a, a ∉ deduceArrs → vs a = vs0 a
  arena_refs : arenaClauseRefs h vs.arena = arenaClauseRefs h0 vs0.arena
  glue_used23 : vs.glue_used[23]? = vs0.glue_used[23]?

public theorem dedStaticEq_refl (h : FullHdr) (vs : ArrVals) : DedStaticEq h h vs vs :=
  ⟨DeduceHdrFrame.refl h, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩

public theorem DedStaticEq.trans {h0 h1 h2 : FullHdr} {vs0 vs1 vs2 : ArrVals}
    (h01 : DedStaticEq h0 h1 vs0 vs1) (h12 : DedStaticEq h1 h2 vs1 vs2) :
    DedStaticEq h0 h2 vs0 vs2 :=
  ⟨h01.hdr.trans h12.hdr, h12.level.trans h01.level, h12.reason.trans h01.reason,
   h12.trail.trans h01.trail, fun a ha => (h12.non_arrs a ha).trans (h01.non_arrs a ha),
   h12.arena_refs.trans h01.arena_refs, h12.glue_used23.trans h01.glue_used23⟩

public theorem DedStaticEq.values {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : vs.values = vs0.values :=
  hs.non_arrs .values (by decide)

public theorem DedStaticEq.cur_vars {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : h.cur_vars = h0.cur_vars :=
  congrArg DeduceStaticHdr.cur_vars hs.hdr.static

public theorem DedStaticEq.cur_level {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : h.cur_level = h0.cur_level :=
  congrArg DeduceStaticHdr.cur_level hs.hdr.static

public theorem DedStaticEq.trail_end {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : h.trail_end = h0.trail_end :=
  congrArg DeduceStaticHdr.trail_end hs.hdr.static

public theorem DedStaticEq.arena_len {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : h.arena_len = h0.arena_len :=
  congrArg DeduceStaticHdr.arena_len hs.hdr.static

public theorem DedStaticEq.dense_mode {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : h.dense_mode = h0.dense_mode :=
  congrArg DeduceStaticHdr.dense_mode hs.hdr.static

public theorem DedStaticEq.inconsistent {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hs : DedStaticEq h0 h vs0 vs) : h.inconsistent = h0.inconsistent :=
  congrArg DeduceStaticHdr.inconsistent hs.hdr.static

/-- Complete loop invariant for 1-UIP conflict analysis (with optional OTFS cut shrink). -/
public structure DedStateInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut idx : Nat)
    (hp : BitVec 64) (h0 h : FullHdr) (ext0 ext : List (BitVec 64))
    (vs0 vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  ext_rel : M6ExtW2aRel ext0 ext
  len : DeduceLengthsOk h vs
  hw : DeduceCutCoreInvW F0 F_cur cut h vs
  cov : AnaMarksCov h vs.mark vs.work_stk1
  stat : DedStaticEq h0 h vs0 vs
  tl_ge : 1 ≤ h.tmp_len.toNat
  tl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat
  tc_eq : h.tmp_cnt.toNat = (dedCurTrailIdxs h vs idx).length
  low : DedLowerInv h vs
  mcov : DedMarksCov h vs
  cmcut : DedCurMarksBelow h vs idx cut
  ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (dedActiveResolvent h vs idx))
  res_eq : h.res_sz = BitVec.ofNat 64 ((h.tmp_len.toNat - 1) + h.tmp_cnt.toNat)
  lp : SparseWatchLargePairs0 h vs

public theorem ded_sparseWatchLargePairs0_of_lits {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 cut2 : Nat} {h1 h2 : FullHdr} {vs1 vs2 : ArrVals}
    (hlp1 : SparseWatchLargePairs0 h1 vs1)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut1 h1 vs1) (hw2 : DeduceCutCoreInvW F0 F_cur cut2 h2 vs2)
    (hlen1 : h1.arena_len.toNat ≤ vs1.arena.length) (hlen2 : h2.arena_len.toNat ≤ vs2.arena.length)
    (hcv : h2.cur_vars = h1.cur_vars) (hdm : h2.dense_mode = h1.dense_mode)
    (hwv : vs2.watch_vec = vs1.watch_vec) (hwst : vs2.watch_stk = vs1.watch_stk)
    (hrefs : arenaClauseRefs h2 vs2.arena = arenaClauseRefs h1 vs1.arena)
    (hcl : ∀ r ∈ arenaClauseRefs h1 vs1.arena, arenaClauseGarb vs2.arena r = false →
      arenaClauseGarb vs1.arena r = false ∧
      arenaClauseLits vs2.arena r = arenaClauseLits vs1.arena r) :
    SparseWatchLargePairs0 h2 vs2 := by
  intro hdm2 l hl
  have hp1 := hlp1 (hdm ▸ hdm2) l (hcv ▸ hl)
  rw [hwv, hwst]
  refine ⟨hp1.1, fun pr hmem => ?_⟩
  have hpr := hp1.2 pr hmem
  have hr1 : pr.2.toNat ∈ arenaClauseRefs h1 vs1.arena := hpr.2.1
  refine ⟨hcv ▸ hpr.1, hrefs ▸ hr1, fun _ hng2 => ?_⟩
  obtain ⟨hng1, hlits_eq⟩ := hcl pr.2.toNat hr1 hng2
  have hwf1 := hw1.arena.refs_wf pr.2.toNat hr1
  have hwf2 := hw2.arena.refs_wf pr.2.toNat (hrefs ▸ hr1)
  have hbd1 : pr.2.toNat + 3 + arenaClauseSize vs1.arena pr.2.toNat ≤ vs1.arena.length := by
    have := hwf1.2.2.1; omega
  have hbd2 : pr.2.toNat + 3 + arenaClauseSize vs2.arena pr.2.toNat ≤ vs2.arena.length := by
    have := hwf2.2.2.1; omega
  have hslot : ∀ j, j < 2 →
      (vs2.arena[pr.2.toNat + 3 + j]?.getD 0#32).toNat =
      (vs1.arena[pr.2.toNat + 3 + j]?.getD 0#32).toNat := fun j hj => by
    have hj1 : j < arenaClauseSize vs1.arena pr.2.toNat := by have := hwf1.2.1; omega
    have hj2 : j < arenaClauseSize vs2.arena pr.2.toNat := by have := hwf2.2.1; omega
    have hg := congrArg (·[j]?) hlits_eq
    rw [List.getElem?_eq_getElem (by rw [arenaClauseLits_length hbd2]; exact hj2),
      arenaClauseLits_getElem hbd2 hj2,
      List.getElem?_eq_getElem (by rw [arenaClauseLits_length hbd1]; exact hj1),
      arenaClauseLits_getElem hbd1 hj1] at hg
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact Option.some.inj hg
  have h3 := hslot 0 (by omega)
  have h4 := hslot 1 (by omega)
  change (vs2.arena[pr.2.toNat + 3]?.getD 0#32).toNat =
      (vs1.arena[pr.2.toNat + 3]?.getD 0#32).toNat at h3
  change (vs2.arena[pr.2.toNat + 4]?.getD 0#32).toNat =
      (vs1.arena[pr.2.toNat + 4]?.getD 0#32).toNat at h4
  rcases hpr.2.2 rfl hng1 with hs | hs
  · exact Or.inl (h3.trans hs)
  · exact Or.inr (h4.trans hs)

public theorem ded_cutCoreInvW_congr {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) (hoom : h'.oom = h.oom := by rfl) :
    DeduceCutCoreInvW F0 F_cur cut h' vs' := by
  have hw_hdr := deduceCutCoreInvW_with_hdr hw hcv hal hwl hte hcl hdm hinc hoom
  have h1 : DeduceOtfsCoreInvW F0 F_cur h' vs' :=
    { ext_sound := hw_hdr.ext_sound
      inconsistent_sound := hw_hdr.inconsistent_sound
      dense_zero := hw_hdr.dense_zero
      arena := har.symm ▸ hw_hdr.arena
      arena_nodup := har.symm ▸ hw_hdr.arena_nodup
      watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw_hdr.watches
      cur_level_le := hw_hdr.cur_level_le
      trail_lits_lt := htr.symm ▸ hw_hdr.trail_lits_lt
      trail_vars_nodup := htr.symm ▸ hw_hdr.trail_vars_nodup
      vals_domain := hva.symm ▸ hw_hdr.vals_domain
      vals_neg_iff := hva.symm ▸ hw_hdr.vals_neg_iff
      trail_vals_true := hva.symm ▸ htr.symm ▸ hw_hdr.trail_vals_true
      vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hw_hdr.vals_pos_on_trail
      vals_lvl_le := hva.symm ▸ hlv.symm ▸ hw_hdr.vals_lvl_le
      dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw_hdr.dec_earliest
      levels_inhabited := hlv.symm ▸ htr.symm ▸ hw_hdr.levels_inhabited
      vals_level0_sound := hva.symm ▸ hlv.symm ▸ hw_hdr.vals_level0_sound
      trail_pos_inv := htp.symm ▸ htr.symm ▸ hw_hdr.trail_pos_inv
      vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hw_hdr.vals_level0_rsn_none
      frame_trail_lt := hft.symm ▸ hw_hdr.frame_trail_lt
      frame_trail_mono := hft.symm ▸ hw_hdr.frame_trail_mono
      frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hw_hdr.frame_trail_before_lt
      reason_inv_below :=
        hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw_hdr.reason_inv_below
      reason_lit_mem_below :=
        htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw_hdr.reason_lit_mem_below }
  exact ⟨h1, hw_hdr.cut_le,
    hva.symm ▸ htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw_hdr.reason_inv_cut,
    htr.symm ▸ hrs.symm ▸ har.symm ▸ hw_hdr.reason_lit_mem_cut⟩

public theorem ded_arenaVarsNodup_of_pres {h h' : FullHdr} {ar ar' : List (BitVec 32)}
    (hnd : ArenaVarsNodup h ar) (hrefs : arenaClauseRefs h' ar' = arenaClauseRefs h ar)
    (hpres : ∀ r ∈ arenaClauseRefs h ar,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) :
    ArenaVarsNodup h' ar' := by
  intro r hr hng
  have hr0 : r ∈ arenaClauseRefs h ar := hrefs ▸ hr
  obtain ⟨hg, hl⟩ := hpres r hr0
  rw [hl]
  exact hnd r hr0 (by rw [← hg]; exact hng)

public theorem ded_lengthsOk_anaLit {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) {mcl tc tl ant res : BitVec 64}
    {mrk' : List (BitVec 8)} {tmp' ws1' : List (BitVec 32)}
    (htl_le : tl.toNat ≤ h.max_vars.toNat) (hmcl_le : mcl.toNat ≤ h.max_vars.toNat)
    (hmrk : mrk'.length = h.max_vars.toNat) (htmp : tmp'.length = h.max_vars.toNat)
    (hws1 : ws1'.length = 2 * h.max_vars.toNat) :
    DeduceLengthsOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } :=
  { max_vars_lt := hlen.max_vars_lt, arena_cap_lt := hlen.arena_cap_lt
    wcap_lt := hlen.wcap_lt, cur_vars_le := hlen.cur_vars_le
    arena_len_le := hlen.arena_len_le, wlen_le := hlen.wlen_le
    trail_end_le := hlen.trail_end_le
    tmp_len_le := htl_le, min_clr_len_le := hmcl_le
    mark_len := hmrk, level_len := hlen.level_len, reason_len := hlen.reason_len
    trail_len := hlen.trail_len, tmp_lits_len := htmp, work_stk1_len := hws1
    arena_len_arr := hlen.arena_len_arr, frame_trail_len := hlen.frame_trail_len
    min_clr_len_arr := hlen.min_clr_len_arr, flags_len := hlen.flags_len
    watch_vec_len := hlen.watch_vec_len, watch_stk_len := hlen.watch_stk_len
    wsort_len := hlen.wsort_len, glue_used_len := hlen.glue_used_len }

public theorem ded_lengthsOk_analyzeRsn {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) {mcl tc tl ant res : BitVec 64}
    {mrk' : List (BitVec 8)} {tmp' mclr' arena' ws1' : List (BitVec 32)}
    (hok : AnalyzeRsnOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                arena := arena', work_stk1 := ws1' }) :
    DeduceLengthsOk (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                arena := arena', work_stk1 := ws1' } :=
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt
    wcap_lt := hlen.wcap_lt, cur_vars_le := hok.cur_vars_le
    arena_len_le := hok.arena_len_le, wlen_le := hlen.wlen_le
    trail_end_le := hok.trail_end_le
    tmp_len_le := Nat.le_trans hok.tmp_len_le hok.cur_vars_le
    min_clr_len_le := hok.min_clr_len_le
    mark_len := hok.mark_len, level_len := hok.level_len, reason_len := hlen.reason_len
    trail_len := hlen.trail_len, tmp_lits_len := hok.tmp_lits_len
    work_stk1_len := hok.work_stk1_len, arena_len_arr := hok.arena_len_arr
    frame_trail_len := hok.frame_trail_len, min_clr_len_arr := hok.min_clr_len_arr
    flags_len := hlen.flags_len, watch_vec_len := hlen.watch_vec_len
    watch_stk_len := hlen.watch_stk_len, wsort_len := hlen.wsort_len
    glue_used_len := hlen.glue_used_len }

public theorem ded_lengthsOk_otfsBin {h h' : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) (hp : OtfsBinHdrPres h h')
    {flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)}
    (hok : OtfsBinOk h' { vs with flags := flags', arena := arena', watch_vec := wvec',
                                  watch_stk := wstk', wsort := wsort', glue_used := gu' }) :
    DeduceLengthsOk h' { vs with flags := flags', arena := arena', watch_vec := wvec',
                                 watch_stk := wstk', wsort := wsort', glue_used := gu' } :=
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hp.cfg
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt
    wcap_lt := hok.wcap_lt, cur_vars_le := hok.cur_vars_le
    arena_len_le := hok.arena_len_le, wlen_le := hok.wlen_le
    trail_end_le := hok.trail_end_le
    tmp_len_le := by rw [hp.tmp_len, hmv]; exact hlen.tmp_len_le
    min_clr_len_le := by rw [hp.min_clr_len, hmv]; exact hlen.min_clr_len_le
    mark_len := by rw [hmv]; exact hlen.mark_len
    level_len := hok.level_len
    reason_len := by rw [hmv]; exact hlen.reason_len
    trail_len := by rw [hmv]; exact hlen.trail_len
    tmp_lits_len := by rw [hmv]; exact hlen.tmp_lits_len
    work_stk1_len := by rw [hmv]; exact hlen.work_stk1_len
    arena_len_arr := hok.arena_len_arr
    frame_trail_len := by rw [hmv]; exact hlen.frame_trail_len
    min_clr_len_arr := by rw [hmv]; exact hlen.min_clr_len_arr
    flags_len := hok.flags_len
    watch_vec_len := hok.watch_vec_len, watch_stk_len := hok.watch_stk_len
    wsort_len := hok.wsort_len, glue_used_len := hok.glue_used_len }

public theorem ded_lengthsOk_otfsLarge {h h' : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) (hp : OtfsLargeHdrPres h h')
    {flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)}
    (hok : OtfsLargeOk h' { vs with flags := flags', arena := arena', watch_vec := wvec',
                                    watch_stk := wstk', wsort := wsort', glue_used := gu' }) :
    DeduceLengthsOk h' { vs with flags := flags', arena := arena', watch_vec := wvec',
                                   watch_stk := wstk', wsort := wsort', glue_used := gu' } :=
  have hp' := hp.toOtfsBinHdrPres
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hp'.cfg
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt
    wcap_lt := hok.wcap_lt, cur_vars_le := hok.cur_vars_le
    arena_len_le := hok.arena_len_le, wlen_le := hok.wlen_le
    trail_end_le := hok.trail_end_le
    tmp_len_le := by rw [hp'.tmp_len, hmv]; exact hlen.tmp_len_le
    min_clr_len_le := by rw [hp'.min_clr_len, hmv]; exact hlen.min_clr_len_le
    mark_len := by rw [hmv]; exact hlen.mark_len
    level_len := hok.level_len
    reason_len := by rw [hmv]; exact hlen.reason_len
    trail_len := by rw [hmv]; exact hlen.trail_len
    tmp_lits_len := by rw [hmv]; exact hlen.tmp_lits_len
    work_stk1_len := by rw [hmv]; exact hlen.work_stk1_len
    arena_len_arr := hok.arena_len_arr
    frame_trail_len := by rw [hmv]; exact hlen.frame_trail_len
    min_clr_len_arr := by rw [hmv]; exact hlen.min_clr_len_arr
    flags_len := hok.flags_len
    watch_vec_len := hok.watch_vec_len, watch_stk_len := hok.watch_stk_len
    wsort_len := hok.wsort_len, glue_used_len := hok.glue_used_len }

public theorem ded_lengthsOk_otfsSubsume {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) {ag' nr' ni' : BitVec 64} {arena' : List (BitVec 32)}
    (hok : OtfsSubsumeOk (otfsSubsumeHdr h ag' nr' ni') { vs with arena := arena' }) :
    DeduceLengthsOk (otfsSubsumeHdr h ag' nr' ni') { vs with arena := arena' } :=
  { hlen with arena_len_arr := hok.arena_len_arr }

public theorem ded_lengthsOk_clear {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) {mrk' : List (BitVec 8)}
    (hmrk : mrk'.length = h.max_vars.toNat) :
    DeduceLengthsOk (h.set_min_clr_len 0#64) { vs with mark := mrk' } :=
  { hlen with min_clr_len_le := Nat.zero_le _, mark_len := hmrk }

public theorem ded_lengthsOk_with_res {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) (r : BitVec 64) :
    DeduceLengthsOk (h.set_res_sz r) vs :=
  { hlen with }

/-! ## 3. Resolvent Index, Membership, Count & UIP Exit Lemmas -/

public theorem dedLowerLits_one (tmp : List (BitVec 32)) : dedLowerLits tmp 1 = [] := by
  unfold dedLowerLits; cases tmp <;> simp

public theorem dedLowerLits_take_eq {tmp : List (BitVec 32)} {tl : Nat} {uip : BitVec 32}
    (h1 : 1 ≤ tl) (h0 : tmp[0]? = some uip) :
    (tmp.take tl).map BitVec.toNat = uip.toNat :: dedLowerLits tmp tl := by
  cases tmp with
  | nil => simp at h0
  | cons x xs =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
    cases tl with
    | zero => omega
    | succ n => simp [dedLowerLits]

public theorem dedLowerLits_mem_iff {tmp : List (BitVec 32)} {tl : Nat}
    (htl : tl ≤ tmp.length) {l : Nat} :
    l ∈ dedLowerLits tmp tl ↔ ∃ j, 1 ≤ j ∧ j < tl ∧ (tmp[j]?.getD 0#32).toNat = l := by
  unfold dedLowerLits
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop, List.getElem_take] at hget
    have hlt : 1 + i < tl := by
      rw [List.length_drop, List.length_take, Nat.min_eq_left htl] at hi; omega
    refine ⟨1 + i, by omega, hlt, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hget]
  · rintro ⟨j, hj1, hj2, hget⟩
    have hj_len : j < (tmp.take tl).length := by
      rw [List.length_take, Nat.min_eq_left htl]; exact hj2
    refine ⟨tmp[j]'(by omega), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨j - 1, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop, List.getElem_take]; simp [show 1 + (j - 1) = j by omega]
    · rw [← hget, List.getElem?_eq_getElem (by omega), Option.getD_some]

public theorem dedLowerLits_length {tmp : List (BitVec 32)} {tl : Nat}
    (htl : tl ≤ tmp.length) : (dedLowerLits tmp tl).length = tl - 1 := by
  unfold dedLowerLits
  rw [List.length_map, List.length_drop, List.length_take, Nat.min_eq_left htl]

public theorem dedLowerLits_vars_nodup {h : FullHdr} {vs : ArrVals}
    (hlow : DedLowerInv h vs) (htl : h.tmp_len.toNat ≤ vs.tmp_lits.length) :
    ((dedLowerLits vs.tmp_lits h.tmp_len.toNat).map (· / 2)).Nodup := by
  unfold dedLowerLits List.Nodup
  rw [List.map_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlen : (((vs.tmp_lits.take h.tmp_len.toNat).drop 1).map
      ((fun x => x / 2) ∘ BitVec.toNat)).length = h.tmp_len.toNat - 1 := by
    rw [List.length_map, List.length_drop, List.length_take, Nat.min_eq_left htl]
  rw [hlen] at hi hj
  simp only [List.getElem_map, Function.comp_apply, List.getElem_drop, List.getElem_take]
  have hne := hlow.2 (1 + i) (1 + j) (by omega) (by omega) (by omega)
  rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some] at hne

public theorem dedLowerLits_set0 {tmp : List (BitVec 32)} {tl : Nat} (v : BitVec 32)
    (htl : 1 ≤ tl) (hlen : tl ≤ tmp.length) :
    dedLowerLits (tmp.set 0 v) tl = dedLowerLits tmp tl := by
  unfold dedLowerLits
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]
  · intro i h1 _
    have hlt_a : tl ≤ (tmp.set 0 v).length := by rw [List.length_set]; exact hlen
    simp only [List.length_map, List.length_drop, List.length_take, List.length_set,
      Nat.min_eq_left hlen] at h1
    have hi1 : i + 1 < tl := by omega
    have hget_a : ((tmp.set 0 v).take tl)[i + 1]? = tmp[i + 1]? := by
      rw [List.getElem?_take_of_lt hi1, List.getElem?_set_ne (by omega)]
    have hget_b : (tmp.take tl)[i + 1]? = tmp[i + 1]? := List.getElem?_take_of_lt hi1
    simp only [List.getElem_map, List.getElem_drop, Nat.add_comm 1 i]
    have ha := List.getElem?_eq_getElem (l := (tmp.set 0 v).take tl)
      (i := i + 1) (by rw [List.length_take, Nat.min_eq_left hlt_a]; omega)
    have hb := List.getElem?_eq_getElem (l := tmp.take tl)
      (i := i + 1) (by rw [List.length_take, Nat.min_eq_left hlen]; omega)
    rw [hget_a] at ha; rw [hget_b] at hb
    exact congrArg BitVec.toNat (Option.some.inj (ha.symm.trans hb))

public theorem dedLowerInv_set0 {h : FullHdr} {vs : ArrVals} (v : BitVec 32)
    (hlow : DedLowerInv h vs) :
    DedLowerInv h { vs with tmp_lits := vs.tmp_lits.set 0 v } := by
  refine ⟨fun j hj1 hj2 => ?_, fun j1 j2 hj1 hj12 hj2 => ?_⟩
  · have hset : (vs.tmp_lits.set 0 v)[j]? = vs.tmp_lits[j]? := List.getElem?_set_ne (by omega)
    simpa only [hset] using hlow.1 j hj1 hj2
  · have hs1 : (vs.tmp_lits.set 0 v)[j1]? = vs.tmp_lits[j1]? := List.getElem?_set_ne (by omega)
    have hs2 : (vs.tmp_lits.set 0 v)[j2]? = vs.tmp_lits[j2]? := List.getElem?_set_ne (by omega)
    simpa only [hs1, hs2] using hlow.2 j1 j2 hj1 hj12 hj2

public theorem dedTmpTake_uip_nodup {h : FullHdr} {vs : ArrVals} {uip : BitVec 32}
    (h1 : 1 ≤ h.tmp_len.toNat) (htl : h.tmp_len.toNat ≤ vs.tmp_lits.length)
    (h0 : vs.tmp_lits[0]? = some uip) (hlow : DedLowerInv h vs)
    (huip : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat) :
    ((vs.tmp_lits.take h.tmp_len.toNat).map fun x => x.toNat / 2).Nodup := by
  have h0_eq : (vs.tmp_lits.take h.tmp_len.toNat).map (fun x : BitVec 32 => x.toNat / 2) =
      (uip.toNat / 2) :: ((dedLowerLits vs.tmp_lits h.tmp_len.toNat).map (· / 2)) := by
    cases htl_xs : vs.tmp_lits with
    | nil => simp [htl_xs] at h0
    | cons x xs =>
      rw [htl_xs] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
      cases htl_n : h.tmp_len.toNat with
      | zero => omega
      | succ n => simp [dedLowerLits, List.map_map]; rfl
  rw [h0_eq, List.nodup_cons]
  refine ⟨?_, dedLowerLits_vars_nodup hlow htl⟩
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨l, hl, hdiv⟩ := hmem
  obtain ⟨j, hj1, hj2, hj_eq⟩ := (dedLowerLits_mem_iff htl).mp hl
  have hj_lt := (hlow.1 j hj1 hj2).2.2.2.1
  rw [hj_eq, hdiv, huip] at hj_lt; omega

public theorem dedCurTrailIdxs_mem_iff {h : FullHdr} {vs : ArrVals} {idx j : Nat} :
    j ∈ dedCurTrailIdxs h vs idx ↔
      j < idx ∧ vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat := by
  unfold dedCurTrailIdxs
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]

public theorem dedCurTrailIdxs_succ_true {h : FullHdr} {vs : ArrVals} {idx : Nat}
    (hm : vs.mark[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat) :
    dedCurTrailIdxs h vs (idx + 1) = dedCurTrailIdxs h vs idx ++ [idx] := by
  unfold dedCurTrailIdxs
  rw [List.range_succ, List.filter_append, List.filter_cons]
  simp [hm, hl]

public theorem dedCurTrailIdxs_succ_eq_self {h : FullHdr} {vs : ArrVals} {idx : Nat}
    (hnot : ¬ (vs.mark[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)) :
    dedCurTrailIdxs h vs (idx + 1) = dedCurTrailIdxs h vs idx := by
  unfold dedCurTrailIdxs
  rw [List.range_succ, List.filter_append, List.filter_cons]
  simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
    List.append_nil]

public theorem dedCurLits_succ_true {h : FullHdr} {vs : ArrVals} {idx : Nat}
    (hm : vs.mark[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat) :
    dedCurLits h vs (idx + 1) =
      dedCurLits h vs idx ++ [(vs.trail[idx]?.getD 0#32).toNat ^^^ 1] := by
  unfold dedCurLits
  rw [dedCurTrailIdxs_succ_true hm hl, List.map_append, List.map_singleton]

public theorem dedCurTrailIdxs_nil_of_clear {h : FullHdr} {vs : ArrVals} {lim : Nat}
    (hlim : lim ≤ h.trail_end.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htr : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : MrkZero h vs.mark) :
    dedCurTrailIdxs h vs lim = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro idx hmem
  rw [dedCurTrailIdxs_mem_iff] at hmem
  have hlt := htr idx (Nat.lt_of_lt_of_le hmem.1 hlim)
  exact hmem.2.1 (hm0 _ (by omega))

public theorem dedCurTrailIdxs_cut_eq {h : FullHdr} {vs : ArrVals} {cut lim : Nat}
    (hle : cut ≤ lim) (hcm : DedCurMarksBelow h vs lim cut) :
    dedCurTrailIdxs h vs lim = dedCurTrailIdxs h vs cut := by
  induction lim with
  | zero =>
    obtain rfl : cut = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hnot : ¬ (vs.mark[(vs.trail[n]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vs.level[(vs.trail[n]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
            h.cur_level.toNat) :=
        fun ⟨hm, hl⟩ => by have := hcm n (Nat.lt_succ_self n) hm hl; omega
      rw [dedCurTrailIdxs_succ_eq_self hnot]
      exact ih (Nat.le_of_lt_succ hlt) fun j hj hm hl => hcm j (Nat.lt_succ_of_lt hj) hm hl

public theorem dedCurTrailIdxs_vars_nodup {h : FullHdr} {vs : ArrVals} {idx : Nat}
    (hidx : idx ≤ h.trail_end.toNat)
    (hnd : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
      (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j) :
    ((dedCurTrailIdxs h vs idx).map fun j => (vs.trail[j]?.getD 0#32).toNat / 2).Nodup := by
  refine ded_nodup_map_on (fun i hi j hj heq => ?_) (List.Pairwise.filter _ List.nodup_range)
  have hi' := (dedCurTrailIdxs_mem_iff.mp hi).1
  have hj' := (dedCurTrailIdxs_mem_iff.mp hj).1
  exact hnd i j (Nat.lt_of_lt_of_le hi' hidx) (Nat.lt_of_lt_of_le hj' hidx) heq

public theorem dedActiveResolvent_le_cur_vars {h : FullHdr} {vs : ArrVals} {idx : Nat}
    (hidx : idx ≤ h.trail_end.toNat) (_htl1 : 1 ≤ h.tmp_len.toNat)
    (htl_len : h.tmp_len.toNat ≤ vs.tmp_lits.length) (hlow : DedLowerInv h vs)
    (hlit_lt : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hnd : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
      (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 → i = j) :
    (h.tmp_len.toNat - 1) + (dedCurTrailIdxs h vs idx).length ≤ h.cur_vars.toNat := by
  let vsL := (dedLowerLits vs.tmp_lits h.tmp_len.toNat).map (· / 2)
  let vsC := (dedCurTrailIdxs h vs idx).map fun j => (vs.trail[j]?.getD 0#32).toNat / 2
  have hndL : vsL.Nodup := dedLowerLits_vars_nodup hlow htl_len
  have hndC : vsC.Nodup := dedCurTrailIdxs_vars_nodup hidx hnd
  have hdisj : ∀ v ∈ vsL, v ∉ vsC := by
    intro v hvL hvC
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hvL
    obtain ⟨j, hj1, hj2, hjeq⟩ := (dedLowerLits_mem_iff htl_len).mp hl
    obtain ⟨i, hi, hieq⟩ := List.mem_map.mp hvC
    have hci := dedCurTrailIdxs_mem_iff.mp hi
    have hlt := (hlow.1 j hj1 hj2).2.2.2.1
    rw [hjeq, ← hieq, hci.2.2] at hlt; omega
  have hndAll : (vsL ++ vsC).Nodup := List.nodup_append.mpr
    ⟨hndL, hndC, fun v hvL w hvC heq => hdisj v hvL (heq ▸ hvC)⟩
  have hsub : vsL ++ vsC ⊆ List.range h.cur_vars.toNat := by
    intro v hv; rw [List.mem_range]
    rcases List.mem_append.mp hv with hvL | hvC
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hvL
      obtain ⟨j, hj1, hj2, hjeq⟩ := (dedLowerLits_mem_iff htl_len).mp hl
      have hlt := (hlow.1 j hj1 hj2).1; rw [← hjeq]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvC
      have hi1 := (dedCurTrailIdxs_mem_iff.mp hi).1
      have hlt := hlit_lt i (Nat.lt_of_lt_of_le hi1 hidx); omega
  have hle := List.Nodup.length_le_of_subset hndAll hsub
  rw [List.length_append, List.length_map, List.length_map,
    dedLowerLits_length htl_len, List.length_range] at hle
  exact hle

public theorem dedUip_entails {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {idx' : Nat} {p_bv : BitVec 32}
    (hct0 : (dedCurTrailIdxs h vs idx').length = 0)
    (hm : vs.mark[(vs.trail[idx']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl : (vs.level[(vs.trail[idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hp_get : (vs.trail[idx']?.getD 0#32).toNat = p_bv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause (dedActiveResolvent h vs (idx' + 1)))) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((p_bv ^^^ 1#32).toNat :: dedLowerLits vs.tmp_lits h.tmp_len.toNat)) := by
  have hnil : dedCurTrailIdxs h vs idx' = [] := List.eq_nil_of_length_eq_zero hct0
  have hcl : dedCurLits h vs (idx' + 1) = [p_bv.toNat ^^^ 1] := by
    rw [dedCurLits_succ_true hm hl]
    unfold dedCurLits; rw [hnil, hp_get]; rfl
  refine ded_clause_entails_of_subset hent fun l hl => ?_
  unfold dedActiveResolvent at hl
  rw [hcl, List.singleton_append] at hl
  rwa [bv32_xor1_toNat]

public theorem dedStateInv_skip {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx' : Nat} {hp : BitVec 64} {h0 h : FullHdr} {ext0 ext : List (BitVec 64)}
    {vs0 vs : ArrVals} {p_bv : BitVec 32}
    (hs : DedStateInv F0 F_cur cut (idx' + 1) hp h0 h ext0 ext vs0 vs)
    (hp_get : (vs.trail[idx']?.getD 0#32).toNat = p_bv.toNat)
    (hnot : ¬ (vs.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (vs.level[p_bv.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)) :
    DedStateInv F0 F_cur cut idx' hp h0 h ext0 ext vs0 vs := by
  have hnot_tr : ¬ (vs.mark[(vs.trail[idx']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (vs.level[(vs.trail[idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat) := by
    rwa [hp_get]
  have htc : h.tmp_cnt.toNat = (dedCurTrailIdxs h vs idx').length := by
    rw [← dedCurTrailIdxs_succ_eq_self hnot_tr]; exact hs.tc_eq
  have hcm : DedCurMarksBelow h vs idx' cut := fun j hj hm hl =>
    hs.cmcut j (Nat.lt_succ_of_lt hj) hm hl
  have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause (dedActiveResolvent h vs idx')) := by
    have h1 := hs.ent
    unfold dedActiveResolvent dedCurLits at h1 ⊢
    rwa [dedCurTrailIdxs_succ_eq_self hnot_tr] at h1
  exact ⟨hs.m6, hs.ext_rel, hs.len, hs.hw, hs.cov, hs.stat, hs.tl_ge, hs.tl_cv,
    htc, hs.low, hs.mcov, hcm, hent, hs.res_eq, hs.lp⟩

public theorem dedStateInv_otfs_fail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut_cur idx' : Nat} {hp : BitVec 64} {h0 h3 h' : FullHdr}
    {ext0 ext : List (BitVec 64)} {vs0 vs3 vs' : ArrVals}
    (hs3 : DedStateInv F0 F_cur cut_cur idx' hp h0 h3 ext0 ext vs0 vs3)
    (hlen' : DeduceLengthsOk h' vs') (hw' : DeduceCutCoreInvW F0 F_cur idx' h' vs')
    (hlp' : SparseWatchLargePairs0 h' vs')
    (hfrm' : DeduceHdrFrame h3 h') (hlv' : vs'.level = vs3.level) (hrs' : vs'.reason = vs3.reason)
    (htr' : vs'.trail = vs3.trail) (hmrk' : vs'.mark = vs3.mark)
    (htmp' : vs'.tmp_lits = vs3.tmp_lits) (hws1' : vs'.work_stk1 = vs3.work_stk1)
    (htc' : h'.tmp_cnt = h3.tmp_cnt) (htl' : h'.tmp_len = h3.tmp_len)
    (hmcl' : h'.min_clr_len = h3.min_clr_len) (hres' : h'.res_sz = h3.res_sz)
    (hnon' : ∀ a, a ∉ deduceArrs → vs' a = vs3 a)
    (hrefs' : arenaClauseRefs h' vs'.arena = arenaClauseRefs h3 vs3.arena)
    (hgu23' : vs'.glue_used[23]? = vs3.glue_used[23]?) :
    DedStateInv F0 F_cur idx' idx' hp h0 h' ext0 ext vs0 vs' := by
  have hcv' : h'.cur_vars = h3.cur_vars := congrArg DeduceStaticHdr.cur_vars hfrm'.static
  have hcl' : h'.cur_level = h3.cur_level := congrArg DeduceStaticHdr.cur_level hfrm'.static
  have hva' : vs'.values = vs3.values := hnon' .values (by decide)
  have hmv' : h'.max_vars = h3.max_vars := congrArg FullHdrCfg.max_vars hfrm'.cfg
  have hcov' : AnaMarksCov h' vs'.mark vs'.work_stk1 := by
    have hcov3 := hs3.cov; unfold AnaMarksCov at hcov3 ⊢
    rw [hmcl', hcv', hmv', hws1', hmrk']; exact hcov3
  have hstat' : DedStaticEq h0 h' vs0 vs' :=
    hs3.stat.trans ⟨hfrm', hlv', hrs', htr', hnon', hrefs', hgu23'⟩
  have hlow' : DedLowerInv h' vs' := by
    have hl3 := hs3.low; unfold DedLowerInv at hl3 ⊢
    rw [htl', htmp', hcv', hva', hlv', hcl', hmrk']; exact hl3
  have hmcov' : DedMarksCov h' vs' := by
    have hm3 := hs3.mcov; unfold DedMarksCov at hm3 ⊢
    rw [hcv', hmrk', hlv', hcl', htl', htmp']; exact hm3
  have hcm' : DedCurMarksBelow h' vs' idx' idx' := fun _ hj _ _ => hj
  have htc_eq' : h'.tmp_cnt.toNat = (dedCurTrailIdxs h' vs' idx').length := by
    have h3 := hs3.tc_eq; unfold dedCurTrailIdxs at h3 ⊢
    rw [htc', hmrk', htr', hlv', hcl']; exact h3
  have hent' : (cnfOfClauses F_cur).EntailsClause (cnfClause (dedActiveResolvent h' vs' idx')) := by
    have h3 := hs3.ent; unfold dedActiveResolvent dedCurLits dedCurTrailIdxs dedLowerLits at h3 ⊢
    rw [htr', hmrk', hlv', hcl', htmp', htl']; exact h3
  exact ⟨hs3.m6, hs3.ext_rel, hlen', hw', hcov', hstat',
    htl' ▸ hs3.tl_ge, htl' ▸ hcv' ▸ hs3.tl_cv, htc_eq', hlow', hmcov', hcm', hent',
    by rw [hres', htl', htc']; exact hs3.res_eq, hlp'⟩

public theorem dedActiveResolvent_mem_of_pos_lvl {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut lim : Nat} {h : FullHdr} {vs : ArrVals} {l : Nat}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hlow : DedLowerInv h vs) (hmcov : DedMarksCov h vs)
    (htl_len : h.tmp_len.toNat ≤ vs.tmp_lits.length) (hl_lt : l < 2 * h.cur_vars.toNat)
    (hf : vs.values[l]?.getD 0#8 = 0xFF#8) (hm_nz : vs.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (htr : (vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < lim, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1) :
    l ∈ dedActiveResolvent h vs lim := by
  unfold dedActiveResolvent; rw [List.mem_append]
  have hcov := hmcov (l / 2) (by omega) hm_nz
  rcases Nat.lt_or_eq_of_le hcov.2.1 with hlt_lv | heq_lv
  · right
    obtain ⟨j, hj1, hj2, hjeq⟩ := hcov.2.2 hlt_lv
    refine (dedLowerLits_mem_iff htl_len).mpr ⟨j, hj1, hj2, ?_⟩
    have hlj := hlow.1 j hj1 hj2
    exact ded_lit_eq_of_div2_eq_falsified hw.toDeduceOtfsCoreInvW hlj.1 hl_lt hlj.2.1 hf hjeq
  · left
    obtain ⟨m, hm_lim, hmeq⟩ := htr heq_lv
    unfold dedCurLits; rw [List.mem_map]
    refine ⟨m, dedCurTrailIdxs_mem_iff.mpr ⟨hm_lim, ?_, ?_⟩, ?_⟩
    · rwa [hmeq, nat_xor1_div2]
    · rwa [hmeq, nat_xor1_div2]
    · rw [hmeq, nat_xor1_xor1]

public theorem dedMem_activeResolvent_mono {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {mrk' : List (BitVec 8)} {tmp' : List (BitVec 32)}
    {mcl' tc' tl' ant' res' : BitVec 64}
    (hlen : DeduceLengthsOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (htl_len' : tl'.toNat ≤ tmp'.length) (htl_ge : h.tmp_len.toNat ≤ tl'.toNat)
    (htp : ∀ i < h.tmp_len.toNat, tmp'[i]? = vs.tmp_lits[i]?)
    (hmp : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) :
    ∀ {l}, l ∈ dedActiveResolvent h vs h.trail_end.toNat →
      l ∈ dedActiveResolvent (anaLitHdr h mcl' tc' tl' ant' res')
        { vs with mark := mrk', tmp_lits := tmp' } h.trail_end.toNat := by
  intro l hl
  unfold dedActiveResolvent dedCurLits at hl ⊢
  rcases List.mem_append.mp hl with hl_trl | hl_low
  · refine List.mem_append.mpr (Or.inl ?_)
    rcases List.mem_map.mp hl_trl with ⟨j, hj_mem, rfl⟩
    rw [dedCurTrailIdxs_mem_iff] at hj_mem
    refine List.mem_map.mpr ⟨j, ?_, rfl⟩
    rw [dedCurTrailIdxs_mem_iff]
    have hlt := hw.trail_lits_lt j hj_mem.1
    have hmv : (vs.trail[j]?.getD 0#32).toNat / 2 < h.max_vars.toNat := by
      have := hlen.cur_vars_le; omega
    refine ⟨hj_mem.1, ?_, hj_mem.2.2⟩
    dsimp only; rw [hmp _ hmv hj_mem.2.1]; exact hj_mem.2.1
  · refine List.mem_append.mpr (Or.inr ?_)
    have htl_len : h.tmp_len.toNat ≤ vs.tmp_lits.length := by
      rw [hlen.tmp_lits_len]; exact hlen.tmp_len_le
    rw [dedLowerLits_mem_iff htl_len] at hl_low
    have htl' : (anaLitHdr h mcl' tc' tl' ant' res').tmp_len = tl' := rfl
    rw [htl', dedLowerLits_mem_iff htl_len']
    rcases hl_low with ⟨j, hj1, hj2, hxj⟩
    exact ⟨j, hj1, Nat.lt_of_lt_of_le hj2 htl_ge, by rw [htp j hj2, hxj]⟩

/-! ## 4. Seed & Loop-Reason Semantic Transitions -/

private theorem ded_rsn_counts_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut lim extra : Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    {mrk' : List (BitVec 8)} {tmp' : List (BitVec 32)} {tc' tl' : Nat} {res' : BitVec 64}
    {skip_var : BitVec 32} {lits : List Nat}
    (hlen : DeduceLengthsOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (htl_ge : 1 ≤ h.tmp_len.toNat) (htl_ge' : h.tmp_len.toNat ≤ tl')
    (htc_ge : h.tmp_cnt.toNat ≤ tc')
    (htc_eq : h.tmp_cnt.toNat = (dedCurTrailIdxs h vs lim).length)
    (hlim : lim ≤ h.trail_end.toNat)
    (hcnt_spec : tc' - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length)
    (hres_spec : res' = BitVec.ofNat 64 ((h.tmp_len.toNat - 1) + h.tmp_cnt.toNat + extra) +
      BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
        decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length)
    (hnm : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      ∃ l ∈ lits, l / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
        0 < (vs.level[v]?.getD 0#32).toNat ∧
        (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hnt : ∀ j, h.tmp_len.toNat ≤ j → j < tl' → let l := (tmp'[j]?.getD 0#32).toNat
      l ∈ lits ∧ l < 2 * h.cur_vars.toNat ∧ l / 2 ≠ skip_var.toNat ∧
      vs.mark[l / 2]?.getD 0#8 = 0#8 ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
      (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      mrk'[l / 2]?.getD 0#8 ≠ 0#8)
    (hnd_j : ∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl' →
      (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2)
    (hok_lits : ∀ l ∈ lits, l / 2 < h.cur_vars.toNat ∧ (l / 2 ≠ skip_var.toNat →
      (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
      (vs.mark[l / 2]?.getD 0#8 = 0#8 →
        (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
        (0 < (vs.level[l / 2]?.getD 0#32).toNat →
          (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
          ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl' ∧ (tmp'[j]?.getD 0#32).toNat / 2 = l / 2))))
    (hmp : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8)
    (hcur_tr : ∀ l ∈ lits, l / 2 ≠ skip_var.toNat →
      vs.mark[l / 2]?.getD 0#8 = 0#8 →
      (vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ m < lim, (vs.trail[m]?.getD 0#32).toNat / 2 = l / 2)
    (hk' : vs'.trail = vs.trail ∧ vs'.level = vs.level ∧ vs'.mark = mrk' ∧
      h'.cur_level = h.cur_level) :
    tc' = (dedCurTrailIdxs h' vs' lim).length ∧
      res' = BitVec.ofNat 64 ((tl' - 1) + tc' + extra) := by
  have hcv_le := hlen.cur_vars_le
  let xs_lt : List Nat := (List.range (tl' - h.tmp_len.toNat)).map fun i => h.tmp_len.toNat + i
  let p_lt : Nat → Bool := fun w =>
    decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat < h.cur_level.toNat)
  let p_eq : Nat → Bool := fun w =>
    decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)
  let p_all : Nat → Bool := fun w =>
    decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8)
  have hlt_eq : tl' - h.tmp_len.toNat = ((List.range h.cur_vars.toNat).filter p_lt).length := by
    have hbij := ded_nodup_length_eq_of_map_bij (fun j => (tmp'[j]?.getD 0#32).toNat / 2)
      (xs := xs_lt) (ys := (List.range h.cur_vars.toNat).filter p_lt)
      (ded_nodup_map_on (fun a _ b _ heq => by omega) List.nodup_range)
      (List.Pairwise.filter _ List.nodup_range)
      (fun j hj => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        have hi' := List.mem_range.mp hi
        obtain ⟨_, hlt, _, hm0, _, hlv, hmnz⟩ := hnt (h.tmp_len.toNat + i) (by omega) (by omega)
        simp [p_lt, List.mem_filter, List.mem_range,
          show (tmp'[h.tmp_len.toNat + i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat by omega,
          hm0, hlv, hmnz])
      (fun j1 hj1 j2 hj2 heq => by
        obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hj1
        obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp hj2
        have hi1' := List.mem_range.mp hi1; have hi2' := List.mem_range.mp hi2
        rcases Nat.lt_trichotomy i1 i2 with hlt | rfl | hlt
        · exact absurd heq (hnd_j _ _ (by omega) (by omega) (by omega))
        · rfl
        · exact absurd heq.symm (hnd_j _ _ (by omega) (by omega) (by omega)))
      (fun w hw_ => by
        rw [List.mem_filter, List.mem_range] at hw_
        simp only [p_lt, Bool.and_eq_true, decide_eq_true_iff] at hw_
        obtain ⟨hw_cv, ⟨hm0, hmnz⟩, hlv⟩ := hw_
        obtain ⟨l, hl, hdiv, _, hne, hpos, _⟩ := hnm w (by omega) hm0 hmnz
        obtain ⟨j, hj1, hj2, hjeq⟩ :=
          (((hok_lits l hl).2 (by rwa [hdiv])).2 (by rwa [hdiv])).2
            (by rwa [hdiv]) (by rwa [hdiv])
        exact ⟨j, List.mem_map.mpr ⟨j - h.tmp_len.toNat, List.mem_range.mpr (by omega), by omega⟩,
          hjeq.trans hdiv⟩)
    simpa [xs_lt, List.length_map, List.length_range] using hbij
  have hpart : ((List.range h.cur_vars.toNat).filter p_all).length =
      ((List.range h.cur_vars.toNat).filter p_lt).length +
        ((List.range h.cur_vars.toNat).filter p_eq).length := by
    have hcongr : (List.range h.cur_vars.toNat).filter p_all =
        (List.range h.cur_vars.toNat).filter (fun w => p_lt w || p_eq w) := by
      apply List.filter_congr; intro w hw_
      have hw_cv := List.mem_range.mp hw_
      rw [Bool.eq_iff_iff]
      simp only [p_all, p_lt, p_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨hm0, hmnz⟩
        obtain ⟨_, _, _, _, _, _, hle⟩ := hnm w (by omega) hm0 hmnz
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨⟨hm0, hmnz⟩, hlt⟩
        · exact Or.inr ⟨⟨hm0, hmnz⟩, heq⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    rw [hcongr]
    exact ded_filter_length_disjoint_add p_lt p_eq (List.range h.cur_vars.toNat) fun w _ hp_ => by
      simp only [p_lt, p_eq, Bool.and_eq_true, decide_eq_true_iff] at hp_; omega
  have hres_final : res' = BitVec.ofNat 64 ((tl' - 1) + tc' + extra) := by
    rw [hres_spec, hpart, ← hlt_eq, ← hcnt_spec, ← BitVec.ofNat_add]; congr 1; omega
  let newIdxs : List Nat := (dedCurTrailIdxs h { vs with mark := mrk' } lim).filter fun i =>
    decide (vs.mark[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8)
  have hpart_idx : (dedCurTrailIdxs h { vs with mark := mrk' } lim).length =
      (dedCurTrailIdxs h vs lim).length + newIdxs.length := by
    let q0 : Nat → Bool := fun i =>
      decide (vs.mark[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    let q1 : Nat → Bool := fun i =>
      decide (vs.mark[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 ∧
        mrk'[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    have hcongr1 : dedCurTrailIdxs h { vs with mark := mrk' } lim =
        (List.range lim).filter (fun i => q0 i || q1 i) := by
      unfold dedCurTrailIdxs; apply List.filter_congr; intro i hi
      have hi_te : i < h.trail_end.toNat := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hlim
      have hv := hw.trail_lits_lt i hi_te
      rw [Bool.eq_iff_iff]; simp only [q0, q1, Bool.or_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨hmnz, hlev⟩
        by_cases hm0 : vs.mark[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8
        · exact Or.inr ⟨hm0, hmnz, hlev⟩
        · exact Or.inl ⟨hm0, hlev⟩
      · rintro (⟨hm0, hlev⟩ | ⟨_, hmnz, hlev⟩)
        · exact ⟨by rw [hmp _ (by omega) hm0]; exact hm0, hlev⟩
        · exact ⟨hmnz, hlev⟩
    have hcongr2 : newIdxs = (List.range lim).filter q1 := by
      simp only [newIdxs, dedCurTrailIdxs, List.filter_filter]
      apply List.filter_congr; intro i _
      rw [Bool.eq_iff_iff]; simp only [q1, Bool.and_eq_true, decide_eq_true_iff]
    change (dedCurTrailIdxs h { vs with mark := mrk' } lim).length =
      ((List.range lim).filter q0).length + newIdxs.length
    rw [hcongr1, hcongr2]
    exact ded_filter_length_disjoint_add q0 q1 (List.range lim) fun i _ hp_ => by
      simp only [q0, q1, decide_eq_true_iff] at hp_; exact hp_.1.1 hp_.2.1
  have hnew_bij : newIdxs.length = ((List.range h.cur_vars.toNat).filter p_eq).length := by
    refine ded_nodup_length_eq_of_map_bij (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
      (xs := newIdxs) (ys := (List.range h.cur_vars.toNat).filter p_eq)
      (List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range))
      (List.Pairwise.filter _ List.nodup_range)
      (fun i hi => by
        rw [List.mem_filter, decide_eq_true_iff] at hi
        obtain ⟨hi1, hm0⟩ := hi
        obtain ⟨hi_lim, hmnz, hlev⟩ := dedCurTrailIdxs_mem_iff.mp hi1
        have hi_lt := hw.trail_lits_lt i (Nat.lt_of_lt_of_le hi_lim hlim)
        simp [p_eq, List.mem_filter, List.mem_range,
          show (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat by omega, hm0, hmnz, hlev])
      (fun i1 hi1 i2 hi2 heq => by
        rw [List.mem_filter] at hi1 hi2
        have h1 := (dedCurTrailIdxs_mem_iff.mp hi1.1).1
        have h2 := (dedCurTrailIdxs_mem_iff.mp hi2.1).1
        exact hw.trail_vars_nodup i1 i2 (Nat.lt_of_lt_of_le h1 hlim)
          (Nat.lt_of_lt_of_le h2 hlim) heq)
      (fun w hw_mem => by
        rw [List.mem_filter, List.mem_range] at hw_mem
        simp only [p_eq, Bool.and_eq_true, decide_eq_true_iff] at hw_mem
        obtain ⟨hw_cv, ⟨hm0, hmnz⟩, hlev⟩ := hw_mem
        obtain ⟨l, hl, hdiv, _, hne, _, _⟩ := hnm w (by omega) hm0 hmnz
        obtain ⟨m, hm_lim, hm_div⟩ :=
          hcur_tr l hl (by rw [hdiv]; exact hne) (by rw [hdiv]; exact hm0)
            (by rw [hdiv]; exact hlev)
        refine ⟨m, ?_, hm_div.trans hdiv⟩
        rw [List.mem_filter, dedCurTrailIdxs_mem_iff, decide_eq_true_iff]
        exact ⟨⟨hm_lim, by rwa [hm_div, hdiv], by rwa [hm_div, hdiv]⟩, by rwa [hm_div, hdiv]⟩)
  have htc_fin : tc' = (dedCurTrailIdxs h' vs' lim).length := by
    have heq_f : dedCurTrailIdxs h' vs' lim =
        dedCurTrailIdxs h { vs with mark := mrk' } lim := by
      unfold dedCurTrailIdxs; rw [hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2]
    rw [heq_f, hpart_idx, hnew_bij, ← htc_eq, ← hcnt_spec]; omega
  exact ⟨htc_fin, hres_final⟩

public theorem ded_rsn_inv_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut lim extra : Nat} {hp : BitVec 64} {h0 hl h2 : FullHdr}
    {ext0 ext2 : List (BitVec 64)} {vs0 vsl vs2 : ArrVals} {rsn skip_var : BitVec 32}
    (hm6_2 : M6Geom hp ext2) (hext_r2 : M6ExtW2aRel ext0 ext2)
    (hlen_l : DeduceLengthsOk hl vsl) (hw_l : DeduceCutCoreInvW F0 F_cur cut hl vsl)
    (hlp_l : SparseWatchLargePairs0 hl vsl)
    (hstat_l : DedStaticEq h0 hl vs0 vsl) (htl_ge : 1 ≤ hl.tmp_len.toNat)
    (_htl_cv : hl.tmp_len.toNat ≤ hl.cur_vars.toNat)
    (htc_eq : hl.tmp_cnt.toNat = (dedCurTrailIdxs hl vsl lim).length)
    (hlim : lim ≤ hl.trail_end.toNat) (hcut_lim : lim ≤ cut)
    (hlow_l : DedLowerInv hl vsl) (hmcov_l : DedMarksCov hl vsl)
    (hcm_l : DedCurMarksBelow hl vsl lim cut)
    (hres_l : hl.res_sz = BitVec.ofNat 64 ((hl.tmp_len.toNat - 1) + hl.tmp_cnt.toNat + extra))
    (h2_frm : DeduceHdrFrame hl h2) (h2_lv : vs2.level = vsl.level)
    (h2_rs : vs2.reason = vsl.reason) (h2_tr : vs2.trail = vsl.trail)
    (h2_non : ∀ a, a ∉ deduceArrs → vs2 a = vsl a)
    (hwv2 : vs2.watch_vec = vsl.watch_vec) (hwst2 : vs2.watch_stk = vsl.watch_stk)
    (hrefs2 : arenaClauseRefs h2 vs2.arena = arenaClauseRefs hl vsl.arena)
    (hgu23_2 : vs2.glue_used[23]? = vsl.glue_used[23]?)
    (hgarb2 : ∀ r ∈ arenaClauseRefs hl vsl.arena,
      arenaClauseGarb vs2.arena r = arenaClauseGarb vsl.arena r ∧
      arenaClauseLits vs2.arena r = arenaClauseLits vsl.arena r)
    (hlen2 : DeduceLengthsOk h2 vs2) (hw2 : DeduceCutCoreInvW F0 F_cur cut h2 vs2)
    (hcov2 : AnaMarksCov h2 vs2.mark vs2.work_stk1)
    (htl2_ge : hl.tmp_len.toNat ≤ h2.tmp_len.toNat)
    (htl2_cv : h2.tmp_len.toNat ≤ hl.cur_vars.toNat)
    (htc2_ge : hl.tmp_cnt.toNat ≤ h2.tmp_cnt.toNat)
    (hmp : ∀ v < hl.max_vars.toNat, vsl.mark[v]?.getD 0#8 ≠ 0#8 →
      vs2.mark[v]?.getD 0#8 = vsl.mark[v]?.getD 0#8)
    (htp : ∀ k < hl.tmp_len.toNat, vs2.tmp_lits[k]? = vsl.tmp_lits[k]?)
    (hnm : ∀ v < hl.max_vars.toNat, vsl.mark[v]?.getD 0#8 = 0#8 → vs2.mark[v]?.getD 0#8 ≠ 0#8 →
      ∃ l ∈ rsnLits vsl.arena rsn, l / 2 = v ∧ v < hl.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
        0 < (vsl.level[v]?.getD 0#32).toNat ∧
        (vsl.level[v]?.getD 0#32).toNat ≤ hl.cur_level.toNat)
    (hnt : ∀ j, hl.tmp_len.toNat ≤ j → j < h2.tmp_len.toNat →
      let l := (vs2.tmp_lits[j]?.getD 0#32).toNat
      l ∈ rsnLits vsl.arena rsn ∧ l < 2 * hl.cur_vars.toNat ∧ l / 2 ≠ skip_var.toNat ∧
      vsl.mark[l / 2]?.getD 0#8 = 0#8 ∧ 0 < (vsl.level[l / 2]?.getD 0#32).toNat ∧
      (vsl.level[l / 2]?.getD 0#32).toNat < hl.cur_level.toNat ∧
      vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hnd_j : ∀ j1 j2, hl.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < h2.tmp_len.toNat →
      (vs2.tmp_lits[j1]?.getD 0#32).toNat / 2 ≠ (vs2.tmp_lits[j2]?.getD 0#32).toNat / 2)
    (hcnt : h2.tmp_cnt.toNat - hl.tmp_cnt.toNat = ((List.range hl.cur_vars.toNat).filter fun w =>
      decide (vsl.mark[w]?.getD 0#8 = 0#8) && decide (vs2.mark[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vsl.level[w]?.getD 0#32).toNat = hl.cur_level.toNat)).length)
    (hres2 : h2.res_sz = hl.res_sz + BitVec.ofNat 64
      ((List.range hl.cur_vars.toNat).filter fun w =>
        decide (vsl.mark[w]?.getD 0#8 = 0#8) && decide (vs2.mark[w]?.getD 0#8 ≠ 0#8)).length)
    (hok_lits : ∀ l ∈ rsnLits vsl.arena rsn, l / 2 < hl.cur_vars.toNat ∧
      (l / 2 ≠ skip_var.toNat →
        (0 < (vsl.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8) ∧
        (vsl.mark[l / 2]?.getD 0#8 = 0#8 →
          (vsl.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat ∧
          (0 < (vsl.level[l / 2]?.getD 0#32).toNat →
            (vsl.level[l / 2]?.getD 0#32).toNat < hl.cur_level.toNat →
            ∃ j, hl.tmp_len.toNat ≤ j ∧ j < h2.tmp_len.toNat ∧
              (vs2.tmp_lits[j]?.getD 0#32).toNat / 2 = l / 2))))
    (hrsn_fals : ∀ l ∈ rsnLits vsl.arena rsn, l / 2 ≠ skip_var.toNat →
      vsl.values[l]?.getD 0#8 = 0xFF#8)
    (hcur_tr : ∀ l ∈ rsnLits vsl.arena rsn, l / 2 ≠ skip_var.toNat →
      vsl.mark[l / 2]?.getD 0#8 = 0#8 →
      (vsl.level[l / 2]?.getD 0#32).toNat = hl.cur_level.toNat →
      ∃ m < lim, (vsl.trail[m]?.getD 0#32).toNat / 2 = l / 2) :
    M6Geom hp ext2 ∧ M6ExtW2aRel ext0 ext2 ∧
      DeduceLengthsOk h2 vs2 ∧ DeduceCutCoreInvW F0 F_cur cut h2 vs2 ∧
      AnaMarksCov h2 vs2.mark vs2.work_stk1 ∧ DedStaticEq h0 h2 vs0 vs2 ∧
      1 ≤ h2.tmp_len.toNat ∧ h2.tmp_len.toNat ≤ h2.cur_vars.toNat ∧
      h2.tmp_cnt.toNat = (dedCurTrailIdxs h2 vs2 lim).length ∧
      DedLowerInv h2 vs2 ∧ DedMarksCov h2 vs2 ∧ DedCurMarksBelow h2 vs2 lim cut ∧
      h2.res_sz = BitVec.ofNat 64 ((h2.tmp_len.toNat - 1) + h2.tmp_cnt.toNat + extra) ∧
      (∀ l ∈ rsnLits vsl.arena rsn, l / 2 ≠ skip_var.toNat →
        0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8) ∧
      SparseWatchLargePairs0 h2 vs2 := by
  have hmaxv := hlen_l.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv_le := hlen_l.cur_vars_le
  have hcv2 : h2.cur_vars = hl.cur_vars := congrArg DeduceStaticHdr.cur_vars h2_frm.static
  have hcl2 : h2.cur_level = hl.cur_level := congrArg DeduceStaticHdr.cur_level h2_frm.static
  have hte2 : h2.trail_end = hl.trail_end := congrArg DeduceStaticHdr.trail_end h2_frm.static
  have hvals2 : vs2.values = vsl.values := h2_non .values (by decide)
  have hstat2 : DedStaticEq h0 h2 vs0 vs2 :=
    hstat_l.trans ⟨h2_frm, h2_lv, h2_rs, h2_tr, h2_non, hrefs2, hgu23_2⟩
  have htl2_ge1 : 1 ≤ h2.tmp_len.toNat := Nat.le_trans htl_ge htl2_ge
  have hlow2 : DedLowerInv h2 vs2 := by
    unfold DedLowerInv; rw [hcv2, hvals2, h2_lv, hcl2]
    refine ⟨fun j hj1 hj2 => ?_, fun j1 j2 hj1 hj12 hj2 => ?_⟩
    · by_cases hja : j < hl.tmp_len.toNat
      · have hj_t := hlow_l.1 j hj1 hja
        have hltp : vs2.tmp_lits[j]?.getD 0#32 = vsl.tmp_lits[j]?.getD 0#32 := by rw [htp j hja]
        rw [hltp]; refine ⟨hj_t.1, hj_t.2.1, hj_t.2.2.1, hj_t.2.2.2.1, ?_⟩
        rw [hmp _ (by omega) hj_t.2.2.2.2]; exact hj_t.2.2.2.2
      · obtain ⟨hlm, hlt, hne, _, hp_, hlv, hmnz⟩ := hnt j (by omega) hj2
        exact ⟨hlt, hrsn_fals _ hlm hne, hp_, hlv, hmnz⟩
    · by_cases hj2a : j2 < hl.tmp_len.toNat
      · have h1 := htp j1 (by omega); have h2_ := htp j2 hj2a
        have h12 := hlow_l.2 j1 j2 hj1 hj12 hj2a
        rwa [← h1, ← h2_] at h12
      · by_cases hj1a : j1 < hl.tmp_len.toNat
        · have hj1_m := (hlow_l.1 j1 hj1 hj1a).2.2.2.2
          have hj1_p := htp j1 hj1a
          have hj2_nt := hnt j2 (by omega) hj2
          intro heq; rw [hj1_p] at heq; rw [heq] at hj1_m; exact absurd hj2_nt.2.2.2.1 hj1_m
        · exact hnd_j j1 j2 (by omega) hj12 hj2
  have hmcov2 : DedMarksCov h2 vs2 := by
    unfold DedMarksCov; rw [hcv2, h2_lv, hcl2]
    intro v hv hmnz
    by_cases hm0 : vsl.mark[v]?.getD 0#8 = 0#8
    · obtain ⟨l, hl_, hdiv, _, hne, hp_, hle⟩ := hnm v (by omega) hm0 hmnz
      refine ⟨hp_, hle, fun hlt => ?_⟩
      obtain ⟨j, hj1, hj2, hjeq⟩ :=
        (((hok_lits l hl_).2 (by rwa [hdiv])).2 (by rwa [hdiv])).2
          (by rwa [hdiv]) (by rwa [hdiv])
      exact ⟨j, by omega, hj2, hjeq.trans hdiv⟩
    · obtain ⟨hp_, hle, hmem⟩ := hmcov_l v hv hm0
      refine ⟨hp_, hle, fun hlt => ?_⟩
      obtain ⟨j, hj1, hj2, hjeq⟩ := hmem hlt
      exact ⟨j, hj1, Nat.lt_of_lt_of_le hj2 htl2_ge, by rw [htp j hj2, hjeq]⟩
  have hcm2 : DedCurMarksBelow h2 vs2 lim cut := by
    unfold DedCurMarksBelow; rw [h2_tr, h2_lv, hcl2]
    intro j hj hmnz hlev
    have hj_te : j < hl.trail_end.toNat := Nat.lt_of_lt_of_le hj hlim
    by_cases hm0 : vsl.mark[(vsl.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8
    · have hv := hw_l.trail_lits_lt j hj_te
      obtain ⟨l, hl_, hdiv, _, hne, _, _⟩ := hnm _ (by omega) hm0 hmnz
      obtain ⟨m, hm_lim, hm_div⟩ :=
        hcur_tr l hl_ (by rwa [hdiv]) (by rwa [hdiv]) (by rw [hdiv, hlev])
      have hjeq := hw_l.trail_vars_nodup j m hj_te (Nat.lt_of_lt_of_le hm_lim hlim)
        (by rw [hm_div, hdiv])
      omega
    · exact hcm_l j hj hm0 hlev
  have htc_res := ded_rsn_counts_eq hlen_l hw_l htl_ge htl2_ge htc2_ge htc_eq hlim hcnt
    (by simpa only [hres_l] using hres2)
    hnm hnt hnd_j hok_lits hmp hcur_tr ⟨h2_tr, h2_lv, rfl, hcl2⟩
  have hlp2 : SparseWatchLargePairs0 h2 vs2 :=
    ded_sparseWatchLargePairs0_of_lits hlp_l hw_l hw2
      (by have := hlen_l.arena_len_le; have := hlen_l.arena_len_arr; omega)
      (by have := hlen2.arena_len_le; have := hlen2.arena_len_arr; omega)
      hcv2 (congrArg DeduceStaticHdr.dense_mode h2_frm.static)
      hwv2 hwst2 hrefs2
      (fun r hr hng2 => ⟨by rw [← (hgarb2 r hr).1]; exact hng2, (hgarb2 r hr).2⟩)
  refine ⟨hm6_2, hext_r2, hlen2, hw2, hcov2, hstat2, htl2_ge1, by rw [hcv2]; exact htl2_cv,
    htc_res.1, hlow2, hmcov2, hcm2, htc_res.2, fun l hl_ hne hp_ => ?_, hlp2⟩
  rw [h2_lv] at hp_
  exact ((hok_lits l hl_).2 hne).1 hp_

public theorem ded_rsn_lit_resolved_or_falsified {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut lim : Nat} {h2 : FullHdr} {vs2 : ArrVals} {lits : List Nat} {skip_var : BitVec 32}
    (hw2 : DeduceCutCoreInvW F0 F_cur cut h2 vs2)
    (hlow2 : DedLowerInv h2 vs2) (hmcov2 : DedMarksCov h2 vs2)
    (htl_len : h2.tmp_len.toNat ≤ vs2.tmp_lits.length)
    (hlit_lt : ∀ l ∈ lits, l / 2 < h2.cur_vars.toNat)
    (hlit_mem : ∀ l ∈ lits, l / 2 ≠ skip_var.toNat →
      vs2.values[l]?.getD 0#8 = 0xFF#8 ∧
        ((vs2.level[l / 2]?.getD 0#32).toNat = h2.cur_level.toNat →
          ∃ m < lim, (vs2.trail[m]?.getD 0#32).toNat = l ^^^ 1))
    (hall_mrk : ∀ l ∈ lits, l / 2 ≠ skip_var.toNat →
      0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (_hlim : lim ≤ h2.trail_end.toNat) :
    ∀ l ∈ lits, l / 2 ≠ skip_var.toNat →
      l ∈ dedActiveResolvent h2 vs2 lim ∨
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  intro l hl hne
  have hl_div : l / 2 < h2.cur_vars.toNat := hlit_lt l hl
  have hlt : l < 2 * h2.cur_vars.toNat := by omega
  obtain ⟨hf, htr⟩ := hlit_mem l hl hne
  rcases Nat.eq_zero_or_pos (vs2.level[l / 2]?.getD 0#32).toNat with h0 | hpos
  · right
    have ha1 : vs2.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw2.vals_neg_iff l hlt).mp hf
    have hlt1 : l ^^^ 1 < 2 * h2.cur_vars.toNat := by
      have := nat_xor1_div2 l
      have := Nat.div_add_mod (l ^^^ 1) 2
      have := Nat.mod_lt (l ^^^ 1) (by decide : 0 < 2)
      omega
    have hs := hw2.vals_level0_sound (l ^^^ 1) hlt1 ha1 (by rwa [nat_xor1_div2])
    simpa only [nat_xor1_xor1] using hs
  · left
    exact dedActiveResolvent_mem_of_pos_lvl hw2 hlow2 hmcov2 htl_len hlt hf
      (hall_mrk l hl hne hpos) htr

public theorem ded_falsified_clause_nonactive {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h : FullHdr} {vs : ArrVals} (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    {cref : Nat} (hfals : ∀ l ∈ arenaClauseLits vs.arena cref, vs.values[l]?.getD 0#8 = 0xFF#8) :
    ∀ idx < h.trail_end.toNat,
      (idx < cut ∨ (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref := by
  intro idx hidx hc rsn hne hlg heq
  have hp_t := hw.trail_vals_true idx hidx
  have hp_mem : (vs.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs.arena cref := by
    rw [← heq]
    rcases hc with hlt | hlow
    · exact hw.reason_lit_mem_cut idx hlt hne hlg
    · exact hw.reason_lit_mem_below idx hidx hlow hne hlg
  have hp_f := hfals _ hp_mem; rw [hp_t] at hp_f; cases hp_f

public theorem ded_otfs_old_cr_nonactive {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {h0 h_otfs : FullHdr} {vs0 vs_otfs : ArrVals}
    (hs_cut : DeduceCutCoreInvW F0 F_cur cut h0 vs0)
    (hconfl : DeduceConflictOkCut F_cur cut h0 vs0) (hiu_cut : idx_u < cut)
    (hstat : DedStaticEq h0 h_otfs vs0 vs_otfs)
    (hold2 : h0.confl_type = 2#64) :
    h0.confl_ref.toNat ∈ arenaClauseRefs h0 vs0.arena ∧
    (∀ rsn_u : BitVec 32,
      (vs_otfs.trail[idx_u]?.getD 0#32).toNat < 2 * h_otfs.cur_vars.toNat →
      vs_otfs.reason[(vs_otfs.trail[idx_u]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = rsn_u →
      rsn_u ≠ 0xFFFFFFFF#32 → (rsn_u &&& pwBinFlag) = 0#32 →
      rsn_u.toNat ≠ h0.confl_ref.toNat) ∧
    (∀ idx < h_otfs.trail_end.toNat,
      let v := (vs_otfs.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs_otfs.reason[v]?.getD 0xFFFFFFFF#32
      idx < idx_u ∨ (vs_otfs.level[v]?.getD 0#32).toNat < h_otfs.cur_level.toNat →
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ h0.confl_ref.toNat) := by
  have h2 : h0.confl_ref.toNat ∈ arenaClauseRefs h0 vs0.arena ∧
      arenaClauseGarb vs0.arena h0.confl_ref.toNat = false ∧
      ∀ l ∈ arenaClauseLits vs0.arena h0.confl_ref.toNat, vs0.values[l]?.getD 0#8 = 0xFF#8 := by
    rcases hconfl.1 with h1 | h2
    · exact absurd h1.1 (by rw [hold2]; decide)
    · exact h2.2
  have hnon := ded_falsified_clause_nonactive hs_cut (cref := h0.confl_ref.toNat) h2.2.2
  refine ⟨h2.1, fun rsn_u _ hrs_u hne hnb => ?_, fun idx hidx hdisj hne hnb => ?_⟩
  · have hidx_te : idx_u < h0.trail_end.toNat := Nat.lt_of_lt_of_le hiu_cut hs_cut.cut_le
    have hna := hnon idx_u hidx_te (Or.inl hiu_cut)
    rw [hstat.trail, hstat.reason] at hrs_u; rw [hrs_u] at hna; exact hna hne hnb
  · rw [hstat.trail_end] at hidx
    have hdisj' : idx < cut ∨
        (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
          h0.cur_level.toNat := by
      rcases hdisj with h1 | h2'
      · exact Or.inl (Nat.lt_trans h1 hiu_cut)
      · right; rw [hstat.trail, hstat.level, hstat.cur_level] at h2'; exact h2'
    have hna := hnon idx hidx hdisj'
    rw [hstat.trail, hstat.reason]
    exact hna (by rw [← hstat.trail, ← hstat.reason]; exact hne)
      (by rw [← hstat.trail, ← hstat.reason]; exact hnb)

public theorem ded_conflOk_congr {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hconfl : DeduceConflictOkCut F_cur cut h vs)
    (hct : h'.confl_type = h.confl_type) (hcr : h'.confl_ref = h.confl_ref)
    (hc0 : h'.confl_lit0 = h.confl_lit0) (hc1 : h'.confl_lit1 = h.confl_lit1)
    (hcv : h'.cur_vars = h.cur_vars) (hcl : h'.cur_level = h.cur_level)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (htr : vs'.trail = vs.trail)
    (hrefs : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena)
    (hpres : h.confl_type = 2#64 →
      arenaClauseGarb vs'.arena h.confl_ref.toNat = arenaClauseGarb vs.arena h.confl_ref.toNat ∧
      arenaClauseLits vs'.arena h.confl_ref.toNat = arenaClauseLits vs.arena h.confl_ref.toNat) :
    DeduceConflictOkCut F_cur cut h' vs' := by
  obtain ⟨h1 | h2, htail⟩ := hconfl
  · refine ⟨Or.inl ?_, ?_⟩
    · rw [hct, hc0, hc1, hcv, hva]; exact h1
    · rw [ite_eq_left (by rw [hct, h1.1])]
      rw [ite_eq_left (by rw [h1.1])] at htail
      rw [hlv, hc0, hc1, hcl, htr]; exact htail
  · obtain ⟨hg, hlt⟩ := hpres h2.1
    refine ⟨Or.inr ?_, ?_⟩
    · rw [hct, hcr, hrefs, hg, hlt, hva]; exact h2
    · rw [ite_eq_right (by rw [hct, h2.1]; decide)]
      rw [ite_eq_right (by rw [h2.1]; decide)] at htail
      rw [hcr, hlt, hlv, hcl, htr]; exact htail

public theorem ded_conflOk_large_init {F_cur : List (List Nat)} {idx_u : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hct : h.confl_type = 2#64) (hcr : h.confl_ref = cref.setWidth 64)
    (hvals : ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 ∧
      ((vs.level[l / 2]?.getD 0#32).toNat = h.cur_level.toNat →
        ∃ m < idx_u, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1)) :
    DeduceConflictOkCut F_cur idx_u h vs := by
  have hcr_nat : h.confl_ref.toNat = cref.toNat := by
    rw [hcr, bv32_setWidth64_toNat]
  refine ⟨Or.inr ⟨hct, by rw [hcr_nat]; exact hcref, by rw [hcr_nat]; exact hng,
    fun l hl => (hvals l (by rwa [← hcr_nat])).1⟩, ?_⟩
  rw [ite_eq_right (by rw [hct]; decide)]
  intro l hl hlv
  exact (hvals l (by rwa [← hcr_nat])).2 hlv

/-! ## 6. `DedFocusMem` Spatial Footprint & `ArrSet` Carve/Merge Helpers -/

/-- Rest of `deduceArrs` not accessed directly by `kissat_deduce_first_uip_clause`. -/
@[expose] public def dedRestArrs : List ArrayFieldTag :=
  [.work_stk1, .frame_trail, .min_clr, .flags, .watch_vec, .watch_stk, .wsort, .glue_used]

public theorem dedRestArrs_nodup : dedRestArrs.Nodup := by decide

/-- Unpacked spatial footprint for `kissat_deduce_first_uip_clause` with fixed base pointers
`h_ptr` (`h_ptr.CfgEq h`) and directly exposed `mark`, `level`, `reason`, `trail`, `tmp_lits`,
and `arena` arrays. -/
@[expose] public def DedFocusMem (hp : BitVec 64) (h_ptr h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    array (t := i8) h_ptr.mark vs.mark ⋆ array (t := i32) h_ptr.level vs.level ⋆
    array (t := i32) h_ptr.reason vs.reason ⋆ array (t := i32) h_ptr.trail vs.trail ⋆
    array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆ array (t := i32) h_ptr.arena vs.arena ⋆
    ArrSet h_ptr dedRestArrs vs

private theorem dedFocus_perm :
    deduceArrs.Perm
      ([.mark, .level, .reason, .trail, .tmp_lits, .arena] ++ dedRestArrs) := by
  decide

public theorem dedFocusMem_eq_deduceMem {hp : BitVec 64} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hcfg : h_ptr.CfgEq h) :
    DedFocusMem hp h_ptr h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h deduceArrs vs) := by
  have h1 : ArrSet h deduceArrs vs =
      (array (t := i8) h_ptr.mark vs.mark ⋆ array (t := i32) h_ptr.level vs.level ⋆
       array (t := i32) h_ptr.reason vs.reason ⋆ array (t := i32) h_ptr.trail vs.trail ⋆
       array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆ array (t := i32) h_ptr.arena vs.arena ⋆
       ArrSet h_ptr dedRestArrs vs) := by
    rw [← ArrSet.congr_hdr hcfg, ArrSet.perm dedFocus_perm, ArrSet.append]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  funext m; apply propext
  unfold DedFocusMem; rw [h1]; exact ⟨fun hm => sep_ac hm, fun hm => sep_ac hm⟩

public theorem dedFocusMem_carve_sub {hp : BitVec 64} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ deduceArrs) (hnd : sub.Nodup)
    (hcfg : h_ptr.CfgEq h) (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (deduceArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [dedFocusMem_eq_deduceMem hcfg] at hm
  rw [arrSet_carve_sub deduceArrs_nodup hsub hnd] at hm
  exact sep_ac hm

public theorem dedFocusMem_merge_sub {hp : BitVec 64} {h_ptr h h' : FullHdr}
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ deduceArrs) (hnd : sub.Nodup)
    (hcfg : h_ptr.CfgEq h') (hcfg0 : h.CfgEq h')
    (heq : ∀ a ∈ deduceArrs, a ∉ sub → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext' ⋆ ArrSet h (deduceArrs.filter (· ∉ sub)) vs ⋆ R)) m') :
    (DedFocusMem hp h_ptr h' ext' vs' ⋆ R) m' := by
  rw [ArrSet.congr_hdr hcfg0, ← arrSet_congr_filter (vs := vs) (vs' := vs') heq] at hm'
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      (ArrSet h' sub vs' ⋆ ArrSet h' (deduceArrs.filter (· ∉ sub)) vs') ⋆ R) m' :=
    sep_ac hm'
  rw [ArrSet.merge sub hsub deduceArrs_nodup hnd, ← dedFocusMem_eq_deduceMem hcfg] at hm''
  exact hm''

public theorem dedFocusMem_carve_ext_sub {hp : BitVec 64} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ deduceArrs) (hnd : sub.Nodup)
    (hcfg : h_ptr.CfgEq h) (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs ⋆
      (ArrSet h (deduceArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [dedFocusMem_eq_deduceMem hcfg] at hm
  rw [arrSet_carve_sub deduceArrs_nodup hsub hnd] at hm
  exact sep_ac hm

public theorem dedFocusMem_merge_ext_sub {hp : BitVec 64} {h_ptr h h' : FullHdr}
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ deduceArrs) (hnd : sub.Nodup)
    (hcfg : h_ptr.CfgEq h') (hcfg0 : h.CfgEq h')
    (heq : ∀ a ∈ deduceArrs, a ∉ sub → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (deduceArrs.filter (· ∉ sub)) vs ⋆ R)) m') :
    (DedFocusMem hp h_ptr h' ext' vs' ⋆ R) m' := by
  rw [ArrSet.congr_hdr hcfg0, ← arrSet_congr_filter (vs := vs) (vs' := vs') heq] at hm'
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      (ArrSet h' sub vs' ⋆ ArrSet h' (deduceArrs.filter (· ∉ sub)) vs') ⋆ R) m' :=
    sep_ac hm'
  rw [ArrSet.merge sub hsub deduceArrs_nodup hnd, ← dedFocusMem_eq_deduceMem hcfg] at hm''
  exact hm''

@[expose] public def DedPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    DeduceHdrFrame h0 h' → M6Geom hp ext' → M6ExtW2aRel ext0 ext' →
    DeduceLengthsOk h' vs' → (∀ a, a ∉ deduceArrs → vs' a = vs0 a) →
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h0 vs0.arena →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
    (r = 20#64 → F0.Unsat ∧ DeduceOtfsInvW F0 F_cur hp h' ext' vs') →
    (r = 0#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs') →
    (r = 1#64 → DeduceOtfsInvW F0 F_cur hp h' ext' vs' ∧
      1 ≤ h'.tmp_len.toNat ∧ h'.tmp_len.toNat ≤ h'.cur_vars.toNat ∧
      ((vs'.tmp_lits.take h'.tmp_len.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ k < h'.tmp_len.toNat, let l := (vs'.tmp_lits[k]?.getD 0#32).toNat
        l < 2 * h'.cur_vars.toNat ∧ vs'.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ k, 1 ≤ k → k < h'.tmp_len.toNat →
        let lv := (vs'.level[(vs'.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
        0 < lv ∧ lv < h'.cur_level.toNat) ∧
      (vs'.level[(vs'.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        h'.cur_level.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat))) →
    (r = 2#64 → ∃ cut' ≤ h'.trail_end.toNat,
      DeduceCutInvW F0 F_cur cut' hp h' ext' vs' ∧
      SparseWatchLargePairs0 h' vs' ∧ DeduceConflictOkCut F_cur cut' h' vs') →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' deduceArrs vs' ⋆ R) m' → Q (r, ()) m'

public theorem ded_post_ret0 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 h' : FullHdr} {ext0 ext' : List (BitVec 64)} {vs0 vs' : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hm6 : M6Geom hp ext') (hext : M6ExtW2aRel ext0 ext') (hlen : DeduceLengthsOk h' vs')
    (hw : DeduceCutCoreInvW F0 F_cur cut h' vs') (hmrk0 : MrkZero h' vs'.mark)
    (hstat : DedStaticEq h0 h' vs0 vs') (hm' : (DedFocusMem hp h0 h' ext' vs' ⋆ R) m') :
    Q (0#64, ()) m' :=
  hQ 0#64 h' ext' vs' m' hstat.hdr hm6 hext hlen hstat.non_arrs hstat.arena_refs hstat.glue_used23
    (Or.inl rfl) (fun h => by cases h) (fun _ => ⟨hm6, hlen, hw.toDeduceOtfsCoreInvW, hmrk0⟩)
    (fun h => by cases h) (fun h => by cases h)
    (by rw [← dedFocusMem_eq_deduceMem hstat.hdr.cfg]; exact hm')

public theorem ded_post_ret20 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 h' : FullHdr} {ext0 ext' : List (BitVec 64)} {vs0 vs' : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hm6 : M6Geom hp ext') (hext : M6ExtW2aRel ext0 ext') (hlen : DeduceLengthsOk h' vs')
    (hw : DeduceCutCoreInvW F0 F_cur cut h' vs') (hmrk0 : MrkZero h' vs'.mark)
    (hstat : DedStaticEq h0 h' vs0 vs') (huns : F0.Unsat)
    (hm' : (DedFocusMem hp h0 h' ext' vs' ⋆ R) m') : Q (20#64, ()) m' :=
  hQ 20#64 h' ext' vs' m' hstat.hdr hm6 hext hlen hstat.non_arrs hstat.arena_refs hstat.glue_used23
    (Or.inr (Or.inr (Or.inr rfl))) (fun _ => ⟨huns, hm6, hlen, hw.toDeduceOtfsCoreInvW, hmrk0⟩)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    (by rw [← dedFocusMem_eq_deduceMem hstat.hdr.cfg]; exact hm')

public theorem ded_post_ret2 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut' : Nat}
    {hp : BitVec 64} {h0 h' : FullHdr} {ext0 ext' : List (BitVec 64)} {vs0 vs' : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q)
    (hm6 : M6Geom hp ext') (hext : M6ExtW2aRel ext0 ext') (hlen : DeduceLengthsOk h' vs')
    (hw : DeduceCutCoreInvW F0 F_cur cut' h' vs') (hlp : SparseWatchLargePairs0 h' vs')
    (hconfl : DeduceConflictOkCut F_cur cut' h' vs')
    (hmrk0 : MrkZero h' vs'.mark) (hstat : DedStaticEq h0 h' vs0 vs')
    (hm' : (DedFocusMem hp h0 h' ext' vs' ⋆ R) m') : Q (2#64, ()) m' :=
  hQ 2#64 h' ext' vs' m' hstat.hdr hm6 hext hlen hstat.non_arrs hstat.arena_refs hstat.glue_used23
    (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h) (fun _ => ⟨cut', hw.cut_le, ⟨hm6, hlen, hw, hmrk0⟩, hlp, hconfl⟩)
    (by rw [← dedFocusMem_eq_deduceMem hstat.hdr.cfg]; exact hm')

public theorem ded_unsat_of_seed0 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 hb : FullHdr} {ext0 extb : List (BitVec 64)} {vs0 vsb : ArrVals}
    (hst : DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb)
    (htc0 : hb.tmp_cnt = 0#64) (htl1 : hb.tmp_len = 1#64) : F0.Unsat := by
  have hnil : dedCurTrailIdxs hb vsb hb.trail_end.toNat = [] :=
    List.eq_nil_iff_length_eq_zero.mpr (by rw [← hst.tc_eq, htc0]; rfl)
  have hres_nil : dedActiveResolvent hb vsb hb.trail_end.toNat = [] := by
    unfold dedActiveResolvent dedCurLits
    rw [hnil, show hb.tmp_len.toNat = 1 from by rw [htl1]; rfl, dedLowerLits_one]; rfl
  have hent := hst.ent; rw [hres_nil] at hent
  exact hst.hw.ext_sound.2 (unsat_of_entails_nil hent)

public theorem ded_post_ret1 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut' : Nat}
    {hp : BitVec 64} {h0 hb h' : FullHdr} {ext0 ext' : List (BitVec 64)} {vs0 vsb vs' : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {uip : BitVec 32}
    (hQ : DedPostQ F0 F_cur hp h0 ext0 vs0 R Q) (hm6 : M6Geom hp ext')
    (hext : M6ExtW2aRel ext0 ext') (hlen : DeduceLengthsOk h' vs')
    (hw : DeduceCutCoreInvW F0 F_cur cut' h' vs') (hmrk0 : MrkZero h' vs'.mark)
    (hstat : DedStaticEq h0 h' vs0 vs') (htl1 : 1 ≤ h'.tmp_len.toNat)
    (htl_cv : h'.tmp_len.toNat ≤ h'.cur_vars.toNat) (hlow_b : DedLowerInv hb vsb)
    (htl_b : hb.tmp_len = h'.tmp_len) (hcv_b : hb.cur_vars = h'.cur_vars)
    (hcl_b : hb.cur_level = h'.cur_level) (hva_b : vs'.values = vsb.values)
    (hlv_b : vs'.level = vsb.level) (htmp_eq : vs'.tmp_lits = vsb.tmp_lits.set 0 uip)
    (huip_lv : (vs'.level[uip.toNat / 2]?.getD 0#32).toNat = h'.cur_level.toNat)
    (huip_lt : uip.toNat < 2 * h'.cur_vars.toNat)
    (huip_f : vs'.values[uip.toNat]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (uip.toNat :: dedLowerLits vsb.tmp_lits h'.tmp_len.toNat)))
    (hm' : (DedFocusMem hp h0 h' ext' vs' ⋆ R) m') : Q (1#64, ()) m' := by
  have htl_len' : h'.tmp_len.toNat ≤ vs'.tmp_lits.length := by
    rw [hlen.tmp_lits_len]; exact Nat.le_trans htl_cv hlen.cur_vars_le
  have htl_len_b : h'.tmp_len.toNat ≤ vsb.tmp_lits.length := by
    simpa only [htmp_eq, List.length_set] using htl_len'
  have h0_pos : 0 < vsb.tmp_lits.length := Nat.lt_of_lt_of_le htl1 htl_len_b
  have hget0 : vs'.tmp_lits[0]? = some uip := by rw [htmp_eq]; simp [h0_pos]
  let vs_tmp : ArrVals := { vsb with tmp_lits := vs'.tmp_lits }
  let h_tmp : FullHdr := { hb with tmp_len := h'.tmp_len, cur_vars := h'.cur_vars,
                                   cur_level := h'.cur_level }
  have hlow_set : DedLowerInv h_tmp vs_tmp := by
    have hlow1 := dedLowerInv_set0 uip hlow_b
    unfold DedLowerInv at hlow1 ⊢; change (∀ j, 1 ≤ j → j < h'.tmp_len.toNat → _) ∧ _
    rw [htmp_eq, ← htl_b, ← hcv_b, ← hcl_b]; exact hlow1
  have hnd := dedTmpTake_uip_nodup (h := h_tmp) (vs := vs_tmp) htl1
    (by simpa only [vs_tmp] using htl_len') hget0 hlow_set
    (by change (vsb.level[uip.toNat / 2]?.getD 0#32).toNat = h'.cur_level.toNat
        rw [← hlv_b]; exact huip_lv)
  have hent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat)) := by
    rw [dedLowerLits_take_eq htl1 hget0, htmp_eq, dedLowerLits_set0 uip htl1 htl_len_b]; exact hent
  refine hQ 1#64 h' ext' vs' m' hstat.hdr hm6 hext hlen hstat.non_arrs hstat.arena_refs
    hstat.glue_used23 (Or.inr (Or.inl rfl))
    (fun h => by cases h) (fun h => by cases h) (fun _ => ?_) (fun h => by cases h)
    (by rw [← dedFocusMem_eq_deduceMem hstat.hdr.cfg]; exact hm')
  refine ⟨⟨hm6, hlen, hw.toDeduceOtfsCoreInvW, hmrk0⟩, htl1, htl_cv, hnd, fun k hk => ?_,
    fun k hk1 hk2 => ?_, ?_, hent'⟩
  · rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [hget0, Option.getD_some]; exact ⟨huip_lt, huip_f⟩
    · have h_ := hlow_set.1 k hk_pos hk
      exact ⟨by simpa only [h_tmp, vs_tmp] using h_.1,
        by simpa only [hva_b, vs_tmp] using h_.2.1⟩
  · have h_ := hlow_set.1 k hk1 hk2
    exact ⟨by simpa only [hlv_b, vs_tmp] using h_.2.2.1,
      by simpa only [hlv_b, vs_tmp, h_tmp] using h_.2.2.2.1⟩
  · rw [hget0, Option.getD_some]; exact huip_lv

public theorem dedActiveResolvent_with_ws1 (h : FullHdr) (vs : ArrVals) (ws1 : List (BitVec 32))
    (lim : Nat) :
    dedActiveResolvent h { vs with work_stk1 := ws1 } lim = dedActiveResolvent h vs lim := rfl
public theorem anaLitHdr_trail_end (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).trail_end = h.trail_end := rfl
public theorem arrVals_mrk_tmp_ws1 (vs : ArrVals) (m : List (BitVec 8)) (t w : List (BitVec 32)) :
    { vs with mark := m, tmp_lits := t, work_stk1 := w } =
      { { vs with mark := m, tmp_lits := t } with work_stk1 := w } := rfl
public theorem dedStaticEq_mrk {h0 h h' : FullHdr} {vs0 vs : ArrVals} {mrk' : List (BitVec 8)}
    (hs : DedStaticEq h0 h vs0 vs) (hfrm : DeduceHdrFrame h h') :
    DedStaticEq h0 h' vs0 { vs with mark := mrk' } :=
  hs.trans ⟨hfrm, rfl, rfl, rfl,
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide),
    by
      have hal : h'.arena_len = h.arena_len := congrArg DeduceStaticHdr.arena_len hfrm.static
      dsimp only [arenaClauseRefs]
      rw [hal], rfl⟩
public theorem ded_cutCoreInvW_anaLit {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (mcl tc tl ant res : BitVec 64) (mrk' : List (BitVec 8)) (tmp' ws1' : List (BitVec 32)) :
    DeduceCutCoreInvW F0 F_cur cut (anaLitHdr h mcl tc tl ant res)
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } :=
  ded_cutCoreInvW_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
public theorem ded_lit32_toNat {mv : Nat} {x : BitVec 64} (hlt : x.toNat < 2 * mv)
    (hmv : mv < 2 * dimacsBound) : (x.setWidth 32).toNat = x.toNat := by
  unfold dimacsBound at hmv; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
