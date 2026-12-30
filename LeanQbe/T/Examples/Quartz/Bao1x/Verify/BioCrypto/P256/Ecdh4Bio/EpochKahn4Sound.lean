/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.EpochKahn4Wave

/-!
# Soundness of Single-Block 4-Core Epoch-Barrier Verifier (`Ecdh4Bio.EpochKahn4Sound`)

Zero-Kraken-TCB soundness proof for `checkEpochBlock4`:
1. `blockInv_init`: initial FIFO and event state establishes `BlockInv B tokVal ⟨0, 0, 0, 0⟩ sh`.
2. `blockInv_step`: arbitrary-interleaving preservation of `BlockInv` across all 6 `BlockOp`s,
   including exact FIFO token matching (`blockPushes = tok` on push, `blockPops = tok` on pop).
3. `blockInv_progress`: universal deadlock-freedom (`q ≠ B.endProg → ∃ cid unblocked`).
4. `blockInv_barrier_exit` & `blockInv_end_state`: strict 4-core causal barrier on `B.barrierBit`
   and exact exit FIFO/event invariants.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Counting, Injection & Causal-Clock Helpers -/

private theorem zeroVec_get (c : CoreId) : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

private theorem zeroVec_le (c : CoreId) (k : Nat) : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c ≤ k := by
  rw [zeroVec_get]
  exact Nat.zero_le _

theorem need_mono {B : EpochBlock4} {cid : CoreId}
    (hnd : checkNeedCore B cid = true) {a b : Nat} (hab : a ≤ b) (hb : b ≤ (B.ops cid).length) :
    vec4Le ((B.need cid).getD a ⟨0, 0, 0, 0⟩) ((B.need cid).getD b ⟨0, 0, 0, 0⟩) = true := by
  unfold checkNeedCore at hnd
  simp only [Bool.and_eq_true] at hnd
  have hall := hnd.2
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact (vec4Le_iff _ _).mpr fun _ => Nat.le_refl _
  | succ k ih =>
    by_cases hle : a ≤ k
    · have h1 := ih hle (by omega)
      have hk := List.all_eq_true.mp hall k (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true] at hk
      exact vec4Le_trans h1 hk.1
    · have ha : a = k + 1 := by omega
      subst ha
      exact (vec4Le_iff _ _).mpr fun _ => Nat.le_refl _

private theorem countPushes_eq_card_lt (fid : FifoId) (ops : List BlockOp) (n : Nat) :
    countPushes fid (ops.take n) =
      ((List.range n).filter fun k : Nat =>
        match ops[k]? with | some (.push f _ _) => f == fid | _ => false).length := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    cases hk : ops[k]? with
    | none =>
      have hlen : ops.length ≤ k := (List.getElem?_eq_none_iff).mp hk
      rw [List.take_of_length_le (Nat.le_trans hlen (Nat.le_succ k)), List.take_of_length_le hlen]
      simp [hk]
    | some op =>
      rw [countPushes_take_succ fid ops hk]
      cases op <;> simp [hk, opPushDelta]
      rename_i f _ _
      by_cases h : f = fid
      · subst h; simp [hk]
      · simp [hk, h]

private theorem countPops_eq_card_lt (fid : FifoId) (ops : List BlockOp) (n : Nat) :
    countPops fid (ops.take n) =
      ((List.range n).filter fun k : Nat =>
        match ops[k]? with | some (.pop f _) => f == fid | _ => false).length := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    cases hk : ops[k]? with
    | none =>
      have hlen : ops.length ≤ k := (List.getElem?_eq_none_iff).mp hk
      rw [List.take_of_length_le (Nat.le_trans hlen (Nat.le_succ k)), List.take_of_length_le hlen]
      simp [hk]
    | some op =>
      rw [countPops_take_succ fid ops hk]
      cases op <;> simp [hk, opPopDelta]
      rename_i f _
      by_cases h : f = fid
      · subst h; simp [hk]
      · simp [hk, h]

private theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hni, hndt⟩
    have hmem : a ∈ ys := hsub a (.head _)
    have hsub' : ∀ x ∈ tl, x ∈ ys.erase a := fun x hx => by
      have hne : x ≠ a := fun heq => by
        subst heq
        exact hni hx
      exact (List.mem_erase_of_ne hne).mpr (hsub x (.tail _ hx))
    have hle := ih hndt hsub'
    have her := List.length_erase_of_mem hmem
    have hpos : 0 < ys.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

private theorem nodup_map_pair (c : CoreId) (xs : List Nat) (hnd : xs.Nodup) :
    (xs.map (c, ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hni, hndt⟩
    refine List.nodup_cons.mpr ⟨?_, ih hndt⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hbtl, heq⟩
    have hba : b = a := (Prod.mk.inj heq).2
    exact hni (hba ▸ hbtl)

private theorem pairs_nodup_and_len (q : Vec4 Nat) (f : CoreId → Nat → Bool) :
    let pairs : List (CoreId × Nat) :=
      ((List.range q.e0).filter (f 0)).map (0, ·) ++
      ((List.range q.e1).filter (f 1)).map (1, ·) ++
      ((List.range q.e2).filter (f 2)).map (2, ·) ++
      ((List.range q.e3).filter (f 3)).map (3, ·)
    pairs.length =
      ((List.range q.e0).filter (f 0)).length + ((List.range q.e1).filter (f 1)).length +
      ((List.range q.e2).filter (f 2)).length + ((List.range q.e3).filter (f 3)).length ∧
    pairs.Nodup ∧
    (∀ c k, (c, k) ∈ pairs ↔ k < q.get c ∧ f c k = true) := by
  dsimp only
  have hndL : ∀ (c : CoreId) (m : Nat),
      (((List.range m).filter (f c)).map (c, ·)).Nodup := fun c m =>
    nodup_map_pair c _ (List.Nodup.sublist List.filter_sublist List.nodup_range)
  refine ⟨by simp [Nat.add_assoc], ?_, fun c k => ?_⟩
  · simp only [List.nodup_append, hndL, true_and]
    refine ⟨⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      intro heq
      cases Prod.mk.inj heq |>.1
    · rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      simp only [List.mem_append, List.mem_map] at ha
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro heq; cases (Prod.mk.inj heq).1)
    · rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      simp only [List.mem_append, List.mem_map] at ha
      rcases ha with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        (intro heq; cases (Prod.mk.inj heq).1)
  · simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · intro hm
      rcases hm with (((⟨x, ⟨hxl, hfx⟩, heq⟩ | ⟨x, ⟨hxl, hfx⟩, heq⟩) |
        ⟨x, ⟨hxl, hfx⟩, heq⟩) | ⟨x, ⟨hxl, hfx⟩, heq⟩) <;>
        (rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
         exact ⟨hxl, hfx⟩)
    · intro ⟨hlt, hfx⟩
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl ⟨k, ⟨hlt, hfx⟩, rfl⟩))
      · exact .inl (.inl (.inr ⟨k, ⟨hlt, hfx⟩, rfl⟩))
      · exact .inl (.inr ⟨k, ⟨hlt, hfx⟩, rfl⟩)
      · exact .inr ⟨k, ⟨hlt, hfx⟩, rfl⟩

/-- Shared injection bound: if every `(c, k)` with `k < q.get c` and `f c k = true` maps
injectively into `[0, n)`, then the total count across all 4 cores is `≤ n`. -/
private theorem count_four_le_of_inj (q : Vec4 Nat) (n : Nat) (f : CoreId → Nat → Bool)
    (P : CoreId → Nat → Nat → Prop)
    (hmapP : ∀ c k, k < q.get c → f c k = true → ∃ t, t < n ∧ P c k t)
    (hinj : ∀ c₁ k₁ c₂ k₂ t, P c₁ k₁ t → P c₂ k₂ t → c₁ = c₂ ∧ k₁ = k₂) :
    ((List.range q.e0).filter (f 0)).length + ((List.range q.e1).filter (f 1)).length +
    ((List.range q.e2).filter (f 2)).length + ((List.range q.e3).filter (f 3)).length ≤ n := by
  have ⟨hlenP, hndP, hmemP⟩ := pairs_nodup_and_len q f
  rw [← hlenP]
  have hmap : ∀ l : List (CoreId × Nat), l.Nodup →
      (∀ p ∈ l, ∃ t, t < n ∧ P p.1 p.2 t) →
      ∃ ts : List Nat, ts.length = l.length ∧ ts.Nodup ∧
        (∀ t ∈ ts, ∃ p ∈ l, P p.1 p.2 t) ∧ (∀ t ∈ ts, t < n) := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨[], rfl, List.nodup_nil,
        fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons hd tl ih =>
      intro hndl hml
      rcases List.nodup_cons.mp hndl with ⟨hni, hndt⟩
      rcases ih hndt (fun p hp => hml p (.tail _ hp)) with ⟨ts, hlen, hndts, hsrc, hlt⟩
      rcases hml hd (.head _) with ⟨t0, ht0, hpt0⟩
      have hni0 : t0 ∉ ts := fun hm0 => by
        rcases hsrc t0 hm0 with ⟨p, hptl, hpp⟩
        rcases hinj hd.1 hd.2 p.1 p.2 t0 hpt0 hpp with ⟨h1, h2⟩
        have hpeq : p = hd := Prod.ext h1.symm h2.symm
        exact hni (hpeq ▸ hptl)
      refine ⟨t0 :: ts, by simp [hlen], List.nodup_cons.mpr ⟨hni0, hndts⟩,
        fun t ht => ?_, fun t ht => ?_⟩
      · cases List.mem_cons.mp ht with
        | inl heq =>
          subst heq
          exact ⟨hd, .head _, hpt0⟩
        | inr ht' =>
          rcases hsrc t ht' with ⟨p, hptl, hpp⟩
          exact ⟨p, .tail _ hptl, hpp⟩
      · cases List.mem_cons.mp ht with
        | inl heq =>
          subst heq
          exact ht0
        | inr ht' => exact hlt t ht'
  rcases hmap _ hndP (fun p hp => by
      have ⟨hlt, hfx⟩ := (hmemP p.1 p.2).mp hp
      exact hmapP p.1 p.2 hlt hfx) with ⟨ts, hlen, hndts, _, hlt⟩
  have hsub := nodup_length_le_of_subset hndts (ys := List.range n)
    (fun t ht => List.mem_range.mpr (hlt t ht))
  rw [hlen, List.length_range] at hsub
  exact hsub

/-- Companion surjection bound: if every `t < n` has a unique `(c, k)` with `k < q.get c` and
`f c k = true`, then `n ≤` total count across all 4 cores. -/
private theorem count_four_ge_of_surj (q : Vec4 Nat) (n : Nat) (f : CoreId → Nat → Bool)
    (P : CoreId → Nat → Nat → Prop)
    (hsurj : ∀ t, t < n → ∃ c k, k < q.get c ∧ f c k = true ∧ P c k t)
    (hfun : ∀ c k t₁ t₂, P c k t₁ → P c k t₂ → t₁ = t₂) :
    n ≤ ((List.range q.e0).filter (f 0)).length + ((List.range q.e1).filter (f 1)).length +
      ((List.range q.e2).filter (f 2)).length + ((List.range q.e3).filter (f 3)).length := by
  have ⟨hlenP, _, hmemP⟩ := pairs_nodup_and_len q f
  rw [← hlenP]
  have hmap : ∀ l : List Nat, l.Nodup → (∀ t ∈ l, t < n) →
      ∃ ps : List (CoreId × Nat), ps.length = l.length ∧ ps.Nodup ∧
        (∀ p ∈ ps, ∃ t ∈ l, P p.1 p.2 t) ∧ (∀ p ∈ ps, p.2 < q.get p.1 ∧ f p.1 p.2 = true) := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨[], rfl, List.nodup_nil,
        fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons t0 tl ih =>
      intro hndl hltl
      rcases List.nodup_cons.mp hndl with ⟨hni, hndt⟩
      rcases ih hndt (fun t ht => hltl t (.tail _ ht)) with ⟨ps, hlen, hndps, hsrc, hok⟩
      rcases hsurj t0 (hltl t0 (.head _)) with ⟨c0, k0, hlt0, hf0, hp0⟩
      have hni0 : (c0, k0) ∉ ps := fun hm0 => by
        rcases hsrc (c0, k0) hm0 with ⟨t', ht'l, hpt'⟩
        exact hni (hfun c0 k0 t0 t' hp0 hpt' ▸ ht'l)
      refine ⟨(c0, k0) :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hni0, hndps⟩,
        fun p hp => ?_, fun p hp => ?_⟩
      · cases List.mem_cons.mp hp with
        | inl heq =>
          subst heq
          exact ⟨t0, .head _, hp0⟩
        | inr hp' =>
          rcases hsrc p hp' with ⟨t', ht'l, hpt'⟩
          exact ⟨t', .tail _ ht'l, hpt'⟩
      · cases List.mem_cons.mp hp with
        | inl heq =>
          subst heq
          exact ⟨hlt0, hf0⟩
        | inr hp' => exact hok p hp'
  rcases hmap (List.range n) List.nodup_range (fun t ht => List.mem_range.mp ht) with
    ⟨ps, hlen, hndps, _, hok⟩
  have hle := nodup_length_le_of_subset hndps (fun p hp => (hmemP p.1 p.2).mpr (hok p hp))
  rw [hlen, List.length_range] at hle
  exact hle

theorem block_extract_checks {B : EpochBlock4} (hchk : checkEpochBlock4 B = true) :
    (B.initEv1 &&& B.initEv0) = 0#24 ∧
    (∀ fid : FifoId, B.initTok fid ≤ 9 ∧
      blockPops B fid B.endProg ≤ blockPushes B fid B.endProg ∧ B.endTok fid ≤ 9) ∧
    (∀ c : CoreId, checkNeedCore B c = true) ∧
    checkBarrier B = true ∧
    checkWaveAux B B.wave ⟨0, 0, 0, 0⟩ B.initTok (fun _ => 0) B.initEv1 = true := by
  unfold checkEpochBlock4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hev, hfif⟩, hnd0⟩, hnd1⟩, hnd2⟩, hnd3⟩, hbar⟩, hwave⟩
  refine ⟨hev, fun fid => ?_, fun c => ?_, hbar, hwave⟩
  · have hmem : fid ∈ ([0, 1, 2, 3] : List FifoId) := by
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> simp
    have hf := List.all_eq_true.mp hfif fid hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  · rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact hnd0
    · exact hnd1
    · exact hnd2
    · exact hnd3

private theorem bit24_shift_ne_false {b b' : Fin 24} (hne : b' ≠ b) :
    (1#24 <<< b.val).getLsbD b'.val = false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, b'.isLt, decide_true, Bool.true_and]
  by_cases hlt : b'.val < b.val
  · simp [hlt]
  · have hneV : b'.val - b.val ≠ 0 := fun h => hne (Fin.ext (by omega))
    have htb : Nat.testBit 1 (b'.val - b.val) = false := by
      cases h : Nat.testBit 1 (b'.val - b.val)
      · rfl
      · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hneV
    simp [hlt, htb]

/-! ## 2. Downward Closure & Exact Push/Pop Token Counting Under `BlockInv` -/

private theorem blockInv_push_down {B : EpochBlock4} (hnd : ∀ c, checkNeedCore B c = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) {fid : FifoId} :
    ∀ (tok : Nat),
      (∃ c k ia, (B.ops c)[k]? = some (.push fid tok ia) ∧ k ≤ q.get c) →
      ∀ t, B.initTok fid ≤ t → t < tok →
        ∃ pc pk ia', (B.ops pc)[pk]? = some (.push fid t ia') ∧ pk < q.get pc
  | 0, _, _, _, hlt => by omega
  | m + 1, ⟨c, k, ia, hk, hle⟩, t, hge, hlt => by
    have hltK := (List.getElem?_eq_some_iff.mp hk).1
    have hnc := hnd c
    unfold checkNeedCore at hnc
    simp only [Bool.and_eq_true] at hnc
    have hstep := List.all_eq_true.mp hnc.2 k (List.mem_range.mpr hltK)
    rw [hk] at hstep
    simp only [Bool.and_eq_true, Nat.add_sub_cancel,
      show ¬(m + 1 ≤ B.initTok fid) by omega, ↓reduceIte] at hstep
    cases hfp : findPush B fid m with
    | none =>
      rw [hfp] at hstep
      simp at hstep
    | some p =>
      rcases p with ⟨pc, pk⟩
      rw [hfp] at hstep
      simp only [decide_eq_true_eq] at hstep
      rcases findPush_sound hfp with ⟨ia', hpk⟩
      have hqLe := (vec4Le_iff _ _).mp
        (vec4Le_trans (need_mono (hnd c) hle (hinv.1 c)) (hinv.2.1 c)) pc
      have hpkLt : pk < q.get pc := by omega
      by_cases ht : t = m
      · subst ht
        exact ⟨pc, pk, ia', hpk, hpkLt⟩
      · exact blockInv_push_down hnd hinv m ⟨pc, pk, ia', hpk, by omega⟩ t hge (by omega)

private theorem blockInv_pop_down {B : EpochBlock4} (hnd : ∀ c, checkNeedCore B c = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) {fid : FifoId} :
    ∀ (tok : Nat),
      (∃ c k, (B.ops c)[k]? = some (.pop fid tok) ∧ k ≤ q.get c) →
      ∀ t, t < tok → ∃ cc ck, (B.ops cc)[ck]? = some (.pop fid t) ∧ ck < q.get cc
  | 0, _, _, hlt => by omega
  | m + 1, ⟨c, k, hk, hle⟩, t, hlt => by
    have hltK := (List.getElem?_eq_some_iff.mp hk).1
    have hnc := hnd c
    unfold checkNeedCore at hnc
    simp only [Bool.and_eq_true] at hnc
    have hstep := List.all_eq_true.mp hnc.2 k (List.mem_range.mpr hltK)
    rw [hk] at hstep
    simp only [Bool.and_eq_true, Nat.add_sub_cancel,
      show (m + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hfp : findPop B fid m with
    | none =>
      rw [hfp] at hstep
      simp at hstep
    | some p =>
      rcases p with ⟨cc, ck⟩
      rw [hfp] at hstep
      simp only [decide_eq_true_eq] at hstep
      have hck := findPop_sound hfp
      have hqLe := (vec4Le_iff _ _).mp
        (vec4Le_trans (need_mono (hnd c) hle (hinv.1 c)) (hinv.2.1 c)) cc
      have hckLt : ck < q.get cc := by omega
      by_cases ht : t = m
      · subst ht
        exact ⟨cc, ck, hck, hckLt⟩
      · exact blockInv_pop_down hnd hinv m ⟨cc, ck, hck, by omega⟩ t (by omega)

theorem blockInv_exact_push_pop {B : EpochBlock4} (hchk : checkEpochBlock4 B = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) :
    (∀ cid fid tok isAny, (B.ops cid)[q.get cid]? = some (.push fid tok isAny) →
      blockPushes B fid q = tok) ∧
    (∀ cid fid tok, (B.ops cid)[q.get cid]? = some (.pop fid tok) →
      blockPops B fid q = tok) := by
  rcases block_extract_checks hchk with ⟨_, _, hnd, _, hwave⟩
  have hwi := checkWaveAux_inv B.wave ⟨0, 0, 0, 0⟩ B.initTok (fun _ => 0) B.initEv1 hwave
    (fun fid => by simp [blockPushes, countPushes])
    (fun fid => by simp [blockPops, countPops])
    (fun b hb => .inl hb)
  rcases hwi with ⟨_, hpuBnd, _, hpuUniq, hpoUniq, _⟩
  constructor
  · intro cid fid tok isAny hcid
    have hgeInit := (hpuBnd cid (q.get cid) fid tok isAny (zeroVec_le cid _) hcid).1
    have hpushLt : ∀ c k t ia', (B.ops c)[k]? = some (.push fid t ia') → k < q.get c → t < tok := by
      intro c k t ia' hk hlt
      by_cases hge : tok ≤ t
      · exfalso
        by_cases heq : t = tok
        · subst heq
          rcases hpuUniq cid (q.get cid) c k fid t isAny ia' (zeroVec_le _ _) (zeroVec_le _ _)
              hcid hk with ⟨rfl, rfl⟩
          omega
        · rcases blockInv_push_down hnd hinv t ⟨c, k, ia', hk, by omega⟩ tok hgeInit (by omega) with
            ⟨pc, pk, ia'', hpk, hpkLt⟩
          rcases hpuUniq cid (q.get cid) pc pk fid tok isAny ia'' (zeroVec_le _ _) (zeroVec_le _ _)
              hcid hpk with ⟨rfl, rfl⟩
          omega
      · omega
    let f : CoreId → Nat → Bool := fun c k =>
      match (B.ops c)[k]? with | some (.push f' _ _) => f' == fid | _ => false
    let P : CoreId → Nat → Nat → Prop := fun c k t =>
      ∃ ia, (B.ops c)[k]? = some (.push fid (B.initTok fid + t) ia)
    have hle := count_four_le_of_inj q (tok - B.initTok fid) f P
      (fun c k hlt hfx => by
        dsimp only [f] at hfx
        cases hk : (B.ops c)[k]? with
        | none => rw [hk] at hfx; cases hfx
        | some op0 =>
          rw [hk] at hfx
          cases op0 with
          | push f' t ia =>
            have hf := beq_iff_eq.mp hfx
            subst hf
            have hge0 := (hpuBnd c k f' t ia (zeroVec_le _ _) hk).1
            have hlt0 := hpushLt c k t ia hk hlt
            exact ⟨t - B.initTok f', by omega, ia, by rwa [Nat.add_sub_of_le hge0]⟩
          | _ => cases hfx)
      (fun c₁ k₁ c₂ k₂ t ⟨ia₁, h1⟩ ⟨ia₂, h2⟩ =>
        hpuUniq c₁ k₁ c₂ k₂ fid (B.initTok fid + t) ia₁ ia₂ (zeroVec_le _ _) (zeroVec_le _ _) h1 h2)
    have hge := count_four_ge_of_surj q (tok - B.initTok fid) f P
      (fun t ht => by
        rcases blockInv_push_down hnd hinv tok ⟨cid, q.get cid, isAny, hcid, Nat.le_refl _⟩
            (B.initTok fid + t) (by omega) (by omega) with ⟨pc, pk, ia', hpk, hlt⟩
        exact ⟨pc, pk, hlt, by simp [f, hpk], ia', hpk⟩)
      (fun c k t₁ t₂ ⟨ia₁, h1⟩ ⟨ia₂, h2⟩ => by
        rw [h1] at h2
        injection h2 with h2'
        injection h2' with _ h2''
        omega)
    unfold blockPushes
    rw [countPushes_eq_card_lt, countPushes_eq_card_lt, countPushes_eq_card_lt,
      countPushes_eq_card_lt]
    change B.initTok fid + ((List.range q.e0).filter (f 0)).length +
      ((List.range q.e1).filter (f 1)).length + ((List.range q.e2).filter (f 2)).length +
      ((List.range q.e3).filter (f 3)).length = tok
    omega
  · intro cid fid tok hcid
    have hpopLt : ∀ c k t, (B.ops c)[k]? = some (.pop fid t) → k < q.get c → t < tok := by
      intro c k t hk hlt
      by_cases hge : tok ≤ t
      · exfalso
        by_cases heq : t = tok
        · subst heq
          rcases hpoUniq cid (q.get cid) c k fid t (zeroVec_le _ _) (zeroVec_le _ _) hcid hk with
            ⟨rfl, rfl⟩
          omega
        · rcases blockInv_pop_down hnd hinv t ⟨c, k, hk, by omega⟩ tok (by omega) with
            ⟨cc, ck, hck, hckLt⟩
          rcases hpoUniq cid (q.get cid) cc ck fid tok (zeroVec_le _ _) (zeroVec_le _ _)
              hcid hck with ⟨rfl, rfl⟩
          omega
      · omega
    let f : CoreId → Nat → Bool := fun c k =>
      match (B.ops c)[k]? with | some (.pop f' _) => f' == fid | _ => false
    let P : CoreId → Nat → Nat → Prop := fun c k t => (B.ops c)[k]? = some (.pop fid t)
    have hle := count_four_le_of_inj q tok f P
      (fun c k hlt hfx => by
        dsimp only [f] at hfx
        cases hk : (B.ops c)[k]? with
        | none => rw [hk] at hfx; cases hfx
        | some op0 =>
          rw [hk] at hfx
          cases op0 with
          | pop f' t =>
            have hf := beq_iff_eq.mp hfx
            subst hf
            exact ⟨t, hpopLt c k t hk hlt, hk⟩
          | _ => cases hfx)
      (fun c₁ k₁ c₂ k₂ t h1 h2 =>
        hpoUniq c₁ k₁ c₂ k₂ fid t (zeroVec_le _ _) (zeroVec_le _ _) h1 h2)
    have hge := count_four_ge_of_surj q tok f P
      (fun t ht => by
        rcases blockInv_pop_down hnd hinv tok ⟨cid, q.get cid, hcid, Nat.le_refl _⟩ t ht with
          ⟨cc, ck, hck, hlt⟩
        exact ⟨cc, ck, hlt, by simp [f, hck], hck⟩)
      (fun c k t₁ t₂ h1 h2 => by dsimp only [P] at h1 h2; rw [h1] at h2; cases h2; rfl)
    unfold blockPops
    rw [countPops_eq_card_lt, countPops_eq_card_lt, countPops_eq_card_lt, countPops_eq_card_lt]
    change ((List.range q.e0).filter (f 0)).length + ((List.range q.e1).filter (f 1)).length +
      ((List.range q.e2).filter (f 2)).length + ((List.range q.e3).filter (f 3)).length = tok
    omega

/-! ## 3. `BlockInv` Init, Step Preservation, Progress, Barrier Exit & End State -/

theorem blockInv_init {B : EpochBlock4} (hchk : checkEpochBlock4 B = true)
    (tokVal : FifoId → Nat → BitVec 32) {sh : BioSharedState}
    (hfe : sh.fifoEvents = {})
    (hfif : ∀ fid : FifoId,
      (sh.fifos.get fid).entries = (List.range (B.initTok fid)).map (tokVal fid))
    (hev1 : ∀ b : Fin 24, B.initEv1.getLsbD b.val = true → sh.eventBits.getLsbD b.val = true)
    (hev0 : ∀ b : Fin 24, B.initEv0.getLsbD b.val = true → sh.eventBits.getLsbD b.val = false) :
    BlockInv B tokVal ⟨0, 0, 0, 0⟩ sh := by
  rcases block_extract_checks hchk with ⟨_, hfb, hnd, _, _⟩
  refine ⟨fun c => zeroVec_le c _, fun c => ?_, hfe, fun fid => ?_, fun b => ?_⟩
  · have hnc := hnd c
    unfold checkNeedCore at hnc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnc
    have hz0 : (B.need c).getD 0 ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := (vec4Eq_iff _ _).mp hnc.1.1.2
    rw [zeroVec_get, hz0]
    exact (vec4Le_iff _ _).mpr fun _ => Nat.le_refl _
  · have hpu : blockPushes B fid ⟨0, 0, 0, 0⟩ = B.initTok fid := by simp [blockPushes, countPushes]
    have hpo : blockPops B fid ⟨0, 0, 0, 0⟩ = 0 := by simp [blockPops, countPops]
    rw [hpu, hpo]
    exact ⟨Nat.zero_le _, by have := (hfb fid).1; omega, by simpa using hfif fid⟩
  · exact ⟨fun h1 _ => hev1 b h1,
      fun c _ _ hlt _ => by rw [zeroVec_get] at hlt; omega,
      fun h0 _ => hev0 b h0,
      fun c _ _ _ _ hlt _ => by rw [zeroVec_get] at hlt; omega⟩

theorem aggregatedEvents_getLsbD (sh : BioSharedState) (b : Fin 24) :
    ((1#32 <<< b.val) &&& sh.aggregatedEvents) ≠ 0#32 ↔ sh.eventBits.getLsbD b.val = true := by
  have hbit : sh.aggregatedEvents.getLsbD b.val = sh.eventBits.getLsbD b.val := by
    unfold BioSharedState.aggregatedEvents
    rw [BitVec.getLsbD_append]
    simp [b.isLt]
  constructor
  · intro hne
    by_cases hb : sh.eventBits.getLsbD b.val = true
    · exact hb
    · exfalso
      have hbf : sh.eventBits.getLsbD b.val = false := Bool.eq_false_iff.mpr hb
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        Nat.zero_testBit, Bool.and_false]
      by_cases heq : i = b.val
      · subst heq
        rw [hbit, hbf]
        simp
      · by_cases hlt : i < b.val
        · simp [hlt]
        · have hne' : i - b.val ≠ 0 := by omega
          have htb : Nat.testBit 1 (i - b.val) = false := by
            cases h : Nat.testBit 1 (i - b.val)
            · rfl
            · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hne'
          simp [hlt, htb]
  · intro hb hzero
    have h0 := congrArg (fun v : BitVec 32 => v.getLsbD b.val) hzero
    have hlt32 : b.val < 32 := by omega
    have h10 : Nat.testBit 1 0 = true := rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      Nat.zero_testBit, hbit, hb, hlt32, decide_true, Bool.true_and, Nat.sub_self,
      Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true, h10] at h0
    cases h0

private theorem list_range_drop_cons {k n : Nat} (hlt : k < n) :
    (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_drop, List.getElem_range, List.getElem_cons_succ]
      omega

private theorem blockInv_evPresNoChg {B : EpochBlock4} {tokVal : FifoId → Nat → BitVec 32}
    {q : Vec4 Nat} {sh : BioSharedState} (hinv : BlockInv B tokVal q sh)
    {cid : CoreId}
    (hns : ∀ b : Fin 24, (B.ops cid)[q.get cid]? ≠ some (.evSet b))
    (hnc : ∀ m, (B.ops cid)[q.get cid]? ≠ some (.evClr m)) :
    let q' := q.set cid (q.get cid + 1)
    ∀ b : Fin 24,
      (B.initEv1.getLsbD b.val = true →
        (∀ c k m, (B.ops c)[k]? = some (.evClr m) → m.getLsbD b.val = true → q'.get c ≤ k) →
        sh.eventBits.getLsbD b.val = true) ∧
      (∀ c k, (B.ops c)[k]? = some (.evSet b) → k < q'.get c →
        (∀ c' k' m, (B.ops c')[k']? = some (.evClr m) → m.getLsbD b.val = true →
          q'.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
        sh.eventBits.getLsbD b.val = true) ∧
      (B.initEv0.getLsbD b.val = true →
        (∀ c k, (B.ops c)[k]? = some (.evSet b) → q'.get c ≤ k) →
        sh.eventBits.getLsbD b.val = false) ∧
      (∀ c k m, (B.ops c)[k]? = some (.evClr m) → m.getLsbD b.val = true → k < q'.get c →
        (∀ c' k', (B.ops c')[k']? = some (.evSet b) →
          q'.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
        sh.eventBits.getLsbD b.val = false) := by
  dsimp only
  intro b
  let q' := q.set cid (q.get cid + 1)
  have hqLeC : ∀ c, q.get c ≤ q'.get c := fun c => by
    by_cases h : c = cid
    · subst h
      rw [vec4_set_get_same]
      omega
    · rw [vec4_set_get_ne _ h]
      exact Nat.le_refl _
  refine ⟨fun h1 hall => (hinv.2.2.2.2 b).1 h1
      (fun c k m hk hm => Nat.le_trans (hqLeC c) (hall c k m hk hm)),
    fun c k hk hlt hall => ?_, fun h0 hall => ?_, fun c k m hk hm hlt hall => ?_⟩
  · have hlt0 : k < q.get c := by
      by_cases hc : c = cid
      · subst hc
        rw [vec4_set_get_same] at hlt
        have hne : k ≠ q.get c := fun heq => hns b (heq ▸ hk)
        omega
      · rwa [vec4_set_get_ne _ hc] at hlt
    exact (hinv.2.2.2.2 b).2.1 c k hk hlt0 fun c' k' m' hk' hm' =>
      (hall c' k' m' hk' hm').imp (Nat.le_trans (hqLeC c')) id
  · exact (hinv.2.2.2.2 b).2.2.1 h0 fun c k hk => Nat.le_trans (hqLeC c) (hall c k hk)
  · have hlt0 : k < q.get c := by
      by_cases hc : c = cid
      · subst hc
        rw [vec4_set_get_same] at hlt
        have hne : k ≠ q.get c := fun heq => hnc m (heq ▸ hk)
        omega
      · rwa [vec4_set_get_ne _ hc] at hlt
    exact (hinv.2.2.2.2 b).2.2.2 c k m hk hm hlt0 fun c' k' hk' =>
      (hall c' k' hk').imp (Nat.le_trans (hqLeC c')) id

private theorem blockInv_evSet_bits {B : EpochBlock4} {tokVal : FifoId → Nat → BitVec 32}
    {q : Vec4 Nat} {sh : BioSharedState}
    (hnd : ∀ c : CoreId, checkNeedCore B c = true) (hinv : BlockInv B tokVal q sh)
    {cid : CoreId} {b : Fin 24} (hget : (B.ops cid)[q.get cid]? = some (.evSet b)) :
    let q' := q.set cid (q.get cid + 1)
    let ev' := sh.eventBits ||| (1#24 <<< b.val)
    ∀ b' : Fin 24,
      (B.initEv1.getLsbD b'.val = true →
        (∀ c k m, (B.ops c)[k]? = some (.evClr m) → m.getLsbD b'.val = true → q'.get c ≤ k) →
        ev'.getLsbD b'.val = true) ∧
      (∀ c k, (B.ops c)[k]? = some (.evSet b') → k < q'.get c →
        (∀ c' k' m, (B.ops c')[k']? = some (.evClr m) → m.getLsbD b'.val = true →
          q'.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
        ev'.getLsbD b'.val = true) ∧
      (B.initEv0.getLsbD b'.val = true →
        (∀ c k, (B.ops c)[k]? = some (.evSet b') → q'.get c ≤ k) →
        ev'.getLsbD b'.val = false) ∧
      (∀ c k m, (B.ops c)[k]? = some (.evClr m) → m.getLsbD b'.val = true → k < q'.get c →
        (∀ c' k', (B.ops c')[k']? = some (.evSet b') →
          q'.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
        ev'.getLsbD b'.val = false) := by
  dsimp only
  intro b'
  let q' := q.set cid (q.get cid + 1)
  have hqLeC : ∀ c, q.get c ≤ q'.get c := fun c => by
    by_cases h : c = cid
    · subst h
      rw [vec4_set_get_same]
      omega
    · rw [vec4_set_get_ne _ h]
      exact Nat.le_refl _
  refine ⟨fun h1 hall => by
      simp only [BitVec.getLsbD_or,
        (hinv.2.2.2.2 b').1 h1 (fun c k m hk hm => Nat.le_trans (hqLeC c) (hall c k m hk hm)),
        Bool.true_or],
    fun c k hk hlt hall => ?_, fun h0 hall => ?_, fun c k m hk hm hlt hall => ?_⟩
  · by_cases hsame : c = cid ∧ k = q.get cid
    · rcases hsame with ⟨rfl, rfl⟩
      rw [hget] at hk
      cases hk
      have h10 : Nat.testBit 1 0 = true := rfl
      have h024 : (0 : Nat) < 24 := by omega
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        b.isLt, h024, decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false,
        Nat.sub_self, h10, Bool.or_true]
    · have hlt0 : k < q.get c := by
        by_cases hc : c = cid
        · subst hc
          rw [vec4_set_get_same] at hlt
          have hne : k ≠ q.get c := fun heq => hsame ⟨rfl, heq⟩
          omega
        · rwa [vec4_set_get_ne _ hc] at hlt
      simp only [BitVec.getLsbD_or,
        (hinv.2.2.2.2 b').2.1 c k hk hlt0 (fun c' k' m' hk' hm' =>
          (hall c' k' m' hk' hm').imp (Nat.le_trans (hqLeC c')) id),
        Bool.true_or]
  · have hneB : b' ≠ b := by
      intro heq
      subst heq
      have hle := hall cid (q.get cid) hget
      rw [vec4_set_get_same] at hle
      omega
    have hpre := (hinv.2.2.2.2 b').2.2.1 h0 fun c k hk => Nat.le_trans (hqLeC c) (hall c k hk)
    simp only [BitVec.getLsbD_or, hpre, bit24_shift_ne_false hneB, Bool.or_false]
  · have hlt0 : k < q.get c := by
      by_cases hc : c = cid
      · subst hc
        rw [vec4_set_get_same] at hlt
        have hne : k ≠ q.get c := fun heq => by rw [heq, hget] at hk; cases hk
        omega
      · rwa [vec4_set_get_ne _ hc] at hlt
    have hneB : b' ≠ b := by
      intro heq
      subst heq
      rcases hall cid (q.get cid) hget with hle' | hprec
      · rw [vec4_set_get_same] at hle'
        omega
      · have hmn := vec4Le_trans
          (need_mono (hnd c) (a := k) (b := q.get c) (by omega) (hinv.1 c)) (hinv.2.1 c)
        have hleCid := (vec4Le_iff _ _).mp hmn cid
        omega
    have hpre := (hinv.2.2.2.2 b').2.2.2 c k m hk hm hlt0 fun c' k' hk' =>
      (hall c' k' hk').imp (Nat.le_trans (hqLeC c')) id
    simp only [BitVec.getLsbD_or, hpre, bit24_shift_ne_false hneB, Bool.or_false]

private theorem blockInv_evClr_bits {B : EpochBlock4} {tokVal : FifoId → Nat → BitVec 32}
    {q : Vec4 Nat} {sh : BioSharedState}
    (hnd : ∀ c : CoreId, checkNeedCore B c = true) (hinv : BlockInv B tokVal q sh)
    {cid : CoreId} {m : BitVec 24} (hget : (B.ops cid)[q.get cid]? = some (.evClr m)) :
    let q' := q.set cid (q.get cid + 1)
    let ev' := sh.eventBits &&& ~~~m
    ∀ b' : Fin 24,
      (B.initEv1.getLsbD b'.val = true →
        (∀ c k m', (B.ops c)[k]? = some (.evClr m') → m'.getLsbD b'.val = true → q'.get c ≤ k) →
        ev'.getLsbD b'.val = true) ∧
      (∀ c k, (B.ops c)[k]? = some (.evSet b') → k < q'.get c →
        (∀ c' k' m', (B.ops c')[k']? = some (.evClr m') → m'.getLsbD b'.val = true →
          q'.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
        ev'.getLsbD b'.val = true) ∧
      (B.initEv0.getLsbD b'.val = true →
        (∀ c k, (B.ops c)[k]? = some (.evSet b') → q'.get c ≤ k) →
        ev'.getLsbD b'.val = false) ∧
      (∀ c k m', (B.ops c)[k]? = some (.evClr m') → m'.getLsbD b'.val = true → k < q'.get c →
        (∀ c' k', (B.ops c')[k']? = some (.evSet b') →
          q'.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
        ev'.getLsbD b'.val = false) := by
  dsimp only
  intro b'
  let q' := q.set cid (q.get cid + 1)
  have hqLeC : ∀ c, q.get c ≤ q'.get c := fun c => by
    by_cases h : c = cid
    · subst h
      rw [vec4_set_get_same]
      omega
    · rw [vec4_set_get_ne _ h]
      exact Nat.le_refl _
  refine ⟨fun h1 hall => ?_, fun c k hk hlt hall => ?_, fun h0 hall => ?_,
    fun c k m' hk hm' hlt hall => ?_⟩
  · have hmf : m.getLsbD b'.val = false := by
      cases hm : m.getLsbD b'.val
      · rfl
      · exfalso
        have hle := hall cid (q.get cid) m hget hm
        rw [vec4_set_get_same] at hle
        omega
    have hpre := (hinv.2.2.2.2 b').1 h1 fun c k m' hk' hm' =>
      Nat.le_trans (hqLeC c) (hall c k m' hk' hm')
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, b'.isLt, decide_true,
      hpre, hmf, Bool.not_false, Bool.and_true]
  · have hlt0 : k < q.get c := by
      by_cases hc : c = cid
      · subst hc
        rw [vec4_set_get_same] at hlt
        have hne : k ≠ q.get c := fun heq => by rw [heq, hget] at hk; cases hk
        omega
      · rwa [vec4_set_get_ne _ hc] at hlt
    have hmf : m.getLsbD b'.val = false := by
      cases hm : m.getLsbD b'.val
      · rfl
      · exfalso
        rcases hall cid (q.get cid) m hget hm with hle' | hprec
        · rw [vec4_set_get_same] at hle'
          omega
        · have hmn := vec4Le_trans
            (need_mono (hnd c) (a := k) (b := q.get c) (by omega) (hinv.1 c)) (hinv.2.1 c)
          have hleCid := (vec4Le_iff _ _).mp hmn cid
          omega
    have hpre := (hinv.2.2.2.2 b').2.1 c k hk hlt0 fun c' k' m' hk' hm' =>
      (hall c' k' m' hk' hm').imp (Nat.le_trans (hqLeC c')) id
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, b'.isLt, decide_true,
      hpre, hmf, Bool.not_false, Bool.and_true]
  · have hpre := (hinv.2.2.2.2 b').2.2.1 h0 fun c k hk => Nat.le_trans (hqLeC c) (hall c k hk)
    simp only [BitVec.getLsbD_and, hpre, Bool.false_and]
  · by_cases hsame : c = cid ∧ k = q.get cid
    · rcases hsame with ⟨rfl, rfl⟩
      rw [hget] at hk
      cases hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, b'.isLt, decide_true,
        hm', Bool.not_true, Bool.and_false]
    · have hlt0 : k < q.get c := by
        by_cases hc : c = cid
        · subst hc
          rw [vec4_set_get_same] at hlt
          have hne : k ≠ q.get c := fun heq => hsame ⟨rfl, heq⟩
          omega
        · rwa [vec4_set_get_ne _ hc] at hlt
      have hpre := (hinv.2.2.2.2 b').2.2.2 c k m' hk hm' hlt0 fun c' k' hk' =>
        (hall c' k' hk').imp (Nat.le_trans (hqLeC c')) id
      simp only [BitVec.getLsbD_and, hpre, Bool.false_and]

private theorem blockInv_push_fifo {B : EpochBlock4} {tokVal tokVal' : FifoId → Nat → BitVec 32}
    {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId} {fid : FifoId} {tok : Nat} {isAny : Bool}
    {val : BitVec 32}
    (hinv : BlockInv B tokVal q sh) (hget : (B.ops cid)[q.get cid]? = some (.push fid tok isAny))
    (hw : (sh.fifos.get fid).writable = true)
    (hEq : ∀ t < blockPushes B fid q, tokVal' fid t = tokVal fid t)
    (hAt : tokVal' fid (blockPushes B fid q) = val)
    (hNe : ∀ f t, f ≠ fid → tokVal' f t = tokVal f t) :
    let q' := q.set cid (q.get cid + 1)
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    ∀ f : FifoId,
      blockPops B f q' ≤ blockPushes B f q' ∧
      blockPushes B f q' ≤ blockPops B f q' + 9 ∧
      (sh'.fifos.get f).entries =
        ((List.range (blockPushes B f q')).drop (blockPops B f q')).map (tokVal' f) := by
  intro q' sh' f
  have ⟨hpoLe, hpuLe9, hent⟩ := hinv.2.2.2.1 f
  have hpo' : blockPops B f q' = blockPops B f q := by
    dsimp only [q']; rw [blockPops_set_succ B f q cid hget]; rfl
  by_cases hf : f = fid
  · subst hf
    have hpu' : blockPushes B f q' = blockPushes B f q + 1 := by
      dsimp only [q']; rw [blockPushes_set_succ B f q cid hget]; simp [opPushDelta]
    have hlenLt : (sh.fifos.get f).entries.length < 9 := decide_eq_true_eq.mp hw
    rw [hent, List.length_map, List.length_drop, List.length_range] at hlenLt
    rw [hpo', hpu']
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [sh']; rw [vec4_set_get_same]
    simp only [BioFifo.push, hw, ↓reduceIte, hent]
    rw [List.range_succ, List.drop_append_of_le_length (by rw [List.length_range]; exact hpoLe),
      List.map_append]
    have hmapEq : ((List.range (blockPushes B f q)).drop (blockPops B f q)).map (tokVal f) =
        ((List.range (blockPushes B f q)).drop (blockPops B f q)).map (tokVal' f) :=
      List.map_congr_left fun t ht =>
        (hEq t (List.mem_range.mp (List.mem_of_mem_drop ht))).symm
    rw [hmapEq, List.map_singleton, hAt]
  · have hpu' : blockPushes B f q' = blockPushes B f q := by
      dsimp only [q']; rw [blockPushes_set_succ B f q cid hget]
      simp [opPushDelta, beq_false_of_ne (Ne.symm hf)]
    dsimp only [sh']; rw [hpo', hpu', vec4_set_get_ne _ hf]
    exact ⟨hpoLe, hpuLe9, hent.trans (List.map_congr_left fun t _ => (hNe f t hf).symm)⟩

private theorem blockInv_need_max {B : EpochBlock4} (hnd : ∀ c, checkNeedCore B c = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) (cid wc : CoreId) (wk : Nat) (hlt : wk < q.get wc)
    (hle : vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
      (vec4Max (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
        ((B.need wc).getD (wk + 1) ⟨0, 0, 0, 0⟩)) = true) :
    vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩) (q.set cid (q.get cid + 1)) = true := by
  let q' := q.set cid (q.get cid + 1)
  have hqLe : vec4Le q q' = true := (vec4Le_iff q q').mpr fun c => by
    by_cases h : c = cid
    · subst h; rw [vec4_set_get_same]; omega
    · rw [vec4_set_get_ne _ h]; exact Nat.le_refl _
  have hvNextLe : vec4Le (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      q' = true := (vec4Le_iff _ _).mpr fun c => by
    by_cases h : c = cid
    · subst h; rw [vec4_set_get_same, vec4_set_get_same]; exact Nat.le_refl _
    · rw [vec4_set_get_ne _ h, vec4_set_get_ne _ h]; exact (vec4Le_iff _ _).mp (hinv.2.1 cid) c
  have hmn := vec4Le_trans
    (need_mono (hnd wc) (a := wk + 1) (b := q.get wc) (by omega) (hinv.1 wc))
    (vec4Le_trans (hinv.2.1 wc) hqLe)
  refine vec4Le_trans hle ((vec4Le_iff _ _).mpr fun c => ?_)
  rw [vec4Max_get]
  exact Nat.max_le.mpr ⟨(vec4Le_iff _ _).mp hvNextLe c, (vec4Le_iff _ _).mp hmn c⟩

private theorem blockInv_push_need {B : EpochBlock4} (hnd : ∀ c, checkNeedCore B c = true)
    (hpoUniq : ∀ c₁ k₁ c₂ k₂ f t,
      (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c₁ ≤ k₁ → (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c₂ ≤ k₂ →
      (B.ops c₁)[k₁]? = some (.pop f t) → (B.ops c₂)[k₂]? = some (.pop f t) →
      c₁ = c₂ ∧ k₁ = k₂)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) {cid : CoreId} {fid : FifoId} {tok : Nat}
    (htokEq : blockPushes B fid q = tok) (hw : (sh.fifos.get fid).writable = true)
    (hvNextLe : vec4Le (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      (q.set cid (q.get cid + 1)) = true)
    (hchk : (if tok < 9 then
        vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
          (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      else
        match findPop B fid (tok - 9) with
        | some (cc, ck) =>
          decide (ck + 1 ≤ ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩).get cc) &&
          vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
            (vec4Max (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
              ((B.need cc).getD (ck + 1) ⟨0, 0, 0, 0⟩))
        | none => false) = true) :
    vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩) (q.set cid (q.get cid + 1)) = true := by
  have hlenLt : (sh.fifos.get fid).entries.length < 9 := decide_eq_true_eq.mp hw
  have ⟨hpoLe, _, hent⟩ := hinv.2.2.2.1 fid
  rw [hent, List.length_map, List.length_drop, List.length_range, htokEq] at hlenLt
  by_cases h9 : tok < 9
  · simp only [h9, ↓reduceIte] at hchk; exact vec4Le_trans hchk hvNextLe
  · simp only [h9, ↓reduceIte] at hchk
    cases hfp : findPop B fid (tok - 9) with
    | none => rw [hfp] at hchk; cases hchk
    | some p =>
      rcases p with ⟨cc, ck⟩
      rw [hfp] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hckGet := findPop_sound hfp
      have hckLt : ck < q.get cc := by
        by_cases hge : q.get cc ≤ ck
        · exfalso
          have hpopAll : ∀ c' k' t', (B.ops c')[k']? = some (.pop fid t') → k' < q.get c' →
              t' < tok - 9 := by
            intro c' k' t' hk' hlt'
            by_cases hgt : tok - 9 ≤ t'
            · exfalso
              by_cases heq : t' = tok - 9
              · subst heq
                rcases hpoUniq cc ck c' k' fid (tok - 9) (zeroVec_le _ _) (zeroVec_le _ _)
                  hckGet hk' with ⟨rfl, rfl⟩
                omega
              · rcases blockInv_pop_down hnd hinv t' ⟨c', k', hk', by omega⟩
                    (tok - 9) (by omega) with
                  ⟨c1, k1, hk1, hlt1⟩
                rcases hpoUniq cc ck c1 k1 fid (tok - 9) (zeroVec_le _ _) (zeroVec_le _ _)
                  hckGet hk1 with ⟨rfl, rfl⟩
                omega
            · omega
          let f : CoreId → Nat → Bool := fun c k =>
            match (B.ops c)[k]? with | some (.pop f' _) => f' == fid | _ => false
          have hle := count_four_le_of_inj q (tok - 9) f
            (fun c k t => (B.ops c)[k]? = some (.pop fid t))
            (fun c k hlt hfx => by
              dsimp only [f] at hfx
              cases hk : (B.ops c)[k]? with
              | none => rw [hk] at hfx; cases hfx
              | some op0 =>
                rw [hk] at hfx
                cases op0 with
                | pop f' t =>
                  have hf := beq_iff_eq.mp hfx; subst hf
                  exact ⟨t, hpopAll c k t hk hlt, rfl⟩
                | _ => cases hfx)
            (fun c₁ k₁ c₂ k₂ t h1 h2 =>
              hpoUniq c₁ k₁ c₂ k₂ fid t (zeroVec_le _ _) (zeroVec_le _ _) h1 h2)
          have hbp : blockPops B fid q ≤ tok - 9 := by
            unfold blockPops
            rw [countPops_eq_card_lt, countPops_eq_card_lt, countPops_eq_card_lt,
              countPops_eq_card_lt]
            exact hle
          omega
        · omega
      exact blockInv_need_max hnd hinv cid cc ck hckLt hchk.2

private theorem blockInv_pop_need {B : EpochBlock4} (hnd : ∀ c, checkNeedCore B c = true)
    (hpuBnd : ∀ c k f t ia, (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c ≤ k →
      (B.ops c)[k]? = some (.push f t ia) → B.initTok f ≤ t ∧ t < blockPushes B f B.endProg)
    (hpuUniq : ∀ c₁ k₁ c₂ k₂ f t ia₁ ia₂,
      (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c₁ ≤ k₁ → (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c₂ ≤ k₂ →
      (B.ops c₁)[k₁]? = some (.push f t ia₁) → (B.ops c₂)[k₂]? = some (.push f t ia₂) →
      c₁ = c₂ ∧ k₁ = k₂)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) {cid : CoreId} {fid : FifoId} {tok : Nat}
    (hltPu : tok < blockPushes B fid q)
    (hvNextLe : vec4Le (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      (q.set cid (q.get cid + 1)) = true)
    (hchk : (if tok < B.initTok fid then
        vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
          (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      else
        match findPush B fid tok with
        | some (pc, pk) =>
          decide (pk + 1 ≤ ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩).get pc) &&
          vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
            (vec4Max (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
              ((B.need pc).getD (pk + 1) ⟨0, 0, 0, 0⟩))
        | none => false) = true) :
    vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩) (q.set cid (q.get cid + 1)) = true := by
  by_cases hltInit : tok < B.initTok fid
  · simp only [hltInit, ↓reduceIte] at hchk; exact vec4Le_trans hchk hvNextLe
  · simp only [hltInit, ↓reduceIte] at hchk
    cases hfp : findPush B fid tok with
    | none => rw [hfp] at hchk; cases hchk
    | some p =>
      rcases p with ⟨pc, pk⟩
      rw [hfp] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases findPush_sound hfp with ⟨iaP, hpkGet⟩
      have hpkLt : pk < q.get pc := by
        by_cases hge : q.get pc ≤ pk
        · exfalso
          have hpushAll : ∀ c' k' t' ia', (B.ops c')[k']? = some (.push fid t' ia') →
              k' < q.get c' → t' < tok := by
            intro c' k' t' ia' hk' hlt'
            by_cases hgt : tok ≤ t'
            · exfalso
              by_cases heq : t' = tok
              · subst heq
                rcases hpuUniq pc pk c' k' fid t' iaP ia' (zeroVec_le _ _) (zeroVec_le _ _)
                  hpkGet hk' with ⟨rfl, rfl⟩
                omega
              · rcases blockInv_push_down hnd hinv t' ⟨c', k', ia', hk', by omega⟩ tok
                  (by omega) (by omega) with ⟨c1, k1, ia1, hk1, hlt1⟩
                rcases hpuUniq pc pk c1 k1 fid tok iaP ia1 (zeroVec_le _ _) (zeroVec_le _ _)
                  hpkGet hk1 with ⟨rfl, rfl⟩
                omega
            · omega
          let f : CoreId → Nat → Bool := fun c k =>
            match (B.ops c)[k]? with | some (.push f' _ _) => f' == fid | _ => false
          have hle := count_four_le_of_inj q (tok - B.initTok fid) f
            (fun c k t => ∃ ia, (B.ops c)[k]? = some (.push fid (B.initTok fid + t) ia))
            (fun c k hlt hfx => by
              dsimp only [f] at hfx
              cases hk : (B.ops c)[k]? with
              | none => rw [hk] at hfx; cases hfx
              | some op0 =>
                rw [hk] at hfx
                cases op0 with
                | push f' t ia =>
                  have hf := beq_iff_eq.mp hfx; subst hf
                  have hge0 := (hpuBnd c k f' t ia (zeroVec_le _ _) hk).1
                  have hlt0 := hpushAll c k t ia hk hlt
                  exact ⟨t - B.initTok f', by omega, ia, by rw [Nat.add_sub_of_le hge0]⟩
                | _ => cases hfx)
            (fun c₁ k₁ c₂ k₂ t ⟨ia₁, h1⟩ ⟨ia₂, h2⟩ =>
              hpuUniq c₁ k₁ c₂ k₂ fid (B.initTok fid + t) ia₁ ia₂
                (zeroVec_le _ _) (zeroVec_le _ _) h1 h2)
          have hbp : blockPushes B fid q ≤ tok := by
            unfold blockPushes
            rw [countPushes_eq_card_lt, countPushes_eq_card_lt, countPushes_eq_card_lt,
              countPushes_eq_card_lt]
            change B.initTok fid + ((List.range q.e0).filter (f 0)).length +
              ((List.range q.e1).filter (f 1)).length +
              ((List.range q.e2).filter (f 2)).length +
              ((List.range q.e3).filter (f 3)).length ≤ tok
            omega
          omega
        · omega
      exact blockInv_need_max hnd hinv cid pc pk hpkLt hchk.2

private theorem blockInv_evWait_need {B : EpochBlock4} (hnd : ∀ c, checkNeedCore B c = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) {cid : CoreId} {b : Fin 24}
    (hbitTrue : sh.eventBits.getLsbD b.val = true)
    (hvNextLe : vec4Le (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      (q.set cid (q.get cid + 1)) = true)
    (hchk : (if B.initEv1.getLsbD b.val = true then
        allClrsAfter B b cid (q.get cid) &&
        vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
          (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
      else
        decide ((countEvSet B b == 1) = true) &&
        match findEvSet B b with
        | some (sc, sk) =>
          (B.initEv0.getLsbD b.val ||
            match findEvClr B b with
            | some (cc, ck) => decide (ck + 1 ≤ ((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).get cc)
            | none => false) &&
          allClrsOrdForWait B b sc sk cid (q.get cid) &&
          decide (sk + 1 ≤ ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩).get sc) &&
          vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩)
            (vec4Max (((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).set cid (q.get cid + 1))
              ((B.need sc).getD (sk + 1) ⟨0, 0, 0, 0⟩))
        | none => false) = true) :
    vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩) (q.set cid (q.get cid + 1)) = true := by
  cases h1 : B.initEv1.getLsbD b.val
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hchk
    rcases hchk with ⟨hcnt1, hfind⟩
    cases hf : findEvSet B b with
    | none => rw [hf] at hfind; cases hfind
    | some p =>
      rcases p with ⟨sc, sk⟩
      rw [hf] at hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfind
      have hskGet := findEvSet_sound hf
      have hskLt : sk < q.get sc := by
        by_cases hge : q.get sc ≤ sk
        · exfalso
          rcases Bool.or_eq_true_iff.mp hfind.1.1.1 with h0 | hfc
          · have hfalse := (hinv.2.2.2.2 b).2.2.1 h0 fun c k hk => by
              rcases countEvSet_unique hcnt1 hk hskGet with ⟨rfl, rfl⟩; omega
            rw [hfalse] at hbitTrue; cases hbitTrue
          · cases hcl : findEvClr B b with
            | none => rw [hcl] at hfc; cases hfc
            | some pc =>
              rcases pc with ⟨cc, ck⟩
              rw [hcl] at hfc
              have hckLe : ck + 1 ≤ ((B.need cid).getD (q.get cid) ⟨0, 0, 0, 0⟩).get cc :=
                decide_eq_true_eq.mp hfc
              have hckLt : ck < q.get cc := by
                have := (vec4Le_iff _ _).mp (hinv.2.1 cid) cc; omega
              rcases findEvClr_sound hcl with ⟨m, hcm, hmb⟩
              have hfalse := (hinv.2.2.2.2 b).2.2.2 cc ck m hcm hmb hckLt fun c' k' hk' => by
                rcases countEvSet_unique hcnt1 hk' hskGet with ⟨rfl, rfl⟩; exact .inl (by omega)
              rw [hfalse] at hbitTrue; cases hbitTrue
        · omega
      exact blockInv_need_max hnd hinv cid sc sk hskLt hfind.2
  · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hchk; exact vec4Le_trans hchk.2 hvNextLe

/-- Arbitrary-interleaving preservation of `BlockInv` for every `BlockOp`! -/
theorem blockInv_step {B : EpochBlock4} (hchk : checkEpochBlock4 B = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) {cid : CoreId} {op : BlockOp}
    (hget : (B.ops cid)[q.get cid]? = some op) :
    let q' := q.set cid (q.get cid + 1)
    match op with
    | .push fid tok false =>
      (sh.fifos.get fid).writable = true →
      BlockInv B tokVal q'
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (tokVal fid tok)) }
    | .push fid _ true =>
      (sh.fifos.get fid).writable = true →
      ∀ val, BlockInv B (fun f t => if f = fid ∧ t = blockPushes B fid q then val else tokVal f t)
        q' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .pop fid tok =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = tokVal fid tok :: rest) ∧
      BlockInv B tokVal q' { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet b =>
      BlockInv B tokVal q' { sh with eventBits := sh.eventBits ||| (1#24 <<< b.val) }
    | .evClr m =>
      BlockInv B tokVal q' { sh with eventBits := sh.eventBits &&& ~~~m }
    | .evWait b =>
      ((1#32 <<< b.val) &&& sh.aggregatedEvents) ≠ 0#32 →
      BlockInv B tokVal q' sh
    | .halt =>
      cid = 0 ∧ q.get 0 + 1 = (B.ops 0).length ∧ BlockInv B tokVal q' sh := by
  dsimp only
  rcases block_extract_checks hchk with ⟨_, _, hnd, _, hwave⟩
  have ⟨hexPu, hexPo⟩ := blockInv_exact_push_pop hchk hinv
  rcases checkWaveAux_inv B.wave ⟨0, 0, 0, 0⟩ B.initTok (fun _ => 0) B.initEv1 hwave
      (fun fid => by simp [blockPushes, countPushes])
      (fun fid => by simp [blockPops, countPops])
      (fun b hb => .inl hb) with ⟨_, hpuBnd, _, hpuUniq, hpoUniq, _⟩
  have hltLen : q.get cid < (B.ops cid).length := (List.getElem?_eq_some_iff.mp hget).1
  let q' := q.set cid (q.get cid + 1)
  have hqLe : vec4Le q q' = true := (vec4Le_iff q q').mpr fun c => by
    by_cases h : c = cid
    · subst h; rw [vec4_set_get_same]; omega
    · rw [vec4_set_get_ne _ h]; exact Nat.le_refl _
  have hlen' : ∀ c : CoreId, q'.get c ≤ (B.ops c).length := fun c => by
    by_cases h : c = cid
    · subst h; rw [vec4_set_get_same]; omega
    · rw [vec4_set_get_ne _ h]; exact hinv.1 c
  have hndFrom : ∀ (vNext_ok : vec4Le ((B.need cid).getD (q.get cid + 1) ⟨0, 0, 0, 0⟩) q' = true),
      ∀ c : CoreId, vec4Le ((B.need c).getD (q'.get c) ⟨0, 0, 0, 0⟩) q' = true := fun hok c => by
    by_cases h : c = cid
    · subst h; rwa [vec4_set_get_same]
    · rw [vec4_set_get_ne _ h]; exact vec4Le_trans (hinv.2.1 c) hqLe
  have hvNextLe : vec4Le (((B.need cid).getD (q.get cid) ⟨0, 0, 0,
    0⟩).set cid (q.get cid + 1)) q' = true :=
    (vec4Le_iff _ _).mpr fun c => by
      by_cases h : c = cid
      · subst h; rw [vec4_set_get_same, vec4_set_get_same]; exact Nat.le_refl _
      · rw [vec4_set_get_ne _ h, vec4_set_get_ne _ h]
        exact (vec4Le_iff _ _).mp (hinv.2.1 cid) c
  have hncCid := hnd cid
  unfold checkNeedCore at hncCid
  simp only [Bool.and_eq_true] at hncCid
  have hstepChk := List.all_eq_true.mp hncCid.2 (q.get cid) (List.mem_range.mpr hltLen)
  rw [hget] at hstepChk
  have hevPresNoChg := blockInv_evPresNoChg hinv (cid := cid)
  have hfifNoChg :
      (∀ fid, opPushDelta fid op = 0) → (∀ fid, opPopDelta fid op = 0) →
      ∀ fid : FifoId,
        blockPops B fid q' ≤ blockPushes B fid q' ∧
        blockPushes B fid q' ≤ blockPops B fid q' + 9 ∧
        (sh.fifos.get fid).entries =
          ((List.range (blockPushes B fid q')).drop (blockPops B fid q')).map (tokVal fid) :=
    fun hnp hno fid => by
      have hpu : blockPushes B fid q' = blockPushes B fid q := by
        dsimp only [q']; rw [blockPushes_set_succ B fid q cid hget, hnp fid, Nat.add_zero]
      have hpo : blockPops B fid q' = blockPops B fid q := by
        dsimp only [q']; rw [blockPops_set_succ B fid q cid hget, hno fid, Nat.add_zero]
      rw [hpu, hpo]; exact hinv.2.2.2.1 fid
  cases op with
  | push fid tok isAny =>
    simp only [Bool.and_eq_true] at hstepChk
    have htokEq : blockPushes B fid q = tok := hexPu cid fid tok isAny hget
    cases isAny with
    | false =>
      intro hw
      exact ⟨hlen', hndFrom (blockInv_push_need hnd hpoUniq hinv htokEq hw hvNextLe hstepChk.2.2),
        hinv.2.2.1,
        blockInv_push_fifo hinv hget hw (fun _ _ => rfl) (congrArg (tokVal fid) htokEq)
          (fun _ _ _ => rfl),
        hevPresNoChg (fun _ h => by rw [hget] at h; cases h)
          (fun _ h => by rw [hget] at h; cases h)⟩
    | true =>
      intro hw val
      exact ⟨hlen', hndFrom (blockInv_push_need hnd hpoUniq hinv htokEq hw hvNextLe hstepChk.2.2),
        hinv.2.2.1,
        blockInv_push_fifo hinv hget hw
          (fun t ht => ite_eq_right_iff.mpr fun h => absurd h.2 (by omega))
          (ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h)
          (fun f t hf => ite_eq_right_iff.mpr fun h => absurd h.1 hf),
        hevPresNoChg (fun _ h => by rw [hget] at h; cases h)
          (fun _ h => by rw [hget] at h; cases h)⟩
  | pop fid tok =>
    simp only [Bool.and_eq_true] at hstepChk
    intro hr
    have htokEq : blockPops B fid q = tok := hexPo cid fid tok hget
    have ⟨hpoLe, _, hent⟩ := hinv.2.2.2.1 fid
    have hltPu : tok < blockPushes B fid q := by
      cases hent0 : (sh.fifos.get fid).entries with
      | nil => simp [BioFifo.readable, hent0] at hr
      | cons _ _ =>
        have hlenPos : 0 < (sh.fifos.get fid).entries.length := by rw [hent0]; simp
        rw [hent, List.length_map, List.length_drop, List.length_range, htokEq] at hlenPos; omega
    have hentCons : (sh.fifos.get fid).entries =
        tokVal fid tok :: ((List.range (blockPushes B fid q)).drop (tok + 1)).map (tokVal fid) := by
      rw [hent, htokEq, list_range_drop_cons hltPu, List.map_cons]
    refine ⟨⟨_, hentCons⟩, hlen',
      hndFrom (blockInv_pop_need hnd hpuBnd hpuUniq hinv hltPu hvNextLe hstepChk.2.2),
      hinv.2.2.1, fun f => ?_,
      hevPresNoChg (fun _ h => by rw [hget] at h; cases h) (fun _ h => by rw [hget] at h; cases h)⟩
    have ⟨hpoLeF, hpuLe9F, hentF⟩ := hinv.2.2.2.1 f
    have hpu' : blockPushes B f q' = blockPushes B f q := by
      dsimp only [q']; rw [blockPushes_set_succ B f q cid hget]; rfl
    by_cases hf : f = fid
    · subst hf
      have hpo' : blockPops B f q' = blockPops B f q + 1 := by
        dsimp only [q']; rw [blockPops_set_succ B f q cid hget]; simp [opPopDelta]
      rw [hpu', hpo', htokEq, vec4_set_get_same]
      exact ⟨by omega, by omega, by simp [BioFifo.pop, hentCons]⟩
    · have hpo' : blockPops B f q' = blockPops B f q := by
        dsimp only [q']; rw [blockPops_set_succ B f q cid hget]
        simp [opPopDelta, beq_false_of_ne (Ne.symm hf)]
      rw [hpu', hpo', vec4_set_get_ne _ hf]; exact ⟨hpoLeF, hpuLe9F, hentF⟩
  | evSet b =>
    simp only [Bool.and_eq_true] at hstepChk
    exact ⟨hlen', hndFrom (vec4Le_trans hstepChk.2 hvNextLe), hinv.2.2.1,
      hfifNoChg (fun _ => rfl) (fun _ => rfl), blockInv_evSet_bits hnd hinv hget⟩
  | evClr m =>
    simp only [Bool.and_eq_true] at hstepChk
    exact ⟨hlen', hndFrom (vec4Le_trans hstepChk.2.2 hvNextLe), hinv.2.2.1,
      hfifNoChg (fun _ => rfl) (fun _ => rfl), blockInv_evClr_bits hnd hinv hget⟩
  | evWait b =>
    simp only [Bool.and_eq_true] at hstepChk
    intro hnz
    exact ⟨hlen',
      hndFrom (blockInv_evWait_need hnd hinv ((aggregatedEvents_getLsbD sh b).mp hnz) hvNextLe
        hstepChk.2),
      hinv.2.2.1, hfifNoChg (fun _ => rfl) (fun _ => rfl),
      hevPresNoChg (fun _ h => by rw [hget] at h; cases h) (fun _ h => by rw [hget] at h; cases h)⟩
  | halt =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstepChk
    rcases hstepChk.2 with ⟨⟨hcid0, hend⟩, hle⟩
    exact ⟨hcid0, hcid0 ▸ hend,
      ⟨hlen', hndFrom (vec4Le_trans hle hvNextLe), hinv.2.2.1,
       hfifNoChg (fun _ => rfl) (fun _ => rfl),
       hevPresNoChg (fun _ h => by rw [hget] at h; cases h)
         (fun _ h => by rw [hget] at h; cases h)⟩⟩

/-- Universal deadlock-freedom for a single `EpochBlock4`: at any reachable non-terminal
progress `q ≠ B.endProg`, some core `cid` is unblocked! -/
theorem blockInv_progress {B : EpochBlock4} (hchk : checkEpochBlock4 B = true)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) (hne : q ≠ B.endProg) :
    ∃ (cid : CoreId) (op : BlockOp),
      (B.ops cid)[q.get cid]? = some op ∧ bioOpReady (op.toBioIoOp tokVal) sh := by
  rcases block_extract_checks hchk with ⟨_, _, hnd, _, hwave⟩
  have ⟨hexPu, hexPo⟩ := blockInv_exact_push_pop hchk hinv
  have hwi := checkWaveAux_inv B.wave ⟨0, 0, 0, 0⟩ B.initTok (fun _ => 0) B.initEv1 hwave
    (fun fid => by simp [blockPushes, countPushes])
    (fun fid => by simp [blockPops, countPops])
    (fun b hb => .inl hb)
  have hqLeEnd : vec4Le q B.endProg = true :=
    (vec4Le_iff q B.endProg).mpr fun c => by rw [endProg_get]; exact hinv.1 c
  rcases hwi.2.2.2.2.2 q ((vec4Le_iff _ _).mpr fun c => zeroVec_le c _) hqLeEnd hne with
    ⟨cid, op, hget, hready⟩
  refine ⟨cid, op, hget, ?_⟩
  cases op with
  | push fid tok isAny =>
    have htokEq := hexPu cid fid tok isAny hget
    have ⟨hpoLe, _, hent⟩ := hinv.2.2.2.1 fid
    have hlen : (sh.fifos.get fid).entries.length < 9 := by
      rw [hent, List.length_map, List.length_drop, List.length_range, htokEq]
      dsimp only [WaveMinReady] at hready
      omega
    cases isAny <;> simp [BlockOp.toBioIoOp, bioOpReady, BioFifo.writable, bioFifoDepth, hlen]
  | pop fid tok =>
    have htokEq := hexPo cid fid tok hget
    have ⟨_, _, hent⟩ := hinv.2.2.2.1 fid
    have hlen : 0 < (sh.fifos.get fid).entries.length := by
      rw [hent, List.length_map, List.length_drop, List.length_range, htokEq]
      dsimp only [WaveMinReady] at hready
      omega
    have hneNil : (sh.fifos.get fid).entries ≠ [] := fun h0 => by rw [h0] at hlen; cases hlen
    cases hent0 : (sh.fifos.get fid).entries with
    | nil => exact absurd hent0 hneNil
    | cons _ _ => simp [BlockOp.toBioIoOp, bioOpReady, BioFifo.readable, hent0]
  | evWait b =>
    have hnc := hnd cid
    unfold checkNeedCore at hnc
    simp only [Bool.and_eq_true] at hnc
    have hst := List.all_eq_true.mp hnc.2 (q.get cid)
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hget).1)
    rw [hget] at hst
    simp only [Bool.and_eq_true] at hst
    have hbit : sh.eventBits.getLsbD b.val = true := by
      cases h1 : B.initEv1.getLsbD b.val
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hst
        rcases hst.2 with ⟨hcnt1, hfind⟩
        cases hf : findEvSet B b with
        | none => rw [hf] at hfind; cases hfind
        | some p =>
          rcases p with ⟨sc, sk⟩
          rw [hf] at hfind
          simp only [Bool.and_eq_true] at hfind
          have hskGet := findEvSet_sound hf
          dsimp only [WaveMinReady] at hready
          rcases hready with h1' | ⟨c, k, hkSet, hlt⟩
          · rw [h1] at h1'; cases h1'
          · rcases countEvSet_unique hcnt1 hskGet hkSet with ⟨rfl, rfl⟩
            refine (hinv.2.2.2.2 b).2.1 sc sk hskGet hlt fun c' k' m' hk' hm' => ?_
            rcases allClrsOrdForWait_spec hfind.1.1.2 hk' hm' with hpre | hpost
            · exact .inr hpre
            · left
              exact Classical.byContradiction fun hlt' => by
                have hlt'' : k' < q.get c' := by omega
                have hmn := vec4Le_trans (need_mono (hnd c') (a := k') (b :=
                  q.get c') (by omega) (hinv.1 c')) (hinv.2.1 c')
                have := (vec4Le_iff _ _).mp hmn cid
                omega
      · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hst
        refine (hinv.2.2.2.2 b).1 h1 fun c' k' m' hk' hm' => ?_
        have hpost := allClrsAfter_spec hst.2.1 hk' hm'
        exact Classical.byContradiction fun hlt' => by
          have hlt'' : k' < q.get c' := by omega
          have hmn := vec4Le_trans (need_mono (hnd c') (a := k') (b :=
            q.get c') (by omega) (hinv.1 c')) (hinv.2.1 c')
          have := (vec4Le_iff _ _).mp hmn cid
          omega
    exact (aggregatedEvents_getLsbD sh b).mpr hbit
  | evSet _ => trivial
  | evClr _ => trivial
  | halt => trivial

/-- Strict 4-core causal barrier on `B.barrierBit = some b`: once Core 3 completes `B`,
ALL 4 cores have completed `B` (`q = B.endProg`)! -/
theorem blockInv_barrier_exit {B : EpochBlock4} (hchk : checkEpochBlock4 B = true)
    {b : Fin 24} (hbar : B.barrierBit = some b)
    {tokVal : FifoId → Nat → BitVec 32} {q : Vec4 Nat} {sh : BioSharedState}
    (hinv : BlockInv B tokVal q sh) (hc3 : q.get 3 = (B.ops 3).length) :
    q = B.endProg := by
  rcases block_extract_checks hchk with ⟨_, _, hnd, hbc, _⟩
  unfold checkBarrier at hbc
  rw [hbar] at hbc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbc
  have he2 := hbc.2.2
  have he1 := hbc.2.1.2
  have he0 := hbc.2.1.1.2
  have hpos := hbc.1.1.1.2
  have hmn := vec4Le_trans (need_mono (hnd 3) (a := (B.ops 3).length - 1)
    (b := (B.ops 3).length) (by omega) (Nat.le_refl _)) (hc3 ▸ hinv.2.1 3)
  apply vec4_ext
  intro c
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · have hge := (vec4Le_iff _ _).mp hmn 0
    have hle := hinv.1 0
    change ((B.need 3).getD ((B.ops 3).length - 1) ⟨0, 0, 0, 0⟩).e0 ≤ q.get 0 at hge
    rw [he0] at hge
    exact Nat.le_antisymm hle hge
  · have hge := (vec4Le_iff _ _).mp hmn 1
    have hle := hinv.1 1
    change ((B.need 3).getD ((B.ops 3).length - 1) ⟨0, 0, 0, 0⟩).e1 ≤ q.get 1 at hge
    rw [he1] at hge
    exact Nat.le_antisymm hle hge
  · have hge := (vec4Le_iff _ _).mp hmn 2
    have hle := hinv.1 2
    change ((B.need 3).getD ((B.ops 3).length - 1) ⟨0, 0, 0, 0⟩).e2 ≤ q.get 2 at hge
    rw [he2] at hge
    exact Nat.le_antisymm hle hge
  · exact hc3

private theorem maskOfPredAux_getLsbD (f : Fin 24 → Bool) (n : Nat) (b : Fin 24) :
    (maskOfPredAux f n).getLsbD b.val = (decide (b.val < n) && f b) := by
  induction n with
  | zero => simp [maskOfPredAux]
  | succ k ih =>
    unfold maskOfPredAux
    dsimp only
    split
    · next hk =>
      split
      · next hfk =>
        rw [BitVec.getLsbD_or, ih]
        by_cases hbk : b.val = k
        · have hbEq : b = ⟨k, hk⟩ := Fin.ext hbk
          subst hbEq
          simp [hfk, hk]
        · have hne : (⟨k, hk⟩ : Fin 24) ≠ b := fun h => hbk (congrArg Fin.val h).symm
          have hsh : (1#24 <<< k).getLsbD b.val = false := bit24_shift_ne_false hne.symm
          rw [hsh, Bool.or_false]
          have hiff : b.val < k ↔ b.val < k + 1 := by omega
          simp [hiff]
      · next hfk =>
        rw [ih]
        by_cases hbk : b.val = k
        · have hbEq : b = ⟨k, hk⟩ := Fin.ext hbk
          subst hbEq
          have hf0 : f ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hfk
          simp [hf0]
        · have hiff : b.val < k ↔ b.val < k + 1 := by omega
          simp [hiff]
    · next hk =>
      rw [ih]
      have h1 : b.val < k := by omega
      have h2 : b.val < k + 1 := by omega
      simp [h1, h2]

private theorem maskOfPred_getLsbD (f : Fin 24 → Bool) (b : Fin 24) :
    (maskOfPred f).getLsbD b.val = f b := by
  unfold maskOfPred
  rw [maskOfPredAux_getLsbD]
  simp [b.isLt]

/-- Exact exit state of `B` at `q = B.endProg`: FIFO entries match `endTok` shifted tokens,
and `sh.eventBits` satisfies `B.endEv1` (1-bits) and `B.endEv0` (0-bits)! -/
theorem blockInv_end_state {B : EpochBlock4} (_hchk : checkEpochBlock4 B = true)
    {tokVal : FifoId → Nat → BitVec 32} {sh : BioSharedState}
    (hinv : BlockInv B tokVal B.endProg sh) :
    (∀ fid : FifoId,
      (sh.fifos.get fid).entries =
        (List.range (B.endTok fid)).map (fun i => tokVal fid (blockPops B fid B.endProg + i))) ∧
    (∀ b : Fin 24, B.endEv1.getLsbD b.val = true → sh.eventBits.getLsbD b.val = true) ∧
    (∀ b : Fin 24, B.endEv0.getLsbD b.val = true → sh.eventBits.getLsbD b.val = false) := by
  refine ⟨fun fid => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · have ⟨hpoLe, _, hent⟩ := hinv.2.2.2.1 fid
    rw [hent]
    unfold EpochBlock4.endTok
    have hdrop : (List.range (blockPushes B fid B.endProg)).drop (blockPops B fid B.endProg) =
        (List.range (blockPushes B fid B.endProg - blockPops B fid B.endProg)).map
          (blockPops B fid B.endProg + ·) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [hdrop, List.map_map]
    rfl
  · unfold EpochBlock4.endEv1 at hb
    rw [maskOfPred_getLsbD] at hb
    simp only [bitEnd1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
    rcases hb with ⟨h1, hnc⟩ | hset
    · refine (hinv.2.2.2.2 b).1 h1 fun c k m hk hm => ?_
      exfalso
      have hc := clearedMask_get hk hm
      rw [hc] at hnc
      cases hnc
    · cases hf : findEvSet B b with
      | none => rw [hf] at hset; cases hset
      | some p =>
        rcases p with ⟨sc, sk⟩
        rw [hf] at hset
        have hkSet := findEvSet_sound hf
        have hlt : sk < B.endProg.get sc := by
          rw [endProg_get]
          exact (List.getElem?_eq_some_iff.mp hkSet).1
        exact (hinv.2.2.2.2 b).2.1 sc sk hkSet hlt fun c' k' m' hk' hm' =>
          .inr (allClrsBefore_spec hset hk' hm')
  · unfold EpochBlock4.endEv0 at hb
    rw [maskOfPred_getLsbD] at hb
    simp only [bitEnd0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
    rcases hb with ⟨h0, hns⟩ | hcl
    · refine (hinv.2.2.2.2 b).2.2.1 h0 fun c k hk => ?_
      exfalso
      have hs := setMask_get hk
      rw [hs] at hns
      cases hns
    · cases hf : findEvClr B b with
      | none => rw [hf] at hcl; cases hcl
      | some p =>
        rcases p with ⟨cc, ck⟩
        rw [hf] at hcl
        rcases findEvClr_sound hf with ⟨m, hkClr, hm⟩
        have hlt : ck < B.endProg.get cc := by
          rw [endProg_get]
          exact (List.getElem?_eq_some_iff.mp hkClr).1
        exact (hinv.2.2.2.2 b).2.2.2 cc ck m hkClr hm hlt fun c' k' hk' =>
          .inr (allSetsBefore_spec hcl hk')

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
