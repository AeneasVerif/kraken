/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Merge-Products Helpers & Invariant (`Arisca.Proofs.Poly.Poly1MergeHelpers`)

Shared pure range/word-sum invariants, focus lemma, and `MergeProdInv` step lemmas for
`ar_merge_products`. Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-! ## 3. Merge-Products Pure Helpers, Focus Lemma & `MergeProdInv` -/

public theorem strictIncBelow_cur_sub_bp {bx : List (BitVec 32)} {nb n bp cur : Nat}
    (hinc : strictIncBelow bx nb n) (hbp_le : bp ≤ nb) (hcur_n : cur ≤ n)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < cur)
    (hhi : bp < nb → cur ≤ (bx.getD bp 0#32).toNat) :
    bp ≤ cur ∧ cur - bp ≤ n - nb := by
  have h1 : bp ≤ cur := by
    cases bp with
    | zero => exact Nat.zero_le _
    | succ bp' =>
      have hinc_k : ∀ k, k ≤ bp' → k ≤ (bx.getD k 0#32).toNat := by
        intro k hk; induction k with
        | zero => exact Nat.zero_le _
        | succ k ih => have := ih (by omega); have := hinc.2 k (by omega); omega
      have := hlo bp' (Nat.lt_succ_self bp'); have := hinc_k bp' (le_refl _); omega
  have h2 : cur + (nb - bp) ≤ n := by
    by_cases hbp_lt : bp < nb
    · have hgap : ∀ d, bp + d < nb →
          (bx.getD bp 0#32).toNat + d ≤ (bx.getD (bp + d) 0#32).toNat := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          have h1 := ih (by omega); have h2 := hinc.2 (bp + d) (by omega)
          rw [Nat.add_assoc] at h2; omega
      have hd := hgap (nb - 1 - bp) (by omega); have htop := hinc.1 (nb - 1) (by omega)
      have hbase := hhi hbp_lt; rw [show bp + (nb - 1 - bp) = nb - 1 by omega] at hd; omega
    · rw [show nb - bp = 0 by omega]; exact hcur_n
  exact ⟨h1, by omega⟩

public theorem tqMem_merge_focus (s : ArCtxState)
    (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2) :
    let srcPool := if s.pc.toNat = 0 then pool0 else pool1
    let srcTm := if s.tc.toNat = 0 then tm0 else tm1
    let srcTs := if s.tc.toNat = 0 then ts0 else ts1
    let srcTl := if s.tc.toNat = 0 then tl0 else tl1
    let srcTh := if s.tc.toNat = 0 then th0 else th1
    let dstTm0 := if s.tc.toNat = 0 then tm1 else tm0
    let dstTs0 := if s.tc.toNat = 0 then ts1 else ts0
    let dstTl0 := if s.tc.toNat = 0 then tl1 else tl0
    let dstTh0 := if s.tc.toNat = 0 then th1 else th0
    ∃ rest : Mem 64 → Prop,
      (tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip =
        (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
         array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
         array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆ array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
         array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
         array (t := i32) (s.tm.getD (1 - s.tc.toNat) 0#64) dstTm0 ⋆
         array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dstTs0 ⋆
         array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dstTl0 ⋆
         array64 (s.th.getD (1 - s.tc.toNat) 0#64) dstTh0 ⋆
         array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
         array (t := i32) s.ix ix ⋆ array (t := i32) s.bx bx ⋆ rest)) ∧
      (∀ (s' : ArCtxState) (dstTm : List (BitVec 32)) (dstTs dstTl dstTh : List (BitVec 64)),
        s'.tm = s.tm → s'.ts = s.ts → s'.tl = s.tl → s'.th = s.th → s'.pool = s.pool →
        s'.qm = s.qm → s'.qs = s.qs → s'.ql = s.ql → s'.qh = s.qh →
        s'.ix = s.ix → s'.ix2 = s.ix2 → s'.bx = s.bx → s'.vq_off = s.vq_off →
        s'.vq = s.vq → s'.vq_skip = s.vq_skip →
        dstTm.length = dstTm0.length → dstTs.length = dstTs0.length →
        dstTl.length = dstTl0.length → dstTh.length = dstTh0.length →
        tMem s' (if s.tc.toNat = 0 then tm0 else dstTm) (if s.tc.toNat = 0 then dstTm else tm1)
            (if s.tc.toNat = 0 then ts0 else dstTs) (if s.tc.toNat = 0 then tl0 else dstTl)
            (if s.tc.toNat = 0 then th0 else dstTh) (if s.tc.toNat = 0 then dstTs else ts1)
            (if s.tc.toNat = 0 then dstTl else tl1) (if s.tc.toNat = 0 then dstTh else th1)
            pool0 pool1 ⋆ qMem s' qm qs ql qh ix ix2 bx vqOff vq vqSkip =
          (array (t := i32) (s.pool.getD s.pc.toNat 0#64) srcPool ⋆
           array (t := i32) (s.tm.getD s.tc.toNat 0#64) srcTm ⋆
           array64 (s.ts.getD s.tc.toNat 0#64) srcTs ⋆ array64 (s.tl.getD s.tc.toNat 0#64) srcTl ⋆
           array64 (s.th.getD s.tc.toNat 0#64) srcTh ⋆
           array (t := i32) (s.tm.getD (1 - s.tc.toNat) 0#64) dstTm ⋆
           array64 (s.ts.getD (1 - s.tc.toNat) 0#64) dstTs ⋆
           array64 (s.tl.getD (1 - s.tc.toNat) 0#64) dstTl ⋆
           array64 (s.th.getD (1 - s.tc.toNat) 0#64) dstTh ⋆
           array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
           array (t := i32) s.ix ix ⋆ array (t := i32) s.bx bx ⋆ rest)) := by
  have hpc' : s.pc = 0#32 ∨ s.pc = 1#32 := bv32_lt2_cases hpc
  have htc' : s.tc = 0#32 ∨ s.tc = 1#32 := bv32_lt2_cases htc
  have hu := arrayPad_u32_unfold
  rcases hpc' with h0 | h1 <;> rcases htc' with ht0 | ht1
  · refine ⟨arrayPad i32 (s.pool.getD 1 0#64) pool1 ⋆ u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆
      u32PadTail (s.tm.getD 0 0#64) tm0.length ⋆ u32PadTail (s.tm.getD 1 0#64) tm1.length ⋆
      u32PadTail s.qm qm.length ⋆ u32PadTail s.ix ix.length ⋆ arrayPad i32 s.ix2 ix2 ⋆
      u32PadTail s.bx bx.length ⋆ arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆
      arrayPad i8 s.vq_skip vqSkip,
      by simp only [tMem, qMem, h0, ht0, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_zero, ↓reduceIte, hu]; sep_perm,
      fun s' dTm dTs dTl dTh htm hts htl hth hpool hqm hqs hql hqh hix hix2 hbx hvqo hvq hvqs
        hdt1 _ _ _ => by
        simp only [tMem, qMem, h0, ht0, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_zero, ↓reduceIte, hu, htm, hts, htl, hth, hpool, hqm, hqs, hql, hqh, hix, hix2,
          hbx, hvqo, hvq, hvqs, hdt1]; sep_perm⟩
  · refine ⟨arrayPad i32 (s.pool.getD 1 0#64) pool1 ⋆ u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆
      u32PadTail (s.tm.getD 1 0#64) tm1.length ⋆ u32PadTail (s.tm.getD 0 0#64) tm0.length ⋆
      u32PadTail s.qm qm.length ⋆ u32PadTail s.ix ix.length ⋆ arrayPad i32 s.ix2 ix2 ⋆
      u32PadTail s.bx bx.length ⋆ arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆
      arrayPad i8 s.vq_skip vqSkip,
      by simp only [tMem, qMem, h0, ht1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_self, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; sep_perm,
      fun s' dTm dTs dTl dTh htm hts htl hth hpool hqm hqs hql hqh hix hix2 hbx hvqo hvq hvqs
        hdt1 _ _ _ => by
        simp only [tMem, qMem, h0, ht1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_self, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts, htl, hth, hpool,
          hqm, hqs, hql, hqh, hix, hix2, hbx, hvqo, hvq, hvqs, hdt1]; sep_perm⟩
  · refine ⟨arrayPad i32 (s.pool.getD 0 0#64) pool0 ⋆ u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆
      u32PadTail (s.tm.getD 0 0#64) tm0.length ⋆ u32PadTail (s.tm.getD 1 0#64) tm1.length ⋆
      u32PadTail s.qm qm.length ⋆ u32PadTail s.ix ix.length ⋆ arrayPad i32 s.ix2 ix2 ⋆
      u32PadTail s.bx bx.length ⋆ arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆
      arrayPad i8 s.vq_skip vqSkip,
      by simp only [tMem, qMem, h1, ht0, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_zero, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; sep_perm,
      fun s' dTm dTs dTl dTh htm hts htl hth hpool hqm hqs hql hqh hix hix2 hbx hvqo hvq hvqs
        hdt1 _ _ _ => by
        simp only [tMem, qMem, h1, ht0, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_zero, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts, htl, hth, hpool,
          hqm, hqs, hql, hqh, hix, hix2, hbx, hvqo, hvq, hvqs, hdt1]; sep_perm⟩
  · refine ⟨arrayPad i32 (s.pool.getD 0 0#64) pool0 ⋆ u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆
      u32PadTail (s.tm.getD 1 0#64) tm1.length ⋆ u32PadTail (s.tm.getD 0 0#64) tm0.length ⋆
      u32PadTail s.qm qm.length ⋆ u32PadTail s.ix ix.length ⋆ arrayPad i32 s.ix2 ix2 ⋆
      u32PadTail s.bx bx.length ⋆ arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆
      arrayPad i8 s.vq_skip vqSkip,
      by simp only [tMem, qMem, h1, ht1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_self, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu]; sep_perm,
      fun s' dTm dTs dTl dTh htm hts htl hth hpool hqm hqs hql hqh hix hix2 hbx hvqo hvq hvqs
        hdt1 _ _ _ => by
        simp only [tMem, qMem, h1, ht1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          Nat.sub_self, show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, hu, htm, hts, htl, hth, hpool,
          hqm, hqs, hql, hqh, hix, hix2, hbx, hvqo, hvq, hvqs, hdt1]; sep_perm⟩

@[expose] public def tailWordSum (pool tm : List (BitVec 32)) (lo n : Nat) : Nat :=
  (List.range (n - lo)).foldl
    (fun acc d => acc + ((pool.getD (tm.getD (lo + d) 0#32).toNat 0#32).toNat + 1)) 0

@[expose] public def tailQWordSum (pool qm ix : List (BitVec 32)) (pi k : Nat) : Nat :=
  (List.range (k - pi)).foldl
    (fun acc d =>
      acc + ((pool.getD (qm.getD (ix.getD (pi + d) 0#32).toNat 0#32).toNat 0#32).toNat + 1)) 0

private theorem list_range_foldl_split (f : Nat → Nat) (a b : Nat) :
    (List.range (a + 1)).foldl (fun acc i => acc + f (b + i)) 0 =
      f b + (List.range a).foldl (fun acc i => acc + f (b + 1 + i)) 0 := by
  induction a with
  | zero => simp [List.range_succ, Nat.add_zero]
  | succ a ih =>
    rw [Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show b + (a + 1) = b + 1 + a by omega]
    omega

private theorem list_range_foldl_congr {α : Type} (f g : Nat → α) (add : α → α → α)
    (init : α) (n : Nat) (h : ∀ i < n, f i = g i) :
    (List.range n).foldl (fun acc i => add acc (f i)) init =
      (List.range n).foldl (fun acc i => add acc (g i)) init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem tailWordSum_split {pool tm : List (BitVec 32)} {lo n : Nat} (hlo : lo < n) :
    tailWordSum pool tm lo n =
      ((pool.getD (tm.getD lo 0#32).toNat 0#32).toNat + 1) + tailWordSum pool tm (lo + 1) n := by
  dsimp only [tailWordSum]; rw [show n - lo = (n - (lo + 1)) + 1 by omega]
  exact list_range_foldl_split
    (fun idx => (pool.getD (tm.getD idx 0#32).toNat 0#32).toNat + 1) (n - (lo + 1)) lo

private theorem tailQWordSum_split {pool qm ix : List (BitVec 32)} {pi k : Nat} (hpi : pi < k) :
    tailQWordSum pool qm ix pi k =
      ((pool.getD (qm.getD (ix.getD pi 0#32).toNat 0#32).toNat 0#32).toNat + 1) +
        tailQWordSum pool qm ix (pi + 1) k := by
  dsimp only [tailQWordSum]; rw [show k - pi = (k - (pi + 1)) + 1 by omega]
  exact list_range_foldl_split
    (fun idx => (pool.getD (qm.getD (ix.getD idx 0#32).toNat 0#32).toNat 0#32).toNat + 1)
    (k - (pi + 1)) pi

private theorem polyEval_set_eq {nOut : Nat} {σ : Nat → Bool}
    {pool dstTm : List (BitVec 32)} {dstTl dstTh : List (BitVec 64)}
    {o : Nat} (ho : o < dstTm.length) (hol : o < dstTl.length) (hoh : o < dstTh.length)
    (mOff : BitVec 32) (l h : BitVec 64) :
    polyEval nOut σ pool (dstTm.set o mOff) (dstTl.set o l) (dstTh.set o h) (o + 1) =
      polyEval nOut σ pool dstTm dstTl dstTh o +
        (if monoValL σ (symListAt pool mOff.toNat) then coeff128 nOut l h else 0#nOut) := by
  rw [polyEval, polyEvalRange_succ]
  have heq : polyEvalRange nOut σ pool (dstTm.set o mOff) (dstTl.set o l) (dstTh.set o h) 0 o =
      polyEval nOut σ pool dstTm dstTl dstTh o := by
    dsimp only [polyEval, polyEvalRange]
    refine list_range_foldl_congr _ _ (· + ·) 0#nOut o (fun t ht => ?_)
    simp only [termEval, Nat.zero_add]
    rw [getD_set_eq dstTm 0#32 mOff ho, getD_set_eq dstTl 0#64 l hol,
      getD_set_eq dstTh 0#64 h hoh]
    simp [show t ≠ o by omega]
  rw [heq]; congr 1
  simp only [termEval, Nat.zero_add, getD_set_eq dstTm 0#32 mOff ho,
    getD_set_eq dstTl 0#64 l hol, getD_set_eq dstTh 0#64 h hoh, ↓reduceIte]

private theorem nonBxRangeSum_copy_step {nOut : Nat} {σ : Nat → Bool}
    {srcPool srcTm bx : List (BitVec 32)} {srcTl srcTh : List (BitVec 64)}
    {nb n cur bp : Nat}
    (hinc : strictIncBelow bx nb n) (hnb : nb ≤ bx.length) (hbp_le : bp ≤ nb)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < cur)
    (hhi : bp < nb → cur ≤ (bx.getD bp 0#32).toNat)
    (hne : ¬ (bp < nb ∧ (bx.getD bp 0#32).toNat = cur)) :
    nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 (cur + 1) =
      nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 cur +
        termEval nOut σ srcPool srcTm srcTl srcTh cur := by
  rw [nonBxRangeSum_succ, Nat.zero_add, strictIncBelow.any_eq hinc hnb hbp_le hlo hhi]
  by_cases hbp : bp < nb
  · have hne' : (bx.getD bp 0#32).toNat ≠ cur := fun h => hne ⟨hbp, h⟩
    rw [beq_false_of_ne hne']; simp [hbp]
  · simp [hbp]

private theorem nonBxRangeSum_skip_bx {nOut : Nat} {σ : Nat → Bool}
    {srcPool srcTm bx : List (BitVec 32)} {srcTl srcTh : List (BitVec 64)}
    {nb n e bp : Nat}
    (hinc : strictIncBelow bx nb n) (hnb : nb ≤ bx.length) (hbp_lt : bp < nb)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < e) (heq : (bx.getD bp 0#32).toNat = e) :
    nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 (e + 1) =
      nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 e := by
  have hany : (bx.take nb).any (fun x => x.toNat == e) = true := by
    rw [strictIncBelow.any_eq hinc hnb (le_of_lt hbp_lt) hlo (fun _ => le_of_eq heq.symm)]
    rw [beq_iff_eq.mpr heq]; simp [hbp_lt]
  rw [nonBxRangeSum_succ, Nat.zero_add, hany]; simp

private theorem merge_cadd_eval_step {nOut : Nat} {σ : Nat → Bool}
    {srcPool srcTm qm bx ixS dTm : List (BitVec 32)}
    {srcTl srcTh qlS qhS dTl dTh : List (BitVec 64)}
    {nl nh : BitVec 64} {nb n bp pi o j : Nat}
    (hsym : symListAt srcPool (srcTm.getD j 0#32).toNat =
      symListAt srcPool (qm.getD (ixS.getD pi 0#32).toNat 0#32).toNat)
    (ho : o < dTm.length) (hol : o < dTl.length) (hoh : o < dTh.length)
    (hinc : strictIncBelow bx nb n) (hnb : nb ≤ bx.length) (hbp_le : bp ≤ nb)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < j)
    (hhi : bp < nb → j ≤ (bx.getD bp 0#32).toNat)
    (hne : ¬ (bp < nb ∧ (bx.getD bp 0#32).toNat = j))
    (hcadd : coeff128 nOut nl nh = coeff128 nOut (srcTl.getD j 0#64) (srcTh.getD j 0#64) +
      coeff128 nOut (qlS.getD (ixS.getD pi 0#32).toNat 0#64)
        (qhS.getD (ixS.getD pi 0#32).toNat 0#64))
    (hcur : polyEval nOut σ srcPool dTm dTl dTh o =
      nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 j +
        polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi) :
    (if nl ≠ 0#64 ∨ nh ≠ 0#64 then
      polyEval nOut σ srcPool (dTm.set o (srcTm.getD j 0#32)) (dTl.set o nl) (dTh.set o nh) (o + 1)
     else polyEval nOut σ srcPool dTm dTl dTh o) =
      nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 (j + 1) +
        polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 (pi + 1) := by
  rw [nonBxRangeSum_copy_step hinc hnb hbp_le hlo hhi hne, polyEvalIdxOf_succ, Nat.zero_add]
  have hterm : termEval nOut σ srcPool srcTm srcTl srcTh j +
      termEval nOut σ srcPool qm qlS qhS (ixS.getD pi 0#32).toNat =
      if monoValL σ (symListAt srcPool (srcTm.getD j 0#32).toNat) then coeff128 nOut nl nh
      else 0#nOut := by
    simp only [termEval, ← hsym]
    cases monoValL σ (symListAt srcPool (srcTm.getD j 0#32).toNat)
    · simp
    · simp [hcadd]
  have hrhs : nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 j +
      termEval nOut σ srcPool srcTm srcTl srcTh j +
      (polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi +
        termEval nOut σ srcPool qm qlS qhS (ixS.getD pi 0#32).toNat) =
      polyEval nOut σ srcPool dTm dTl dTh o +
        (if monoValL σ (symListAt srcPool (srcTm.getD j 0#32).toNat) then coeff128 nOut nl nh
         else 0#nOut) := by
    rw [← hterm, hcur]; ac_rfl
  rw [hrhs]
  by_cases hnz : nl ≠ 0#64 ∨ nh ≠ 0#64
  · simp only [hnz, ↓reduceIte, polyEval_set_eq ho hol hoh]
  · have hl0 : nl = 0#64 := Classical.byContradiction (fun h => hnz (Or.inl h))
    have hh0 : nh = 0#64 := Classical.byContradiction (fun h => hnz (Or.inr h))
    simp only [hnz]; simp [hl0, hh0, coeff128]

public theorem tailWordSum_zero (pool tm : List (BitVec 32)) (n : Nat) :
    tailWordSum pool tm 0 n = monoTotalWords pool tm n := by
  simp [tailWordSum, monoTotalWords]

public theorem tailWordSum_nil (pool tm : List (BitVec 32)) (n : Nat) :
    tailWordSum pool tm n n = 0 := by
  simp [tailWordSum]

public theorem tailQWordSum_nil (pool qm ix : List (BitVec 32)) (k : Nat) :
    tailQWordSum pool qm ix k k = 0 := by
  simp [tailQWordSum]

public theorem tailQWordSum_zero_le {pool qm ix : List (BitVec 32)} {k qn : Nat}
    (hnd : ((List.range k).map (fun p => (ix.getD p 0#32).toNat)).Nodup)
    (hlt : ∀ p < k, (ix.getD p 0#32).toNat < qn) :
    tailQWordSum pool qm ix 0 k ≤ monoTotalWords pool qm qn := by
  simpa [tailQWordSum] using monoTotalWords_le_of_nodup hnd hlt

private theorem monoTotalWords_set_eq {pool dstTm : List (BitVec 32)} {o : Nat}
    (ho : o < dstTm.length) (mOff : BitVec 32) :
    monoTotalWords pool (dstTm.set o mOff) (o + 1) =
      monoTotalWords pool dstTm o + ((pool.getD mOff.toNat 0#32).toNat + 1) := by
  dsimp only [monoTotalWords]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have heq : (List.range o).foldl (fun acc i =>
      acc + ((pool.getD ((dstTm.set o mOff).getD i 0#32).toNat 0#32).toNat + 1)) 0 =
      (List.range o).foldl (fun acc i =>
        acc + ((pool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1)) 0 := by
    refine list_range_foldl_congr _ _ (· + ·) 0 o (fun t ht => ?_)
    rw [getD_set_eq dstTm 0#32 mOff ho]; simp [show t ≠ o by omega]
  rw [heq, getD_set_eq dstTm 0#32 mOff ho]; simp

public theorem merge_bx_all_visited {bx : List (BitVec 32)} {nb n bp : Nat}
    (hinc : strictIncBelow bx nb n) (hbp_le : bp ≤ nb)
    (hhi : bp < nb → n ≤ (bx.getD bp 0#32).toNat) : bp = nb := by
  by_cases hbp : bp < nb
  · have h1 := hhi hbp; have h2 := hinc.1 bp hbp; omega
  · omega

@[expose] public def MergeProdInv (_n tn qn nb k nOut ptop : Nat)
    (srcPool srcTm qm ixS bx : List (BitVec 32)) (srcTl srcTh qlS qhS : List (BitVec 64))
    (dTmPtr dTsPtr dTlPtr dThPtr : BitVec 64) (dTmLen dTsLen dTlLen dThLen : Nat)
    (Rro : Mem 64 → Prop) (pi cur bp o : Nat) (mL : Mem 64) : Prop :=
  ∃ (dTm : List (BitVec 32)) (dTs dTl dTh : List (BitVec 64)),
    dTm.length = dTmLen ∧ dTs.length = dTsLen ∧ dTl.length = dTlLen ∧ dTh.length = dThLen ∧
    pi ≤ k ∧ bp ≤ nb ∧ cur ≤ tn ∧ o ≤ cur - bp + pi ∧
    (∀ p < bp, (bx.getD p 0#32).toNat < cur) ∧
    (bp < nb → cur ≤ (bx.getD bp 0#32).toNat) ∧
    (∀ t < o, MonoSliceOk srcPool (dTm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (dTm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    (∀ t < o, MonoSorted srcPool (dTm.getD t 0#32).toNat) ∧
    SigOk srcPool dTm dTs o ∧
    monoTotalWords srcPool dTm o + tailWordSum srcPool srcTm cur tn +
        tailQWordSum srcPool qm ixS pi k ≤
      monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k ∧
    (∀ t < o, (∃ idx < tn, dTm.getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < qn, dTm.getD t 0#32 = qm.getD qidx 0#32)) ∧
    (∀ σ : Nat → Bool,
      polyEval nOut σ srcPool dTm dTl dTh o =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 cur +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi) ∧
    (array (t := i32) dTmPtr dTm ⋆ array64 dTsPtr dTs ⋆
      array64 dTlPtr dTl ⋆ array64 dThPtr dTh ⋆ Rro) mL

public theorem merge_copy_step {n tn qn nb k nOut ptop pi cur bp o : Nat}
    {srcPool srcTm qm ixS bx dTm : List (BitVec 32)}
    {srcTs srcTl srcTh qlS qhS dTs dTl dTh : List (BitVec 64)}
    {dTmPtr dTsPtr dTlPtr dThPtr : BitVec 64} {dTmLen dTsLen dTlLen dThLen : Nat}
    {Rro : Mem 64 → Prop} {m' : Mem 64}
    (hinc : strictIncBelow bx nb tn) (hnb : nb ≤ bx.length)
    (hTmOk : ∀ t < tn, MonoSliceOk srcPool (srcTm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (srcTm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hTmSorted : ∀ t < tn, MonoSorted srcPool (srcTm.getD t 0#32).toNat)
    (hTmSig : SigOk srcPool srcTm srcTs tn)
    (hdTm : dTm.length = dTmLen) (hdTs : dTs.length = dTsLen)
    (hdTl : dTl.length = dTlLen) (hdTh : dTh.length = dThLen)
    (hpi : pi ≤ k) (hbp : bp ≤ nb) (hcur1 : cur + 1 ≤ tn)
    (ho_le : o ≤ cur - bp + pi) (ho_len : o < dTm.length)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < cur)
    (hhi : bp < nb → cur + 1 ≤ (bx.getD bp 0#32).toNat)
    (hOk : ∀ t < o, MonoSliceOk srcPool (dTm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (dTm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ t < o, MonoSorted srcPool (dTm.getD t 0#32).toNat)
    (hSig : SigOk srcPool dTm dTs o)
    (hwords : monoTotalWords srcPool dTm o + tailWordSum srcPool srcTm cur tn +
      tailQWordSum srcPool qm ixS pi k ≤
      monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k)
    (hSrcT : ∀ t < o, (∃ idx < tn, dTm.getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < qn, dTm.getD t 0#32 = qm.getD qidx 0#32))
    (heval : ∀ σ : Nat → Bool,
      polyEval nOut σ srcPool dTm dTl dTh o =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 cur +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi)
    {nv_m : BitVec 32} {nv_s nv_l nv_h : BitVec 64}
    (hvm : nv_m = srcTm.getD cur 0#32) (hvs : nv_s = srcTs.getD cur 0#64)
    (hvl : nv_l = srcTl.getD cur 0#64) (hvh : nv_h = srcTh.getD cur 0#64)
    (hos : o < dTs.length) (hol : o < dTl.length) (hoh : o < dTh.length)
    (hm' : (array (t := i32) dTmPtr (dTm.set o nv_m) ⋆ array64 dTsPtr (dTs.set o nv_s) ⋆
      array64 dTlPtr (dTl.set o nv_l) ⋆ array64 dThPtr (dTh.set o nv_h) ⋆ Rro) m') :
    MergeProdInv n tn qn nb k nOut ptop srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
      dTmPtr dTsPtr dTlPtr dThPtr dTmLen dTsLen dTlLen dThLen Rro
      pi (cur + 1) bp (o + 1) m' := by
  have hcur_lt : cur < tn := by omega
  have hne : ¬(bp < nb ∧ (bx.getD bp 0#32).toNat = cur) := fun ⟨h1, h2⟩ => by
    have := hhi h1; omega
  have hlo' : ∀ p < bp, (bx.getD p 0#32).toNat < cur + 1 := fun p hp =>
    Nat.lt_trans (hlo p hp) (Nat.lt_succ_self _)
  have hbp_le_cur : bp ≤ cur := (strictIncBelow_cur_sub_bp hinc hbp (by omega) hlo
    (fun h => Nat.le_of_lt (by have := hhi h; omega))).1
  have hOk' : ∀ t < o + 1, MonoSliceOk srcPool ((dTm.set o nv_m).getD t 0#32).toNat ptop ∧
      (srcPool.getD ((dTm.set o nv_m).getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32 := by
    intro t ht; rw [getD_set_eq dTm 0#32 nv_m ho_len]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte, hvm]; exact hTmOk cur hcur_lt
    · simp only [hto, ↓reduceIte]; exact hOk t (by omega)
  have hSorted' : ∀ t < o + 1, MonoSorted srcPool ((dTm.set o nv_m).getD t 0#32).toNat := by
    intro t ht; rw [getD_set_eq dTm 0#32 nv_m ho_len]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte, hvm]; exact hTmSorted cur hcur_lt
    · simp only [hto, ↓reduceIte]; exact hSorted t (by omega)
  have hSig' : SigOk srcPool (dTm.set o nv_m) (dTs.set o nv_s) (o + 1) := by
    intro t ht x hx
    rw [getD_set_eq dTm 0#32 nv_m ho_len] at hx
    rw [getD_set_eq dTs 0#64 nv_s hos]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte, hvm, hvs] at hx ⊢; exact hTmSig cur hcur_lt x hx
    · simp only [hto, ↓reduceIte] at hx ⊢; exact hSig t (by omega) x hx
  have hwords' : monoTotalWords srcPool (dTm.set o nv_m) (o + 1) +
      tailWordSum srcPool srcTm (cur + 1) tn + tailQWordSum srcPool qm ixS pi k ≤
      monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k := by
    rw [monoTotalWords_set_eq ho_len nv_m, hvm]
    rw [tailWordSum_split hcur_lt] at hwords; omega
  have hSrcT' : ∀ t < o + 1,
      (∃ idx < tn, (dTm.set o nv_m).getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < qn, (dTm.set o nv_m).getD t 0#32 = qm.getD qidx 0#32) := by
    intro t ht; rw [getD_set_eq dTm 0#32 nv_m ho_len]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte, hvm]; exact Or.inl ⟨cur, hcur_lt, rfl⟩
    · simp only [hto, ↓reduceIte]; exact hSrcT t (by omega)
  have heval' : ∀ σ : Nat → Bool,
      polyEval nOut σ srcPool (dTm.set o nv_m) (dTl.set o nv_l) (dTh.set o nv_h) (o + 1) =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 (cur + 1) +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi := fun σ => by
    rw [polyEval_set_eq ho_len hol hoh, nonBxRangeSum_copy_step hinc hnb hbp hlo
      (fun h => Nat.le_of_lt (by have := hhi h; omega)) hne, hvm, hvl, hvh, heval σ]
    simp only [termEval]; ac_rfl
  exact ⟨dTm.set o nv_m, dTs.set o nv_s, dTl.set o nv_l, dTh.set o nv_h,
    by simp [hdTm], by simp [hdTs], by simp [hdTl], by simp [hdTh],
    hpi, hbp, hcur1, by omega, hlo', hhi, hOk', hSorted', hSig', hwords', hSrcT', heval', hm'⟩

public theorem merge_skip_bx_step {n tn qn nb k nOut ptop pi e j bp o : Nat}
    {srcPool srcTm qm ixS bx : List (BitVec 32)} {srcTl srcTh qlS qhS : List (BitVec 64)}
    {dTmPtr dTsPtr dTlPtr dThPtr : BitVec 64} {dTmLen dTsLen dTlLen dThLen : Nat}
    {Rro : Mem 64 → Prop} {m' : Mem 64}
    (hinc : strictIncBelow bx nb tn) (hnb : nb ≤ bx.length) (hj_tn : j ≤ tn)
    (he_j : e ≤ j)
    (hinv : MergeProdInv n tn qn nb k nOut ptop srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
      dTmPtr dTsPtr dTlPtr dThPtr dTmLen dTsLen dTlLen dThLen Rro pi e bp o m')
    (hlt_arm : e < j → bp < nb ∧ (bx.getD bp 0#32).toNat = e) :
    let cur' := if e < j then e + 1 else j
    let bp' := if e < j then bp + 1 else bp
    MergeProdInv n tn qn nb k nOut ptop srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
      dTmPtr dTsPtr dTlPtr dThPtr dTmLen dTsLen dTlLen dThLen Rro pi cur' bp' o m' := by
  obtain ⟨dTm, dTs, dTl, dTh, h1, h2, h3, h4, hpi, hbp, he_tn, ho_le, hlo, hhi,
    hOk, hSorted, hSig, hwords, hSrcT, heval, hm'⟩ := hinv
  by_cases hej : e < j
  · simp only [hej, ↓reduceIte]
    obtain ⟨hbp_lt, hbx_eq⟩ := hlt_arm hej
    have hlo' : ∀ p < bp + 1, (bx.getD p 0#32).toNat < e + 1 := by
      intro p hp
      by_cases hpbp : p = bp
      · rw [hpbp, hbx_eq]; exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hlo p (by omega)) (Nat.lt_succ_self _)
    have hhi' : bp + 1 < nb → e + 1 ≤ (bx.getD (bp + 1) 0#32).toNat := by
      intro hlt; have := hinc.2 bp hlt; omega
    have hbp_le_e : bp ≤ e := (strictIncBelow_cur_sub_bp hinc hbp he_tn hlo hhi).1
    have hskip : ∀ σ : Nat → Bool,
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 (e + 1) =
          nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 e := fun σ =>
      nonBxRangeSum_skip_bx (nOut := nOut) (σ := σ) (srcPool := srcPool)
        (srcTm := srcTm) (srcTl := srcTl) (srcTh := srcTh) hinc hnb hbp_lt hlo hbx_eq
    have hwords' : monoTotalWords srcPool dTm o + tailWordSum srcPool srcTm (e + 1) tn +
        tailQWordSum srcPool qm ixS pi k ≤
        monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k := by
      rw [tailWordSum_split (by omega : e < tn)] at hwords; omega
    exact ⟨dTm, dTs, dTl, dTh, h1, h2, h3, h4, hpi, by omega, by omega, by omega,
      hlo', hhi', hOk, hSorted, hSig, hwords', hSrcT, fun σ => by rw [hskip σ]; exact heval σ, hm'⟩
  · have heeq : e = j := by omega
    subst heeq; simp only [Nat.lt_irrefl, ↓reduceIte]
    exact ⟨dTm, dTs, dTl, dTh, h1, h2, h3, h4, hpi, hbp, he_tn, ho_le, hlo, hhi,
      hOk, hSorted, hSig, hwords, hSrcT, heval, hm'⟩

public theorem merge_cadd_step {n tn qn nb k nOut ptop pi j bp o : Nat}
    {srcPool srcTm qm ixS bx dTm : List (BitVec 32)}
    {srcTs srcTl srcTh qlS qhS dTs dTl dTh : List (BitVec 64)}
    {dTmPtr dTsPtr dTlPtr dThPtr : BitVec 64} {dTmLen dTsLen dTlLen dThLen : Nat}
    {Rro : Mem 64 → Prop} {nl nh : BitVec 64} {ns : BitVec 64} {m' : Mem 64}
    (hinc : strictIncBelow bx nb tn) (hnb : nb ≤ bx.length)
    (hTmOk : ∀ t < tn, MonoSliceOk srcPool (srcTm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (srcTm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hTmSorted : ∀ t < tn, MonoSorted srcPool (srcTm.getD t 0#32).toNat)
    (hTmSig : SigOk srcPool srcTm srcTs tn)
    (hsym : symListAt srcPool (srcTm.getD j 0#32).toNat =
      symListAt srcPool (qm.getD (ixS.getD pi 0#32).toNat 0#32).toNat)
    (hcadd : coeff128 nOut nl nh = coeff128 nOut (srcTl.getD j 0#64) (srcTh.getD j 0#64) +
      coeff128 nOut (qlS.getD (ixS.getD pi 0#32).toNat 0#64)
        (qhS.getD (ixS.getD pi 0#32).toNat 0#64))
    (hne : ¬(bp < nb ∧ (bx.getD bp 0#32).toNat = j))
    (hdTm : dTm.length = dTmLen) (hdTs : dTs.length = dTsLen)
    (hdTl : dTl.length = dTlLen) (hdTh : dTh.length = dThLen)
    (hpi : pi < k) (hbp : bp ≤ nb) (hj_lt : j < tn)
    (ho_le : o ≤ j - bp + pi) (ho_len : o < dTm.length)
    (hos : o < dTs.length) (hol : o < dTl.length) (hoh : o < dTh.length)
    (hns : ns = srcTs.getD j 0#64)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < j)
    (hhi : bp < nb → j ≤ (bx.getD bp 0#32).toNat)
    (hOk : ∀ t < o, MonoSliceOk srcPool (dTm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (dTm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ t < o, MonoSorted srcPool (dTm.getD t 0#32).toNat)
    (hSig : SigOk srcPool dTm dTs o)
    (hwords : monoTotalWords srcPool dTm o + tailWordSum srcPool srcTm j tn +
      tailQWordSum srcPool qm ixS pi k ≤
      monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k)
    (hSrcT : ∀ t < o, (∃ idx < tn, dTm.getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < qn, dTm.getD t 0#32 = qm.getD qidx 0#32))
    (heval : ∀ σ : Nat → Bool,
      polyEval nOut σ srcPool dTm dTl dTh o =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 j +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi)
    (hm' : (if nl ≠ 0#64 ∨ nh ≠ 0#64 then
      array (t := i32) dTmPtr (dTm.set o (srcTm.getD j 0#32)) ⋆
        array64 dTsPtr (dTs.set o ns) ⋆ array64 dTlPtr (dTl.set o nl) ⋆
        array64 dThPtr (dTh.set o nh) ⋆ Rro
      else array (t := i32) dTmPtr dTm ⋆ array64 dTsPtr dTs ⋆
        array64 dTlPtr dTl ⋆ array64 dThPtr dTh ⋆ Rro) m') :
    let o' := if nl ≠ 0#64 ∨ nh ≠ 0#64 then o + 1 else o
    MergeProdInv n tn qn nb k nOut ptop srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
      dTmPtr dTsPtr dTlPtr dThPtr dTmLen dTsLen dTlLen dThLen Rro
      (pi + 1) (j + 1) bp o' m' := by
  have hbp_le_j : bp ≤ j := (strictIncBelow_cur_sub_bp hinc hbp (by omega) hlo hhi).1
  have hlo' : ∀ p < bp, (bx.getD p 0#32).toNat < j + 1 := fun p hp =>
    Nat.lt_trans (hlo p hp) (Nat.lt_succ_self _)
  have hhi' : bp < nb → j + 1 ≤ (bx.getD bp 0#32).toNat := fun h => by
    have h1 := hhi h; have h2 : (bx.getD bp 0#32).toNat ≠ j := fun he => hne ⟨h, he⟩; omega
  have heval' : ∀ σ : Nat → Bool,
      (if nl ≠ 0#64 ∨ nh ≠ 0#64 then
        polyEval nOut σ srcPool (dTm.set o (srcTm.getD j 0#32))
          (dTl.set o nl) (dTh.set o nh) (o + 1)
       else polyEval nOut σ srcPool dTm dTl dTh o) =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 (j + 1) +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 (pi + 1) := fun σ =>
    merge_cadd_eval_step hsym ho_len hol hoh hinc hnb hbp hlo hhi hne hcadd (heval σ)
  rw [tailWordSum_split hj_lt, tailQWordSum_split hpi] at hwords
  by_cases hnz : nl ≠ 0#64 ∨ nh ≠ 0#64
  · simp only [hnz, ↓reduceIte] at hm' heval' ⊢
    refine ⟨dTm.set o (srcTm.getD j 0#32), dTs.set o ns, dTl.set o nl, dTh.set o nh,
      by simp [hdTm], by simp [hdTs], by simp [hdTl], by simp [hdTh],
      by omega, hbp, by omega, by omega, hlo', hhi', ?_, ?_, ?_, ?_, ?_, heval', hm'⟩
    · intro t ht; rw [getD_set_eq dTm 0#32 _ ho_len]
      by_cases hto : t = o
      · simp only [hto, ↓reduceIte]; exact hTmOk j hj_lt
      · simp only [hto, ↓reduceIte]; exact hOk t (by omega)
    · intro t ht; rw [getD_set_eq dTm 0#32 _ ho_len]
      by_cases hto : t = o
      · simp only [hto, ↓reduceIte]; exact hTmSorted j hj_lt
      · simp only [hto, ↓reduceIte]; exact hSorted t (by omega)
    · intro t ht x hx
      rw [getD_set_eq dTm 0#32 _ ho_len] at hx
      rw [getD_set_eq dTs 0#64 _ hos]
      by_cases hto : t = o
      · simp only [hto, ↓reduceIte, hns] at hx ⊢; exact hTmSig j hj_lt x hx
      · simp only [hto, ↓reduceIte] at hx ⊢; exact hSig t (by omega) x hx
    · rw [monoTotalWords_set_eq ho_len]; omega
    · intro t ht; rw [getD_set_eq dTm 0#32 _ ho_len]
      by_cases hto : t = o
      · simp only [hto, ↓reduceIte]; exact Or.inl ⟨j, hj_lt, rfl⟩
      · simp only [hto, ↓reduceIte]; exact hSrcT t (by omega)
  · simp only [hnz, ↓reduceIte] at hm' heval' ⊢
    exact ⟨dTm, dTs, dTl, dTh, hdTm, hdTs, hdTl, hdTh, by omega, hbp, by omega, by omega,
      hlo', hhi', hOk, hSorted, hSig, by omega, hSrcT, heval', hm'⟩

public theorem merge_push_q_step {n tn qn nb k nOut ptop pi j bp o : Nat}
    {srcPool srcTm qm ixS bx dTm : List (BitVec 32)}
    {qs srcTl srcTh qlS qhS dTs dTl dTh : List (BitVec 64)}
    {dTmPtr dTsPtr dTlPtr dThPtr : BitVec 64} {dTmLen dTsLen dTlLen dThLen : Nat}
    {Rro : Mem 64 → Prop} {a : BitVec 32} {qs_a ql_a qh_a : BitVec 64} {m' : Mem 64}
    (hQmOk : ∀ t < qn, MonoSliceOk srcPool (qm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (qm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hQmSorted : ∀ t < qn, MonoSorted srcPool (qm.getD t 0#32).toNat)
    (hQmSig : SigOk srcPool qm qs qn)
    (ha_eq : a = ixS.getD pi 0#32) (ha_lt : a.toNat < qn)
    (hqs_eq : qs_a = qs.getD a.toNat 0#64)
    (hql_eq : ql_a = qlS.getD a.toNat 0#64) (hqh_eq : qh_a = qhS.getD a.toNat 0#64)
    (hdTm : dTm.length = dTmLen) (hdTs : dTs.length = dTsLen)
    (hdTl : dTl.length = dTlLen) (hdTh : dTh.length = dThLen)
    (hpi : pi < k) (hbp : bp ≤ nb) (hj_tn : j ≤ tn)
    (ho_le : o ≤ j - bp + pi) (ho_len : o < dTm.length)
    (hos : o < dTs.length) (hol : o < dTl.length) (hoh : o < dTh.length)
    (hlo : ∀ p < bp, (bx.getD p 0#32).toNat < j)
    (hhi : bp < nb → j ≤ (bx.getD bp 0#32).toNat)
    (hOk : ∀ t < o, MonoSliceOk srcPool (dTm.getD t 0#32).toNat ptop ∧
      (srcPool.getD (dTm.getD t 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ t < o, MonoSorted srcPool (dTm.getD t 0#32).toNat)
    (hSig : SigOk srcPool dTm dTs o)
    (hwords : monoTotalWords srcPool dTm o + tailWordSum srcPool srcTm j tn +
      tailQWordSum srcPool qm ixS pi k ≤
      monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k)
    (hSrcT : ∀ t < o, (∃ idx < tn, dTm.getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < qn, dTm.getD t 0#32 = qm.getD qidx 0#32))
    (heval : ∀ σ : Nat → Bool,
      polyEval nOut σ srcPool dTm dTl dTh o =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 j +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 pi)
    (hm' : (array (t := i32) dTmPtr (dTm.set o (qm.getD a.toNat 0#32)) ⋆
      array64 dTsPtr (dTs.set o qs_a) ⋆ array64 dTlPtr (dTl.set o ql_a) ⋆
      array64 dThPtr (dTh.set o qh_a) ⋆ Rro) m') :
    MergeProdInv n tn qn nb k nOut ptop srcPool srcTm qm ixS bx srcTl srcTh qlS qhS
      dTmPtr dTsPtr dTlPtr dThPtr dTmLen dTsLen dTlLen dThLen Rro
      (pi + 1) j bp (o + 1) m' := by
  have hOk' : ∀ t < o + 1, MonoSliceOk srcPool
      ((dTm.set o (qm.getD a.toNat 0#32)).getD t 0#32).toNat ptop ∧
      (srcPool.getD ((dTm.set o (qm.getD a.toNat 0#32)).getD t 0#32).toNat
        0#32).toNat + 1 < 2 ^ 32 := by
    intro t ht; rw [getD_set_eq dTm 0#32 _ ho_len]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte]; exact hQmOk a.toNat ha_lt
    · simp only [hto, ↓reduceIte]; exact hOk t (by omega)
  have hSorted' : ∀ t < o + 1, MonoSorted srcPool
      ((dTm.set o (qm.getD a.toNat 0#32)).getD t 0#32).toNat := by
    intro t ht; rw [getD_set_eq dTm 0#32 _ ho_len]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte]; exact hQmSorted a.toNat ha_lt
    · simp only [hto, ↓reduceIte]; exact hSorted t (by omega)
  have hSig' : SigOk srcPool (dTm.set o (qm.getD a.toNat 0#32)) (dTs.set o qs_a) (o + 1) := by
    intro t ht x hx
    rw [getD_set_eq dTm 0#32 _ ho_len] at hx
    rw [getD_set_eq dTs 0#64 _ hos]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte, hqs_eq] at hx ⊢; exact hQmSig a.toNat ha_lt x hx
    · simp only [hto, ↓reduceIte] at hx ⊢; exact hSig t (by omega) x hx
  have hwords' : monoTotalWords srcPool (dTm.set o (qm.getD a.toNat 0#32)) (o + 1) +
      tailWordSum srcPool srcTm j tn + tailQWordSum srcPool qm ixS (pi + 1) k ≤
      monoTotalWords srcPool srcTm tn + tailQWordSum srcPool qm ixS 0 k := by
    rw [monoTotalWords_set_eq ho_len, ha_eq]
    rw [tailQWordSum_split hpi] at hwords; omega
  have hSrcT' : ∀ t < o + 1,
      (∃ idx < tn, (dTm.set o (qm.getD a.toNat 0#32)).getD t 0#32 = srcTm.getD idx 0#32) ∨
      (∃ qidx < qn, (dTm.set o (qm.getD a.toNat 0#32)).getD t 0#32 = qm.getD qidx 0#32) := by
    intro t ht; rw [getD_set_eq dTm 0#32 _ ho_len]
    by_cases hto : t = o
    · simp only [hto, ↓reduceIte]; exact Or.inr ⟨a.toNat, ha_lt, rfl⟩
    · simp only [hto, ↓reduceIte]; exact hSrcT t (by omega)
  have heval' : ∀ σ : Nat → Bool,
      polyEval nOut σ srcPool (dTm.set o (qm.getD a.toNat 0#32))
        (dTl.set o ql_a) (dTh.set o qh_a) (o + 1) =
        nonBxRangeSum nOut σ srcPool srcTm srcTl srcTh bx nb 0 j +
          polyEvalIdxOf nOut σ srcPool qm qlS qhS ixS 0 (pi + 1) := fun σ => by
    rw [polyEval_set_eq ho_len hol hoh, polyEvalIdxOf_succ, Nat.zero_add, ← ha_eq, hql_eq,
      hqh_eq, heval σ]
    simp only [termEval]; ac_rfl
  exact ⟨dTm.set o (qm.getD a.toNat 0#32), dTs.set o qs_a, dTl.set o ql_a, dTh.set o qh_a,
    by simp [hdTm], by simp [hdTs], by simp [hdTl], by simp [hdTh],
    by omega, hbp, hj_tn, by omega, hlo, hhi, hOk', hSorted', hSig', hwords', hSrcT', heval', hm'⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
