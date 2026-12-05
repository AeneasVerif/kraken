/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition_stack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_refine_partition_stack`
(`Proofs.Sweep.kissat_sweep_refine_partition_stack`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## Pure Partition-Refinement Helpers -/

private theorem refPart_arr_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepRefinePartStackArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.min_clr vs.min_clr ⋆
       array (t := i32) h.wsort vs.wsort ⋆
       array (t := i64) h.sim_sig vs.sim_sig ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [sweepRefinePartStackArrs, ArrSet.cons, ArrSet.nil, arrAtom,
    array64_eq_array, sep_emp, sep_assoc]

private theorem refPart_set_wsort_sim (h : FullHdr) (vs : ArrVals) (ws' : List (BitVec 32))
    (sig' : List (BitVec 64)) :
    ArrSet h sweepRefinePartStackArrs ((vs.set .wsort ws').set .sim_sig sig') =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.min_clr vs.min_clr ⋆
       array (t := i32) h.wsort ws' ⋆
       array (t := i64) h.sim_sig sig' ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  rw [refPart_arr_eq]; rfl

private theorem refPart_perm10_pre (a b c d e f g h1 i1 j1 : Mem 64 → Prop) :
    a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ f ⋆ g ⋆ h1 ⋆ i1 ⋆ j1 =
      a ⋆ h1 ⋆ d ⋆ e ⋆ b ⋆ c ⋆ g ⋆ j1 ⋆ f ⋆ i1 := by
  have p1 : (a ⋆ b ⋆ c ⋆ d ⋆ e) = (a ⋆ d ⋆ e ⋆ b ⋆ c) := by ac_rfl
  rw [p1]; simp only [sep_assoc]
  rw [show f ⋆ (g ⋆ (h1 ⋆ (i1 ⋆ j1))) = h1 ⋆ (g ⋆ (j1 ⋆ (f ⋆ i1))) by ac_rfl]
  simp only [← sep_assoc]
  have p3 : (a ⋆ d ⋆ e ⋆ b ⋆ c ⋆ h1) = (a ⋆ h1 ⋆ d ⋆ e ⋆ b ⋆ c) := by ac_rfl
  rw [p3]

private theorem refPart_perm10_post (a b c d e f g h1 i1 j1 : Mem 64 → Prop) :
    a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ f ⋆ g ⋆ h1 ⋆ i1 ⋆ j1 =
      g ⋆ c ⋆ d ⋆ b ⋆ a ⋆ i1 ⋆ e ⋆ h1 ⋆ j1 ⋆ f := by
  have p1 : (a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ f ⋆ g) = (g ⋆ c ⋆ d ⋆ b ⋆ a ⋆ e ⋆ f) := by ac_rfl
  rw [p1]; simp only [sep_assoc]; congr 5
  exact show (e ⋆ (f ⋆ (h1 ⋆ (i1 ⋆ j1)))) = (i1 ⋆ (e ⋆ (h1 ⋆ (j1 ⋆ f)))) by ac_rfl

private theorem refPart_lit_toNat (a b : BitVec 32) (ha : a.toNat < 2 ^ 31) :
    ((a <<< (1 : Nat)) ||| (b &&& 1#32)).toNat = 2 * a.toNat + b.toNat % 2 := by
  have heq : (a <<< (1 : Nat)) ||| (b &&& 1#32) = (a <<< (1 : Nat)) + (b &&& 1#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit : b &&& 1#32 = 0#32 ∨ b &&& 1#32 = 1#32 := by grind
    rcases hbit with h0 | h1
    · simp [h0]
    · rw [h1]
      have hl : (a <<< (1 : Nat)).toNat = 2 * a.toNat := by grind
      have ho : ((a <<< (1 : Nat)) ||| 1#32).toNat = (a <<< (1 : Nat)).toNat + 1 := by
        rw [BitVec.toNat_or, hl]; change (2 * a.toNat ||| 1) = 2 * a.toNat + 1
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or]
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k' =>
          simp only [Nat.testBit_succ]
          rw [show (2 * a.toNat + 1) / 2 = a.toNat by omega,
            show (2 * a.toNat) / 2 = a.toNat by omega]
          simp
      have hadd : ((a <<< (1 : Nat)) + 1#32).toNat = (a <<< (1 : Nat)).toNat + 1 := by grind
      rw [BitVec.eq_of_toNat_eq (ho.trans hadd.symm)]
  rw [heq]; grind

private theorem refPart_u32_eq_prefix {ks_nv max_vars out_n : Nat} {a b : List (BitVec 32)}
    (ha : SweepPartU32Ok ks_nv max_vars out_n a)
    (heq : ∀ i < out_n, b[i]? = a[i]?) :
    SweepPartU32Ok ks_nv max_vars out_n b := by
  refine ⟨ha.1, fun i hi => by rw [heq i hi]; exact ha.2.1 i hi,
    fun hpos => by rw [heq (out_n - 1) (by omega)]; exact ha.2.2.1 hpos,
    fun h2 i hi hs => by
      rw [heq i hi] at hs
      obtain ⟨hge, h1, h2'⟩ := ha.2.2.2.1 h2 i hi hs
      exact ⟨hge, by rw [heq (i - 1) (by omega)]; exact h1,
        by rw [heq (i - 2) (by omega)]; exact h2'⟩,
    fun i hi j hj hij hni hnj => by
      rw [heq i hi] at hni ⊢; rw [heq j hj] at hnj ⊢
      exact ha.2.2.2.2 i hi j hj hij hni hnj⟩

private theorem refPart_u32_zero (ks_nv max_vars : Nat) (part : List (BitVec 32)) :
    SweepPartU32Ok ks_nv max_vars 0 part :=
  ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
   fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (by omega),
   fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Count of entries `r ∈ [p, q)` with `kvals[part[r]] = tv`. -/
private def refPartCountVal (part : List (BitVec 32)) (kvals : List (BitVec 8))
    (tv : BitVec 8) (p q : Nat) : Nat :=
  (List.range (q - p)).countP fun d =>
    kvals[(part[p + d]?.getD 0#32).toNat]?.getD 0#8 == tv

private theorem refPartCountVal_self (part : List (BitVec 32)) (kvals : List (BitVec 8))
    (tv : BitVec 8) (p : Nat) : refPartCountVal part kvals tv p p = 0 := by
  simp [refPartCountVal]

private theorem refPartCountVal_succ (part : List (BitVec 32)) (kvals : List (BitVec 8))
    (tv : BitVec 8) {p q : Nat} (hpq : p ≤ q) :
    refPartCountVal part kvals tv p (q + 1) =
      refPartCountVal part kvals tv p q +
        if kvals[(part[q]?.getD 0#32).toNat]?.getD 0#8 = tv then 1 else 0 := by
  unfold refPartCountVal
  have hsub : q + 1 - p = (q - p) + 1 := by omega
  rw [hsub, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  rw [show p + (q - p) = q by omega]
  by_cases h : kvals[(part[q]?.getD 0#32).toNat]?.getD 0#8 = tv <;> simp [h]

private theorem refPartCountVal_mono (part : List (BitVec 32)) (kvals : List (BitVec 8))
    (tv : BitVec 8) {p a b : Nat} (hpa : p ≤ a) (hab : a ≤ b) :
    refPartCountVal part kvals tv p a ≤ refPartCountVal part kvals tv p b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
    have hak : a ≤ k := hk
    rw [refPartCountVal_succ part kvals tv (by omega)]; omega

private theorem refPartCountVal_sum_le (part : List (BitVec 32)) (kvals : List (BitVec 8))
    {p q : Nat} (hpq : p ≤ q) :
    refPartCountVal part kvals 1#8 p q + refPartCountVal part kvals 2#8 p q ≤ q - p := by
  induction hpq with
  | refl => simp [refPartCountVal_self]
  | @step q' hpq' ih =>
    have hle : p ≤ q' := hpq'
    rw [refPartCountVal_succ part kvals 1#8 hle, refPartCountVal_succ part kvals 2#8 hle]
    by_cases h1 : kvals[(part[q']?.getD 0#32).toNat]?.getD 0#8 = 1#8
    · have h12 : (1#8 : BitVec 8) ≠ 2#8 := by decide
      simp only [h1, h12, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; split <;> omega

private theorem refPart_nonSent_class {part : List (BitVec 32)} {p end_c : Nat}
    (hp : p ≤ end_c) (hne : ∀ i, p ≤ i → i < end_c → part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) :
    swpPartNonSent part end_c = swpPartNonSent part p + (end_c - p) := by
  induction hp with
  | refl => simp
  | @step e hpe ih =>
    have hle : p ≤ e := hpe
    have hne_e := hne e hle (Nat.lt_succ_self e)
    rw [swpPartNonSent_succ,
      ih (fun i hi1 hi2 => hne i hi1 (Nat.lt_succ_of_lt hi2))]
    simp [hne_e]; omega

/-- Invariant during a single `q < end_c` filter pass (`tv = 1#8` or `tv = 2#8`). -/
private def RefPassInv (part : List (BitVec 32)) (kvals : List (BitVec 8)) (tv : BitVec 8)
    (max_vars p out0 q out_n cnt : Nat) (part2_0 part2 : List (BitVec 32)) : Prop :=
  part2.length = 2 * max_vars ∧
  out_n = out0 + cnt ∧
  cnt ≤ refPartCountVal part kvals tv p q ∧
  (∀ i < out0, part2[i]? = part2_0[i]?) ∧
  (∀ j < cnt, ∃ r, p ≤ r ∧ r < q ∧
    part[r]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
    kvals[(part[r]?.getD 0#32).toNat]?.getD 0#8 = tv ∧
    part2[out0 + j]?.getD 0#32 = part[r]?.getD 0#32) ∧
  (∀ j1 < cnt, ∀ j2 < cnt, j1 ≠ j2 →
    (part2[out0 + j1]?.getD 0#32).toNat / 2 ≠ (part2[out0 + j2]?.getD 0#32).toNat / 2)

/-- Snapshot invariant between passes (`S` bounds source indices in `part`). -/
private def RefStageInv (part : List (BitVec 32)) (ks_nv max_vars k_cap : Nat)
    (S : Nat → Prop) (out_n : BitVec 32) (p2 : List (BitVec 32)) : Prop :=
  2 * out_n.toNat ≤ 3 * k_cap ∧
  (out_n.toNat = 0 ∨ 2 < out_n.toNat) ∧
  p2.length = 2 * max_vars ∧
  SweepPartU32Ok ks_nv max_vars out_n.toNat p2 ∧
  ∀ i < out_n.toNat, p2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
    ∃ r, S r ∧ p2[i]?.getD 0#32 = part[r]?.getD 0#32

private theorem refPassInv_init {part : List (BitVec 32)} {kvals : List (BitVec 8)}
    {tv : BitVec 8} {max_vars p out0 : Nat} {part2 : List (BitVec 32)}
    (hlen : part2.length = 2 * max_vars) :
    RefPassInv part kvals tv max_vars p out0 p out0 0 part2 part2 :=
  ⟨hlen, by omega, by simp [refPartCountVal_self], fun _ _ => rfl,
   fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem refPassInv_skip {part : List (BitVec 32)} {kvals : List (BitVec 8)}
    {tv : BitVec 8} {max_vars p out0 q out_n cnt : Nat} {part2_0 part2 : List (BitVec 32)}
    (hpq : p ≤ q) (h : RefPassInv part kvals tv max_vars p out0 q out_n cnt part2_0 part2) :
    RefPassInv part kvals tv max_vars p out0 (q + 1) out_n cnt part2_0 part2 := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
  · rw [refPartCountVal_succ part kvals tv hpq]; have := h.2.2.1; omega
  · intro j hj
    obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := h.2.2.2.2.1 j hj
    exact ⟨r, hr1, by omega, hr3, hr4, hr5⟩

private theorem refPassInv_push {ks_nv max_vars part_n p end_c out0 q out_n cnt : Nat}
    {part part2_0 part2 : List (BitVec 32)} {kvals : List (BitVec 8)} {tv : BitVec 8}
    (hp_ok : SweepPartU32Ok ks_nv max_vars part_n part)
    (hpq : p ≤ q) (hqe : q < end_c) (hep : end_c < part_n)
    (hother_ne : part[q]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hkv : kvals[(part[q]?.getD 0#32).toNat]?.getD 0#8 = tv)
    (hout_lt : out_n < 2 * max_vars)
    (h : RefPassInv part kvals tv max_vars p out0 q out_n cnt part2_0 part2) :
    RefPassInv part kvals tv max_vars p out0 (q + 1) (out_n + 1) (cnt + 1)
      part2_0 (part2.set out_n (part[q]?.getD 0#32)) := by
  have hlen' : (part2.set out_n (part[q]?.getD 0#32)).length = 2 * max_vars := by
    rw [List.length_set, h.1]
  have hout_inb : out_n < part2.length := by rw [h.1]; exact hout_lt
  refine ⟨hlen', by have := h.2.1; omega, ?_, ?_, ?_, ?_⟩
  · rw [refPartCountVal_succ part kvals tv hpq]; simp only [hkv, ↓reduceIte]
    have := h.2.2.1; omega
  · intro i hi
    rw [List.getElem?_set_ne (by have := h.2.1; omega)]
    exact h.2.2.2.1 i hi
  · intro j hj
    by_cases hje : j = cnt
    · subst j
      refine ⟨q, hpq, Nat.lt_succ_self q, hother_ne, hkv, ?_⟩
      rw [show out0 + cnt = out_n from h.2.1.symm, List.getElem?_set_self hout_inb]; rfl
    · obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := h.2.2.2.2.1 j (by omega)
      refine ⟨r, hr1, by omega, hr3, hr4, ?_⟩
      rw [List.getElem?_set_ne (by have := h.2.1; omega)]; exact hr5
  · intro j1 hj1 j2 hj2 hne
    have hget : ∀ j < cnt + 1,
        (part2.set out_n (part[q]?.getD 0#32))[out0 + j]?.getD 0#32 =
          if j = cnt then part[q]?.getD 0#32 else part2[out0 + j]?.getD 0#32 := fun j hj => by
      by_cases hje : j = cnt
      · subst j; simp only [↓reduceIte]
        rw [show out0 + cnt = out_n from h.2.1.symm, List.getElem?_set_self hout_inb]; rfl
      · simp only [hje, ↓reduceIte]
        rw [List.getElem?_set_ne (by have := h.2.1; omega)]
    rw [hget j1 hj1, hget j2 hj2]
    by_cases h1 : j1 = cnt
    · subst j1
      have h2 : j2 ≠ cnt := fun heq => hne heq.symm
      simp only [↓reduceIte, h2]
      obtain ⟨r, _, hr2, hrne, _, hrget⟩ := h.2.2.2.2.1 j2 (by omega)
      rw [hrget]
      exact hp_ok.2.2.2.2 q (by omega) r (by omega) (by omega) hother_ne hrne
    · by_cases h2 : j2 = cnt
      · subst j2
        simp only [h1, ↓reduceIte]
        obtain ⟨r, _, hr2, hrne, _, hrget⟩ := h.2.2.2.2.1 j1 (by omega)
        rw [hrget]
        exact hp_ok.2.2.2.2 r (by omega) q (by omega) (by omega) hrne hother_ne
      · simp only [h1, h2, ↓reduceIte]
        exact h.2.2.2.2.2 j1 (by omega) j2 (by omega) hne

private theorem refStage_finish_le1 {ks_nv max_vars k_cap k_cap' p end_c : Nat}
    {out0 out_f cnt : BitVec 32} {part part2_0 part2 : List (BitVec 32)}
    {kvals : List (BitVec 8)} {tv : BitVec 8} {S0 S1 : Nat → Prop}
    (hk_le : k_cap ≤ k_cap') (hout_eq : out_f.toNat = out0.toNat)
    (hS01 : ∀ r, S0 r → S1 r)
    (h0 : RefStageInv part ks_nv max_vars k_cap S0 out0 part2_0)
    (hpass : RefPassInv part kvals tv max_vars p out0.toNat end_c
      (out0.toNat + cnt.toNat) cnt.toNat part2_0 part2) :
    RefStageInv part ks_nv max_vars k_cap' S1 out_f part2 := by
  refine ⟨by have := h0.1; omega, by rw [hout_eq]; exact h0.2.1, hpass.1,
    by rw [hout_eq]; exact refPart_u32_eq_prefix h0.2.2.2.1 hpass.2.2.2.1, fun i hi hne => ?_⟩
  rw [hout_eq] at hi
  rw [hpass.2.2.2.1 i hi] at hne ⊢
  obtain ⟨r, hrS, hreq⟩ := h0.2.2.2.2 i hi hne
  exact ⟨r, hS01 r hrS, hreq⟩

private theorem refStage_finish_ge2 {ks_nv max_vars k_cap k_cap' part_n p end_c : Nat}
    {out0 out_n : BitVec 32} {cnt : Nat} {part part2_0 part2 p2_s : List (BitVec 32)}
    {kvals : List (BitVec 8)} {tv : BitVec 8} {S0 S1 : Nat → Prop}
    (hp_ok : SweepPartU32Ok ks_nv max_vars part_n part)
    (hep : end_c < part_n) (hknv_mv : ks_nv ≤ max_vars) (hk'_le : k_cap' ≤ ks_nv)
    (hk_add : k_cap + refPartCountVal part kvals tv p end_c ≤ k_cap')
    (hS0_sub : ∀ r, S0 r → r < part_n)
    (hS0_disj : ∀ r1 r2, S0 r1 → p ≤ r2 → r2 < end_c →
      kvals[(part[r2]?.getD 0#32).toNat]?.getD 0#8 = tv → r1 ≠ r2)
    (hS01 : ∀ r, S0 r → S1 r)
    (hSnew : ∀ r, p ≤ r → r < end_c →
      kvals[(part[r]?.getD 0#32).toNat]?.getD 0#8 = tv → S1 r)
    (h0 : RefStageInv part ks_nv max_vars k_cap S0 out0 part2_0)
    (hpass : RefPassInv part kvals tv max_vars p out0.toNat end_c out_n.toNat cnt part2_0 part2)
    (h2le : 2 ≤ cnt) (hp2s : p2_s = part2.set out_n.toNat 0xFFFFFFFF#32)
    (hmv_30 : max_vars < 2 ^ 30) :
    RefStageInv part ks_nv max_vars k_cap' S1 (out_n + 1) p2_s := by
  have hout_eq : out_n.toNat = out0.toNat + cnt := hpass.2.1
  have hcnt_le := hpass.2.2.1
  have h0_bd := h0.1
  have hbd' : 2 * (out0.toNat + cnt + 1) ≤ 3 * k_cap' := by omega
  have hle2m : out0.toNat + cnt + 1 ≤ 2 * max_vars := by omega
  have hop1 : (out_n + 1).toNat = out0.toNat + cnt + 1 := by grind
  have hset_inb : out0.toNat + cnt < part2.length := by rw [hpass.1]; omega
  have hp2s' : p2_s = part2.set (out0.toNat + cnt) 0xFFFFFFFF#32 := by rw [hp2s, ← hout_eq]
  subst p2_s
  unfold RefStageInv
  rw [hop1]
  refine ⟨hbd', Or.inr (by omega), by rw [hp2s', List.length_set, hpass.1], ?_, ?_⟩
  · rw [hp2s']
    refine ⟨hle2m, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hil : i < out0.toNat
      · rw [List.getElem?_set_ne (by omega), hpass.2.2.2.1 i hil]
        exact h0.2.2.2.1.2.1 i hil
      · by_cases him : i < out0.toNat + cnt
        · rw [List.getElem?_set_ne (by omega)]
          obtain ⟨r, _, hr2, _, _, hreq⟩ := hpass.2.2.2.2.1 (i - out0.toNat) (by omega)
          rw [show out0.toNat + (i - out0.toNat) = i by omega] at hreq
          rw [hreq]; exact hp_ok.2.1 r (by omega)
        · rw [show i = out0.toNat + cnt by omega, List.getElem?_set_self hset_inb]; left; rfl
    · intro _
      rw [show out0.toNat + cnt + 1 - 1 = out0.toNat + cnt by omega,
        List.getElem?_set_self hset_inb]; rfl
    · intro _ i hi hs
      by_cases hil : i < out0.toNat
      · rw [List.getElem?_set_ne (by omega), hpass.2.2.2.1 i hil] at hs
        have h20 : 2 < out0.toNat := by rcases h0.2.1 with hz | hgt; omega; exact hgt
        obtain ⟨hge, h1, h2⟩ := h0.2.2.2.1.2.2.2.1 h20 i hil hs
        refine ⟨hge, ?_, ?_⟩
        · rw [List.getElem?_set_ne (by omega), hpass.2.2.2.1 (i - 1) (by omega)]; exact h1
        · rw [List.getElem?_set_ne (by omega), hpass.2.2.2.1 (i - 2) (by omega)]; exact h2
      · by_cases him : i < out0.toNat + cnt
        · rw [List.getElem?_set_ne (by omega)] at hs
          obtain ⟨r, _, _, hrne, _, hreq⟩ := hpass.2.2.2.2.1 (i - out0.toNat) (by omega)
          rw [show out0.toNat + (i - out0.toNat) = i by omega] at hreq
          exact absurd (hreq.symm.trans hs) hrne
        · have hie : i = out0.toNat + cnt := by omega
          subst hie
          refine ⟨by omega, ?_, ?_⟩
          · rw [List.getElem?_set_ne (by omega)]
            obtain ⟨r, _, _, hrne, _, hreq⟩ := hpass.2.2.2.2.1 (cnt - 1) (by omega)
            rw [show out0.toNat + (cnt - 1) = out0.toNat + cnt - 1 by omega] at hreq
            rw [hreq]; exact hrne
          · rw [List.getElem?_set_ne (by omega)]
            obtain ⟨r, _, _, hrne, _, hreq⟩ := hpass.2.2.2.2.1 (cnt - 2) (by omega)
            rw [show out0.toNat + (cnt - 2) = out0.toNat + cnt - 2 by omega] at hreq
            rw [hreq]; exact hrne
    · intro i hi j hj hij hni hnj
      have hi_lt : i < out0.toNat + cnt := Classical.byContradiction fun hge => by
        have hie : i = out0.toNat + cnt := by omega
        subst hie; rw [List.getElem?_set_self hset_inb] at hni; exact hni rfl
      have hj_lt : j < out0.toNat + cnt := Classical.byContradiction fun hge => by
        have hje : j = out0.toNat + cnt := by omega
        subst hje; rw [List.getElem?_set_self hset_inb] at hnj; exact hnj rfl
      rw [List.getElem?_set_ne (by omega)] at hni ⊢
      rw [List.getElem?_set_ne (by omega)] at hnj ⊢
      by_cases hi0 : i < out0.toNat
      · rw [hpass.2.2.2.1 i hi0] at hni ⊢
        by_cases hj0 : j < out0.toNat
        · rw [hpass.2.2.2.1 j hj0] at hnj ⊢
          exact h0.2.2.2.1.2.2.2.2 i hi0 j hj0 hij hni hnj
        · obtain ⟨r1, hr1S, hr1eq⟩ := h0.2.2.2.2 i hi0 hni
          obtain ⟨r2, hr2p, hr2e, hr2ne, hr2kv, hr2eq⟩ :=
            hpass.2.2.2.2.1 (j - out0.toNat) (by omega)
          rw [show out0.toNat + (j - out0.toNat) = j by omega] at hr2eq
          rw [hr1eq, hr2eq]
          exact hp_ok.2.2.2.2 r1 (hS0_sub r1 hr1S) r2 (by omega)
            (hS0_disj r1 r2 hr1S hr2p hr2e hr2kv) (hr1eq ▸ hni) hr2ne
      · by_cases hj0 : j < out0.toNat
        · rw [hpass.2.2.2.1 j hj0] at hnj ⊢
          obtain ⟨r1, hr1S, hr1eq⟩ := h0.2.2.2.2 j hj0 hnj
          obtain ⟨r2, hr2p, hr2e, hr2ne, hr2kv, hr2eq⟩ :=
            hpass.2.2.2.2.1 (i - out0.toNat) (by omega)
          rw [show out0.toNat + (i - out0.toNat) = i by omega] at hr2eq
          rw [hr1eq, hr2eq]
          exact hp_ok.2.2.2.2 r2 (by omega) r1 (hS0_sub r1 hr1S)
            (Ne.symm (hS0_disj r1 r2 hr1S hr2p hr2e hr2kv)) hr2ne (hr1eq ▸ hnj)
        · have := hpass.2.2.2.2.2 (i - out0.toNat) (by omega) (j - out0.toNat) (by omega)
            (by omega)
          rwa [show out0.toNat + (i - out0.toNat) = i by omega,
            show out0.toNat + (j - out0.toNat) = j by omega] at this
  · rw [hp2s']
    intro i hi hne
    have hilt : i < out0.toNat + cnt := Classical.byContradiction fun hge => by
      have hie : i = out0.toNat + cnt := by omega
      subst hie; rw [List.getElem?_set_self hset_inb] at hne; exact hne rfl
    rw [List.getElem?_set_ne (by omega)] at hne ⊢
    by_cases hi0 : i < out0.toNat
    · rw [hpass.2.2.2.1 i hi0] at hne ⊢
      obtain ⟨r, hrS, hreq⟩ := h0.2.2.2.2 i hi0 hne
      exact ⟨r, hS01 r hrS, hreq⟩
    · obtain ⟨r, hr1, hr2, _, hrkv, hreq⟩ := hpass.2.2.2.2.1 (i - out0.toNat) (by omega)
      rw [show out0.toNat + (i - out0.toNat) = i by omega] at hreq
      exact ⟨r, hSnew r hr1 hr2 hrkv, hreq⟩

/-- Bundled array-bounds lemma for one iteration of the `q < ec` filter loop. -/
private theorem refPart_iter_bounds {ks_nv max_vars cur_vars maxV part_n p ec q : Nat}
    {part k_ext_sl : List (BitVec 32)} {vals kvals : List (BitVec 8)}
    {mcl : List (BitVec 32)} {scr : List (BitVec 32)}
    (hp_ok : SweepPartU32Ok ks_nv max_vars part_n part)
    (hpart_len : part.length = 2 * max_vars) (hmcl_len : mcl.length = max_vars)
    (hval_len : vals.length = 2 * max_vars) (hkext_len : k_ext_sl.length = maxV)
    (hkvals_len : 2 * ks_nv ≤ kvals.length)
    (hknv_mv : ks_nv ≤ max_vars) (hknv_L : ks_nv ≤ maxV) (hcv_le : cur_vars ≤ max_vars)
    (hcv_lt : cur_vars < 2 ^ 31)
    (hkext_get : ∀ ki < maxV, k_ext_sl[ki]?.getD 0#32 = scr[1280 + maxV + ki]?.getD 0#32)
    (hkext_lt : ∀ ki < ks_nv, (scr[1280 + maxV + ki]?.getD 0#32).toNat < cur_vars)
    (_hpq : p ≤ q) (hq_lt : q < ec) (hec_lt : ec < part_n)
    (hne : part[q]?.getD 0#32 ≠ 0xFFFFFFFF#32) :
    ∃ (hq_inb : q < part.length),
      (part[q]'hq_inb).toNat < 2 * ks_nv ∧
      ((part[q]'hq_inb) >>> (1 : Nat)).toNat < mcl.length ∧
      ∃ (hov_kext : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < k_ext_sl.length),
        (((k_ext_sl[((part[q]'hq_inb) >>> (1 : Nat)).toNat]'hov_kext) <<< (1 : Nat)) |||
          ((part[q]'hq_inb) &&& 1#32)).toNat < vals.length ∧
        (part[q]'hq_inb).toNat < kvals.length := by
  have hq_inb : q < part.length := by rw [hpart_len]; have := hp_ok.1; omega
  have hlt2k : (part[q]'hq_inb).toNat < 2 * ks_nv := by
    rcases hp_ok.2.1 q (by omega) with hff | hlt
    · exact absurd hff hne
    · rw [List.getElem?_eq_getElem hq_inb] at hlt; exact hlt
  have hov_mcl : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < mcl.length := by
    rw [hmcl_len]; grind
  have hov_kext : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < k_ext_sl.length := by
    rw [hkext_len]; grind
  have hgo : (((k_ext_sl[((part[q]'hq_inb) >>> (1 : Nat)).toNat]'hov_kext) <<< (1 : Nat)) |||
      ((part[q]'hq_inb) &&& 1#32)).toNat < vals.length := by
    have hki_lt : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < maxV := by grind
    have hkeq : k_ext_sl[((part[q]'hq_inb) >>> (1 : Nat)).toNat]'hov_kext =
        scr[1280 + maxV + ((part[q]'hq_inb) >>> (1 : Nat)).toNat]?.getD 0#32 := by
      have hg := hkext_get _ hki_lt
      rw [List.getElem?_eq_getElem hov_kext] at hg; exact hg
    rw [hkeq]
    have hgv := hkext_lt ((part[q]'hq_inb) >>> (1 : Nat)).toNat (by grind)
    rw [refPart_lit_toNat _ _ (by omega), hval_len]; omega
  exact ⟨hq_inb, hlt2k, hov_mcl, hov_kext, hgo, by omega⟩

private theorem refPart_push_step {ks_nv max_vars part_n p ec out0 q : Nat}
    {out_n cnt : BitVec 32} {part part2_0 part2 p2_n : List (BitVec 32)}
    {kvals : List (BitVec 8)} {tv : BitVec 8}
    (hp_ok : SweepPartU32Ok ks_nv max_vars part_n part) (hmv_30 : max_vars < 2 ^ 30)
    (hpq : p ≤ q) (hq_lt : q < ec) (hec_lt : ec < part_n)
    (hq_inb : q < part.length) (hkv_inb : (part[q]'hq_inb).toNat < kvals.length)
    (hq_ne : part[q]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hkv : kvals[(part[q]'hq_inb).toNat]'hkv_inb = tv)
    (hpass : RefPassInv part kvals tv max_vars p out0 q out_n.toNat cnt.toNat part2_0 part2)
    (hout_lt : out_n.toNat < 2 * max_vars) (hp2n : p2_n = part2.set out_n.toNat (part[q]'hq_inb)) :
    RefPassInv part kvals tv max_vars p out0 (q + 1)
      (out_n + 1).toNat (cnt + 1).toNat part2_0 p2_n := by
  have hkv' : kvals[(part[q]?.getD 0#32).toNat]?.getD 0#8 = tv := by
    rw [List.getElem?_eq_getElem hq_inb]; dsimp only [Option.getD_some]
    rw [List.getElem?_eq_getElem hkv_inb]; exact hkv
  have ho_inc : (out_n + 1).toNat = out_n.toNat + 1 := by grind
  have hc_inc : (cnt + 1).toNat = cnt.toNat + 1 := by have := hpass.2.1; grind
  have hp2n' : p2_n = part2.set out_n.toNat (part[q]?.getD 0#32) := by
    rw [hp2n, List.getElem?_eq_getElem hq_inb]; rfl
  rw [ho_inc, hc_inc, hp2n']
  exact refPassInv_push hp_ok hpq hq_lt hec_lt hq_ne hkv' hout_lt hpass

private theorem refPart_cnt_push_lt {part : List (BitVec 32)} {kvals : List (BitVec 8)}
    {tv : BitVec 8} {p q ec cnt : Nat}
    (hpq : p ≤ q) (hq_lt : q < ec) (hcnt_le : cnt ≤ refPartCountVal part kvals tv p q)
    (hq_inb : q < part.length) (hkv_inb : (part[q]'hq_inb).toNat < kvals.length)
    (hkv : kvals[(part[q]'hq_inb).toNat]'hkv_inb = tv) :
    cnt + 1 ≤ refPartCountVal part kvals tv p ec := by
  have hkv' : kvals[(part[q]?.getD 0#32).toNat]?.getD 0#8 = tv := by
    rw [List.getElem?_eq_getElem hq_inb]; dsimp only [Option.getD_some]
    rw [List.getElem?_eq_getElem hkv_inb]; exact hkv
  have hsucc := refPartCountVal_succ part kvals tv hpq
  simp only [hkv', ↓reduceIte] at hsucc
  have hmono := refPartCountVal_mono part kvals tv (p := p) (a := q + 1) (b := ec)
    (by omega) (Nat.succ_le_of_lt hq_lt)
  omega

private theorem refPart_bv32_zero_of_ne1_nlt1 {x : BitVec 32}
    (h1 : x ≠ 1#32) (h2 : ¬(1#32 < x)) : x.toNat = 0 := by
  have h1' : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  change ¬(1 < x.toNat) at h2; omega

private theorem refPart_ec_ne_last {part : List (BitVec 32)} {ec part_n : Nat}
    (hec_inb : ec < part.length) (hlast : part[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32)
    (hne : part[ec]'hec_inb ≠ 0xFFFFFFFF#32) : ec ≠ part_n - 1 := fun heq => by
  have hg : part[part_n - 1]?.getD 0#32 = part[ec]'hec_inb := by
    rw [← heq, List.getElem?_eq_getElem hec_inb]; rfl
  rw [hlast] at hg; exact hne hg.symm

/-- Pre-unpacked scratch/Kitten/partition setup for `kissat_sweep_refine_partition_stack_wp`. -/
private theorem refPart_unpack_setup {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk : SweepKittenHdr h hp) (hlen : ArrLensOk h sweepRefinePartStackArrs vs)
    (heff : swpValidEffV (kittenLayoutOfCap h.scratch_cap.toNat).maxV
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v.toNat)
    (hknv_eff :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartStackArrs vs ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    let k_pre := (vs.scratch_buf.take L.k6Base).take (1280 + L.maxV)
    let k_ext_sl := (vs.scratch_buf.take L.k6Base).drop (1280 + L.maxV)
    let k_ext_ptr := h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32) * 4#64
    let Ridle :=
      array (t := i32) h.scratch_buf k_pre ⋆
      array (t := i32) (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf) ks.flags ⋆
      kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
    L.Valid ∧ L.scrLen = h.scratch_cap.toNat ∧ E.Valid ∧
    (kittenHdrWords ks).length = 32 ∧
    (∀ h32 : 21 < (kittenHdrWords ks).length, (kittenHdrWords ks)[21]'h32 = E.mv32) ∧
    k_ext_sl.length = L.maxV ∧
    (∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32) ∧
    ks.nv.toNat ≤ L.maxV ∧ 2 * ks.nv.toNat ≤ ks.vals.length ∧
    array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) =
      (array (t := i32) h.scratch_buf k_pre ⋆ array (t := i32) k_ext_ptr k_ext_sl) ∧
    (Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
      array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.sim_sig (swpUnpackU64List vs.sim_sig) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
      array (t := i32) k_ext_ptr k_ext_sl ⋆
      array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals ⋆
      Ridle) m := by
  intro L ks E k_pre k_ext_sl k_ext_ptr Ridle
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hL : L.Valid := kittenLayoutOfCap_valid hk.2 hk.1.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hk.2
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV heff
  have hE_mv : ks.max_v = E.mv32 := by dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hdrop : (vs.scratch_buf.drop L.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hscr_L, kittenSubOf_cap L ks.max_v.toNat]
    unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hsh_ks : ks.ShapesOk E := kittenShapesOk_ofSlabAt_eq hE hdrop
  have hkh_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh_ks.hdrTail_len
  have htk_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base :=
    List.length_take_of_le (by rw [hscr_L]; unfold KittenLayout.scrLen; omega)
  have hkpre_len : k_pre.length = 1280 + L.maxV := by
    rw [List.length_take, htk_len]; unfold KittenLayout.k6Base; omega
  have hkext_len : k_ext_sl.length = L.maxV := by
    rw [List.length_drop, htk_len]; unfold KittenLayout.k6Base; omega
  have hkext_get : ∀ ki < L.maxV,
      k_ext_sl[ki]?.getD 0#32 = vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32 := fun ki hki => by
    dsimp only [k_ext_sl]
    rw [List.getElem?_drop, List.getElem?_take_of_lt (by unfold KittenLayout.k6Base; omega)]
  have hk_split : array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) =
      (array (t := i32) h.scratch_buf k_pre ⋆ array (t := i32) k_ext_ptr k_ext_sl) := by
    rw [← List.take_append_drop (1280 + L.maxV) (vs.scratch_buf.take L.k6Base),
      array_append, hkpre_len]
    have had : h.scratch_buf + BitVec.ofNat 64 ((i32 : Ty).bytes * (1280 + L.maxV)) =
        k_ext_ptr := by
      have := hL.2.1; have := kittenLayout_mv32_toNat hL; dsimp only [k_ext_ptr]
      change h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) = _; congr 1; grind
    rw [had]
  have hfl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by grind
  have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by grind
  have hmv_lt := hk.1.dense.max_vars_lt
  have hknv_le_L : ks.nv.toNat ≤ L.maxV := by
    have h1 : ks.max_v.toNat ≤ L.maxV := heff.2.1
    have h2 : ks.nv.toNat ≤ ks.max_v.toNat := hknv_eff; omega
  have hkvals_ge : 2 * ks.nv.toNat ≤ ks.vals.length := by
    rw [hsh_ks.vals_len, hE_eff]
    have h2 : ks.nv.toNat ≤ ks.max_v.toNat := hknv_eff; omega
  have hm_pre : (Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
      array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.sim_sig (swpUnpackU64List vs.sim_sig) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
      array (t := i32) k_ext_ptr k_ext_sl ⋆
      array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals ⋆
      Ridle) m := by
    rw [refPart_arr_eq] at hm
    rw [swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig (by
      rw [hsig_len]; unfold dimacsBound at hmv_lt; omega)] at hm
    have hE_eq : kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base) = E := rfl
    rw [array_scratch_eq_kitten hL hscr_L, hE_eq, kittenMem_eq_sim,
      hk_split, hfl_addr, hvl_addr] at hm
    dsimp only [Ridle, FullHdr.At] at hm ⊢
    simp only [← sep_assoc] at hm ⊢
    exact sep_cast hm (congrArg (· ⋆ kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R)
      (refPart_perm10_pre _ _ _ _ _ _ _ _ _ _))
  exact ⟨hL, hL_scr, hE, hkh_len, fun _ => hE_mv, hkext_len, hkext_get, hknv_le_L,
    hkvals_ge, hk_split, hm_pre⟩

private theorem refPart_pre_to_loop0 {H1 H2 W S V M K KV Ri : Mem 64 → Prop} {m : Mem 64}
    (hm : (H1 ⋆ H2 ⋆ W ⋆ S ⋆ V ⋆ M ⋆ K ⋆ KV ⋆ Ri) m) :
    (W ⋆ S ⋆ ((V ⋆ M ⋆ K ⋆ KV) ⋆ (H1 ⋆ H2) ⋆ Ri)) m := by
  have h1 : ((H1 ⋆ H2) ⋆ W ⋆ S ⋆ (V ⋆ M ⋆ K ⋆ KV) ⋆ Ri) m :=
    sep_cast hm (by simp only [sep_assoc])
  exact sep_cast h1 (by ac_rfl)

/-- Repack split scratch/Kitten/partition memory back to `ArrSet h sweepRefinePartStackArrs`. -/
private theorem refPart_repack_post {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {p2 pt : List (BitVec 32)} {R : Mem 64 → Prop} {mc : Mem 64}
    (hk : SweepKittenHdr h hp) (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hpt_len : pt.length = 2 * h.max_vars.toNat)
    (hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid)
    (hL_scr : (kittenLayoutOfCap h.scratch_cap.toNat).scrLen = h.scratch_cap.toNat)
    (hk_split :
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) =
        (array (t := i32) h.scratch_buf ((vs.scratch_buf.take L.k6Base).take (1280 + L.maxV)) ⋆
         array (t := i32) (h.scratch_buf +
           BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32) * 4#64)
           ((vs.scratch_buf.take L.k6Base).drop (1280 + L.maxV))))
    (hmc :
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      let E := kittenSubOf L ks.max_v.toNat
      let k_pre := (vs.scratch_buf.take L.k6Base).take (1280 + L.maxV)
      let k_ext_sl := (vs.scratch_buf.take L.k6Base).drop (1280 + L.maxV)
      let k_ext_ptr := h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32) * 4#64
      let Ridle :=
        array (t := i32) h.scratch_buf k_pre ⋆
        array (t := i32) (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf) ks.flags ⋆
        kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
      let Rread :=
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) k_ext_ptr k_ext_sl ⋆
        array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals
      let Rhdr := Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks)
      (array (t := i32) h.sim_sig pt ⋆ array (t := i32) h.wsort p2 ⋆ Rread ⋆ Rhdr ⋆ Ridle) mc) :
    (Eq (h.At hp) ⋆
      ArrSet h sweepRefinePartStackArrs ((vs.set .wsort p2).set .sim_sig (swpPackU32List pt)) ⋆ R)
      mc := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  let E := kittenSubOf L ks.max_v.toNat
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hE_eq : kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base) = E := rfl
  have hfl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by grind
  have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by grind
  have hmv_lt := hk.1.dense.max_vars_lt
  have hpt_ev : pt.length % 2 = 0 := by rw [hpt_len]; omega
  rw [refPart_set_wsort_sim,
    swp_array_i64_pack_eq_i32 h.sim_sig pt hpt_ev
      (by rw [hpt_len]; unfold dimacsBound at hmv_lt; omega),
    array_scratch_eq_kitten hL hscr_L, hE_eq, kittenMem_eq_sim, hk_split, hfl_addr, hvl_addr]
  dsimp only [FullHdr.At] at hmc ⊢
  simp only [← sep_assoc] at hmc ⊢
  exact sep_cast hmc (congrArg (· ⋆ kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R)
    (refPart_perm10_post _ _ _ _ _ _ _ _ _ _))

/-! ## Modular Sub-WP Helpers -/

private def refPartElseGt1Expr (pWsort : BitVec 64) (cnt out : BitVec 32)
    (Jf : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group
    (fun _ => Blocks.cons (fun p : Tup Val [i32] => Expr.jump Jf (Arg.var p.fst, ())) Blocks.nil)
    (fun Js =>
      Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var cnt, Arg.imm 1, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var out, ())) fun z =>
         Expr.let_ (Op.mk (.mul i64) (Arg.var z.fst, Arg.imm 4, ())) fun o =>
         Expr.let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var o.fst, ())) fun a =>
         Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var a.fst)
           (Expr.let_ (Op.mk (.add i32) (Arg.var out, Arg.imm 1, ())) fun o1 =>
            Expr.jump Js.fst (Arg.var o1.fst, ())))
        (Expr.jump Js.fst (Arg.var out, ())))

private theorem refPart_else_gt1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pWsort : BitVec 64} {cnt out : BitVec 32} {p2 : List (BitVec 32)}
    {Rf1 Rf2 : Mem 64 → Prop} {m : Mem 64} {Jf : Cont [i32]}
    (hcnt_ne1 : cnt ≠ 1#32)
    (hm : (array (t := i32) pWsort p2 ⋆ Rf1 ⋆ Rf2) m)
    (hgt_inb : 1 < cnt.toNat → out.toNat < p2.length)
    (hGt1 : 1 < cnt.toNat → ∀ m',
      (array (t := i32) pWsort (p2.set out.toNat 0xFFFFFFFF#32) ⋆ Rf1 ⋆ Rf2) m' →
      Jf (out + 1, ()) m')
    (hZero : cnt.toNat = 0 → Jf (out, ()) m) :
    wp Γ Q X (refPartElseGt1Expr pWsort cnt out Jf) m := by
  unfold refPartElseGt1Expr
  refine wp_join_state (fun x : BitVec 32 × List (BitVec 32) => (x.1, ()))
    (fun (o', _) m' => Jf (o', ()) m')
    (fun _ _ _ h => by rw [Blocks.get_here]; exact h)
    (fun Js hJs => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hgt : 1 < cnt.toNat := by assumption
            have hinb : out.toNat < p2.length := hgt_inb hgt
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ p2' hp2' _ hm'
                rw [hp2'] at hm'
                exact hJs (out + 1, p2') _ (hGt1 hgt _ (sep_cast hm' (by simp only [sep_assoc])))
        · ftactic =>
            have h0 := refPart_bv32_zero_of_ne1_nlt1 hcnt_ne1 (by assumption)
            exact hJs (out, p2) m (hZero h0))

private def refPartCopyExpr (pPart pWsort : BitVec 64) (out_n : BitVec 32) :
    Expr Val Cont [i32] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun p : Tup Val [i32] =>
          Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var out_n, ())) fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.fst, ())) fun z1 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var z1.fst, Arg.imm 4, ())) fun o1 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var pPart, Arg.var o1.fst, ())) fun a1 =>
             Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.fst, ())) fun z2 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var z2.fst, Arg.imm 4, ())) fun o2 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var o2.fst, ())) fun a2 =>
             Expr.load i32 (Arg.var a2.fst) fun ld =>
             Expr.store (t := i32) (Arg.var ld) (Arg.var a1.fst)
               (Expr.let_ (Op.mk (.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun ci1 =>
                Expr.jump Js.fst (Arg.var ci1.fst, ())))
            (Expr.ret (Arg.var out_n, ())))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

private theorem refPart_copy_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pPart pWsort : BitVec 64} {out_n : BitVec 32} {max_vars : Nat}
    {part0 p2 : List (BitVec 32)} {Rro : Mem 64 → Prop} {ml : Mem 64}
    (_hmv_30 : max_vars < 2 ^ 30) (hout_le : out_n.toNat ≤ 2 * max_vars)
    (hpart0_len : part0.length = 2 * max_vars) (hp2_len : p2.length = 2 * max_vars)
    (hml : (array (t := i32) pWsort p2 ⋆ array (t := i32) pPart part0 ⋆ Rro) ml)
    (hDone : ∀ (pt : List (BitVec 32)) (mc : Mem 64),
      pt.length = 2 * max_vars → (∀ i < out_n.toNat, pt[i]? = p2[i]?) →
      (array (t := i32) pPart pt ⋆ array (t := i32) pWsort p2 ⋆ Rro) mc →
      Q (out_n, ()) mc) :
    wp Γ Q X (refPartCopyExpr pPart pWsort out_n) ml := by
  unfold refPartCopyExpr
  refine wp_loop_inv (ts := [i32])
    (fun (ci, ()) mc =>
      ci.toNat ≤ out_n.toNat ∧
      ∃ pt : List (BitVec 32),
        pt.length = 2 * max_vars ∧
        (∀ i < ci.toNat, pt[i]? = p2[i]?) ∧
        (array (t := i32) pPart pt ⋆ array (t := i32) pWsort p2 ⋆ Rro) mc)
    (fun (ci, ()) _ => out_n.toNat - ci.toNat) ?_ ?_
  · intro _ hJc
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨Nat.zero_le _, part0, hpart0_len, fun _ h => absurd h (Nat.not_lt_zero _),
          sep_cast hml (by ac_rfl)⟩
  · rintro _ ⟨ci, ⟨⟩⟩ mc ⟨hci_le, pt, hpt_len, hpt_eq, hmc⟩ hJc
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < out_n.toNat := by assumption
          have hci1 : (ci + 1).toNat = ci.toNat + 1 := by grind
          rw [hci1]; omega
      · ftactic =>
          rename_i _ pt' hpt' _ hmc'
          have hci_lt : ci.toNat < out_n.toNat := by assumption
          have hci_inb2 : ci.toNat < p2.length := by rw [hp2_len]; omega
          have hci_inbt : ci.toNat < pt.length := by rw [hpt_len]; omega
          have hci1 : (ci + 1).toNat = ci.toNat + 1 := by grind
          refine ⟨by rw [hci1]; omega, pt', by rw [hpt', List.length_set, hpt_len],
            fun i hi => ?_, sep_cast hmc' (by ac_rfl)⟩
          rw [hci1] at hi; rw [hpt']
          by_cases hie : i = ci.toNat
          · subst hie
            rw [List.getElem?_set_self hci_inbt, List.getElem?_eq_getElem hci_inb2]
          · rw [List.getElem?_set_ne (by omega)]; exact hpt_eq i (by omega)
      · ftactic =>
          have hge : ¬(ci.toNat < out_n.toNat) := by assumption
          have hci_eq : ci.toNat = out_n.toNat := by omega
          rw [hci_eq] at hpt_eq
          exact hDone pt mc hpt_len hpt_eq hmc

private def refPartStorePushExpr (pWsort : BitVec 64) (other out cnt : BitVec 32)
    (Jk : Cont [i32, i32]) : Expr Val Cont [i32] :=
  Expr.store (t := i32) (Arg.var other) (Arg.var (pWsort + BitVec.setWidth 64 out * 4))
    (Expr.let_ (Op.mk (.add i32) (Arg.var out, Arg.imm 1, ())) fun o1 =>
     Expr.let_ (Op.mk (.add i32) (Arg.var cnt, Arg.imm 1, ())) fun c1 =>
     Expr.jump Jk (Arg.var o1.fst, Arg.var c1.fst, ()))

private theorem refPart_store_push_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pWsort : BitVec 64} {other out cnt : BitVec 32} {p2 : List (BitVec 32)}
    {Rf1 Rf2 : Mem 64 → Prop} {m : Mem 64} {Jk : Cont [i32, i32]}
    (hout_inb : out.toNat < p2.length)
    (hm : (array (t := i32) pWsort p2 ⋆ Rf1 ⋆ Rf2) m)
    (hNext : ∀ m', (array (t := i32) pWsort (p2.set out.toNat other) ⋆ Rf1 ⋆ Rf2) m' →
      Jk (out + 1, cnt + 1, ()) m') :
    wp Γ Q X (refPartStorePushExpr pWsort other out cnt Jk) m := by
  unfold refPartStorePushExpr
  have hout_inb64 : (out.setWidth 64).toNat < p2.length := by grind
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ p2' hp2' _ hm'
      rw [hp2'] at hm'
      exact sep_cast hm' (by simp only [sep_assoc])

private theorem refPart_pass2_ge2 {part0 : List (BitVec 32)} {kvals : List (BitVec 8)}
    {nv mv pn p ec : Nat} {out_mid out2 nf : BitVec 32} {p2_mid p2_2 : List (BitVec 32)}
    (hpart : SweepPartU32Ok nv mv pn part0) (hpec : p ≤ ec) (hec_lt : ec < pn) (hknv_mv : nv ≤ mv)
    (hns_ec1 : swpPartNonSent part0 (ec + 1) = swpPartNonSent part0 ec)
    (hns_ec : swpPartNonSent part0 ec = swpPartNonSent part0 p + (ec - p))
    (hns_le : swpPartNonSent part0 ec ≤ nv)
    (hcnt_sum :
      refPartCountVal part0 kvals 1#8 p ec + refPartCountVal part0 kvals 2#8 p ec ≤ ec - p)
    (hstm : RefStageInv part0 nv mv
      (swpPartNonSent part0 p + refPartCountVal part0 kvals 1#8 p ec)
      (fun r => r < p ∨ (p ≤ r ∧ r < ec ∧ kvals[(part0[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8))
      out_mid p2_mid)
    (hp2 : RefPassInv part0 kvals 2#8 mv p out_mid.toNat ec out2.toNat nf.toNat p2_mid p2_2)
    (hgt : 1 < nf.toNat) (hmv30 : mv < 2 ^ 30) :
    RefStageInv part0 nv mv (swpPartNonSent part0 (ec + 1)) (fun r => r < ec + 1)
      (out2 + 1) (p2_2.set out2.toNat 0xFFFFFFFF#32) :=
  refStage_finish_ge2 hpart hec_lt hknv_mv (by rw [hns_ec1]; omega)
    (by rw [hns_ec1, hns_ec]; omega)
    (fun r hr => by rcases hr with h | ⟨_, h, _⟩ <;> omega)
    (fun r1 r2 h1 h2p h2e h2kv => by
      rcases h1 with hlt | ⟨_, _, h1kv⟩
      · omega
      · intro heq; subst heq; rw [h1kv] at h2kv; cases h2kv)
    (fun r hr => by rcases hr with h | ⟨_, h, _⟩ <;> omega)
    (fun _ _ hr2 _ => by omega) hstm hp2 hgt rfl hmv30

private theorem refPart_pass1_ge2 {part0 : List (BitVec 32)} {kvals : List (BitVec 8)}
    {nv mv pn p ec : Nat} {out_n out1 nt : BitVec 32} {p2 p2_1 : List (BitVec 32)}
    (hpart : SweepPartU32Ok nv mv pn part0) (hpec : p ≤ ec) (hec_lt : ec < pn) (hknv_mv : nv ≤ mv)
    (hns_ec : swpPartNonSent part0 ec = swpPartNonSent part0 p + (ec - p))
    (hns_le : swpPartNonSent part0 ec ≤ nv)
    (hcnt_sum :
      refPartCountVal part0 kvals 1#8 p ec + refPartCountVal part0 kvals 2#8 p ec ≤ ec - p)
    (hst0 : RefStageInv part0 nv mv (swpPartNonSent part0 p) (fun r => r < p) out_n p2)
    (hp1 : RefPassInv part0 kvals 1#8 mv p out_n.toNat ec out1.toNat nt.toNat p2 p2_1)
    (hgt : 1 < nt.toNat) (hmv30 : mv < 2 ^ 30) :
    RefStageInv part0 nv mv (swpPartNonSent part0 p + refPartCountVal part0 kvals 1#8 p ec)
      (fun r => r < p ∨ (p ≤ r ∧ r < ec ∧ kvals[(part0[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8))
      (out1 + 1) (p2_1.set out1.toNat 0xFFFFFFFF#32) :=
  refStage_finish_ge2 hpart hec_lt hknv_mv (by omega) (by omega)
    (fun _ hr => by omega) (fun _ _ h1 h2 _ _ => by omega)
    (fun _ h => Or.inl h) (fun _ h1 h2 h3 => Or.inr ⟨h1, h2, h3⟩)
    hst0 hp1 hgt rfl hmv30

private theorem refPart_pass_le1_step {part0 : List (BitVec 32)} {kvals : List (BitVec 8)}
    {val : BitVec 8} {nv mv p ec : Nat} {ns1 ns2 : Nat} {S1 S2 : Nat → Prop}
    {out_start out_end cnt : BitVec 32} {p2_0 p2_1 : List (BitVec 32)}
    (hns : ns1 ≤ ns2) (hS : ∀ r, S1 r → S2 r)
    (hst : RefStageInv part0 nv mv ns1 S1 out_start p2_0)
    (hp : RefPassInv part0 kvals val mv p out_start.toNat ec out_end.toNat cnt.toNat p2_0 p2_1)
    {out_next : BitVec 32} (ho : out_next.toNat = out_start.toNat) :
    RefStageInv part0 nv mv ns2 S2 out_next p2_1 := by
  have hp' := hp; rw [hp.2.1] at hp'
  exact refStage_finish_le1 hns ho hS hst hp'

/-! ## WP Soundness Proof -/

/-- FrameCalc WP soundness proof for `kissat_sweep_refine_partition_stack`. -/
public theorem kissat_sweep_refine_partition_stack_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, sweepRefinePartStackSpec args m Q X →
      Func.wp Γ kissat_sweep_refine_partition_stack_body args m Q X := by
  rintro ⟨hp, nv, part_n, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hk, hlen, hnv_L, heff, hknv_eff, hknv_mv, hkext_lt, hpart_ok, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf; let E := kittenSubOf L ks.max_v.toNat
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hmcl_len : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have hws_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := by
    have := hk.1.dense.max_vars_lt; unfold dimacsBound at this; omega
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hk.1.dense.cur_vars_le
  have hknv_mv' : ks.nv.toNat ≤ h.max_vars.toNat := hknv_mv
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hk.2
  have hL : L.Valid := kittenLayoutOfCap_valid hk.2 hk.1.scratch_cap_lt
  have hmv_nat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  have hmv_nz : L.mv32 ≠ 0#32 := fun hz => by
    have : L.maxV = 0 := by rw [← hmv_nat, hz]; rfl
    have hge : 512 ≤ L.maxV := hL.1; omega
  unfold Func.wp kissat_sweep_refine_partition_stack_body; sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV; dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : kittenMaxVars h.scratch_cap.toNat % 2 ^ 64 % 2 ^ 32 < nv.toNat := by
              assumption
            have hmv_to : kittenMaxVars h.scratch_cap.toNat % 2 ^ 64 % 2 ^ 32 = L.maxV := by
              have := congrArg BitVec.toNat hmv_eq; simpa [hmv_nat] using this
            change nv.toNat ≤ L.maxV at hnv_L; omega
        · ftactic =>
            obtain ⟨_, hL_scr, hE, hkh_len, h21, hkext_len, hkext_get, hknv_le_L, hkvals_ge,
              hk_split, hm_pre⟩ := refPart_unpack_setup hk hlen heff hknv_eff hm; clear hm
            let part0 := swpUnpackU64List vs.sim_sig
            have hpart0_len : part0.length = 2 * h.max_vars.toNat := by
              rw [swpUnpackU64List_length, hsig_len]
            have hpart0_ok := sweepPartStackOk_to_u32 hpart_ok
            have hpart_ns_le := swpPartNonSent_le_ks_nv hpart0_ok
            let k_pre := (vs.scratch_buf.take L.k6Base).take (1280 + L.maxV)
            let k_ext_sl := (vs.scratch_buf.take L.k6Base).drop (1280 + L.maxV)
            let k_ext_ptr := h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32) * 4#64
            let Ridle : Mem 64 → Prop := array (t := i32) h.scratch_buf k_pre ⋆
              array (t := i32) (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf) ks.flags ⋆
              kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
            let Rread : Mem 64 → Prop := array (t := i8) h.values vs.values ⋆
              array (t := i32) h.min_clr vs.min_clr ⋆ array (t := i32) k_ext_ptr k_ext_sl ⋆
              array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals
            let Rhdr : Mem 64 → Prop :=
              Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks)
            let Rro : Mem 64 → Prop := Rread ⋆ Rhdr ⋆ Ridle
            have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
                BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by grind
            rw [hmv_eq, sim_kPtr_eq L hL h.scratch_buf]
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [h21 (by rw [hkh_len]; omega), swp_ptr_vals (L.kPtr h.scratch_buf) hE, hvl_addr]
                have hm_loop0 : (array (t := i32) h.wsort vs.wsort ⋆
                    array (t := i32) h.sim_sig part0 ⋆ Rro) m := refPart_pre_to_loop0 hm_pre
                clear hm_pre
                let OuterInv (out_n p : BitVec 32) (ml : Mem 64) : Prop :=
                  p.toNat ≤ part_n.toNat ∧ ∃ p2 : List (BitVec 32),
                    RefStageInv part0 ks.nv.toNat h.max_vars.toNat
                      (swpPartNonSent part0 p.toNat) (fun r => r < p.toNat) out_n p2 ∧
                    (array (t := i32) h.wsort p2 ⋆ array (t := i32) h.sim_sig part0 ⋆ Rro) ml
                refine wp_loop_inv (ts := [i32, i32])
                  (fun (out_n, p, ()) ml => OuterInv out_n p ml)
                  (fun (_, p, ()) _ => part_n.toNat - p.toNat) ?_ ?_
                · intro _ hJ; sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨Nat.zero_le _, vs.wsort,
                        ⟨by simp [swpPartNonSent_zero], Or.inl rfl, hws_len,
                          refPart_u32_zero _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
                        hm_loop0⟩
                · rintro _ ⟨out_n, p, ⟨⟩⟩ ml ⟨hp_le, p2, hst0, hml⟩ hJ
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hp_lt : p.toNat < part_n.toNat := by assumption
                        have hpart_last := hpart0_ok.2.2.1 (by omega)
                        refine wp_loop_inv (ts := [i32])
                          (fun (ec, ()) me =>
                            me = ml ∧ p.toNat ≤ ec.toNat ∧ ec.toNat < part_n.toNat ∧
                            ∀ i, p.toNat ≤ i → i < ec.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
                          (fun (ec, ()) _ => part_n.toNat - ec.toNat) ?_ ?_
                        · intro _ hJe; sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, Nat.le_refl _, hp_lt, fun _ h1 h2 => by omega⟩
                        · rintro _ ⟨ec, ⟨⟩⟩ me ⟨hme, hpec, hec_lt, hne_ec⟩ hJe
                          rw [Blocks.get_here]; dsimp only; subst hme
                          have hec_inb : ec.toNat < part0.length := by
                            rw [hpart0_len]; have := hpart0_ok.1; omega
                          have hec_inb64 : (ec.setWidth 64).toNat < part0.length := by grind
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hne_l := refPart_ec_ne_last hec_inb hpart_last (by assumption)
                                have hec1 : (ec + 1).toNat = ec.toNat + 1 := by
                                  have := hpart0_ok.1; grind
                                rw [hec1]; omega
                            · ftactic =>
                                have hne_v : part0[ec.toNat]'hec_inb ≠ 0xFFFFFFFF#32 := by
                                  assumption
                                have hne_l := refPart_ec_ne_last hec_inb hpart_last hne_v
                                have hec1 : (ec + 1).toNat = ec.toNat + 1 := by
                                  have := hpart0_ok.1; grind
                                refine ⟨rfl, by rw [hec1]; omega, by rw [hec1]; omega,
                                  fun i h1 h2 => ?_⟩
                                rw [hec1] at h2
                                by_cases hie : i = ec.toNat
                                · subst hie; rw [List.getElem?_eq_getElem hec_inb]; exact hne_v
                                · exact hne_ec i h1 (by omega)
                            · ftactic =>
                                have hns_ec := refPart_nonSent_class hpec hne_ec
                                have hns_ec_le : swpPartNonSent part0 ec.toNat ≤ ks.nv.toNat :=
                                  Nat.le_trans (swpPartNonSent_mono (by omega)) hpart_ns_le
                                have hcnt_sum := refPartCountVal_sum_le part0 ks.vals hpec
                                refine wp_loop_inv (ts := [i32, i32, i32])
                                  (fun (out1, nt, q, ()) m1 =>
                                    p.toNat ≤ q.toNat ∧ q.toNat ≤ ec.toNat ∧ ∃ p2_1,
                                      RefPassInv part0 ks.vals 1#8 h.max_vars.toNat
                                        p.toNat out_n.toNat q.toNat out1.toNat nt.toNat p2 p2_1 ∧
                                      (array (t := i32) h.wsort p2_1 ⋆
                                        array (t := i32) h.sim_sig part0 ⋆ Rro) m1)
                                  (fun (_, _, q, ()) _ => ec.toNat - q.toNat) ?_ ?_
                                · intro _ hJ1
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ⟨Nat.le_refl _, hpec, p2,
                                        refPassInv_init hst0.2.2.1, hml⟩
                                · rintro _ ⟨out1, nt, q, ⟨⟩⟩ m1 ⟨hpq, hqe, p2_1, hp1, hm1⟩ hJ1
                                  rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hq_lt : q.toNat < ec.toNat := by assumption
                                        have hq_ne := hne_ec q.toNat hpq hq_lt
                                        obtain ⟨hq_inb, _, _, _, _, hkv_inb⟩ :=
                                          refPart_iter_bounds hpart0_ok hpart0_len hmcl_len hval_len
                                            hkext_len hkvals_ge hknv_mv hknv_le_L hcv_le (by omega)
                                            hkext_get hkext_lt hpq hq_lt hec_lt hq_ne
                                        have hq1 : (q + 1).toNat = q.toNat + 1 := by
                                          have := hpart0_ok.1; grind
                                        have hskip := refPassInv_skip hpq hp1
                                        dsimp only [Rro, Rread] at hm1
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => rw [hq1]; omega
                                          · ftactic =>
                                              exact ⟨by rw [hq1]; omega, by rw [hq1]; omega, p2_1,
                                                by rw [hq1]; exact hskip, hm1⟩
                                          · ftactic => rw [hq1]; omega
                                          · ftactic =>
                                              exact ⟨by rw [hq1]; omega, by rw [hq1]; omega, p2_1,
                                                by rw [hq1]; exact hskip, hm1⟩
                                          · ftactic =>
                                              refine wp_join_state
                                                (fun x : BitVec 32 × BitVec 32 × List (BitVec 32) =>
                                                  (x.1, x.2.1, ()))
                                                (fun (o', nt', p2') m' =>
                                                  RefPassInv part0 ks.vals 1#8 h.max_vars.toNat
                                                    p.toNat out_n.toNat (q.toNat + 1)
                                                    o'.toNat nt'.toNat p2 p2' ∧
                                                  (array (t := i32) h.wsort p2' ⋆
                                                    array (t := i32) h.sim_sig part0 ⋆ Rro) m')
                                                (fun _ _ _ hfin => by
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => rw [hq1]; omega
                                                    · ftactic =>
                                                        exact ⟨by rw [hq1]; omega,
                                                          by rw [hq1]; omega, _,
                                                          by rw [hq1]; exact hfin.1, hfin.2⟩)
                                                (fun Jk1 hJk1 => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        let idx := (part0[q.toNat]'hq_inb).toNat
                                                        have hkv : ks.vals[idx]'hkv_inb = 1#8 := by
                                                          have hc : BitVec.setWidth 32
                                                              (ks.vals[idx]'hkv_inb) = 1#32 := by
                                                            assumption
                                                          grind
                                                        have := refPart_cnt_push_lt hpq hq_lt
                                                          hp1.2.2.1 hq_inb hkv_inb hkv
                                                        have hout_lt :
                                                            out1.toNat < 2 * h.max_vars.toNat := by
                                                          have := hst0.1; have := hp1.2.1; omega
                                                        exact refPart_store_push_wp
                                                          (by rw [hp1.1]; exact hout_lt) hm1
                                                          fun m' hm' =>
                                                            hJk1 (out1 + 1, nt + 1, _) m'
                                                              ⟨refPart_push_step hpart0_ok hmv_30
                                                                hpq hq_lt hec_lt hq_inb hkv_inb
                                                                hq_ne hkv hp1 hout_lt rfl, hm'⟩
                                                    · ftactic =>
                                                        exact hJk1 (out1, nt, p2_1) m1 ⟨hskip, hm1⟩)
                                    · ftactic =>
                                        have hq_eq : q.toNat = ec.toNat := by
                                          have hge : ¬(q.toNat < ec.toNat) := by assumption
                                          omega
                                        rw [hq_eq] at hp1
                                        let k_t :=
                                          refPartCountVal part0 ks.vals 1#8 p.toNat ec.toNat
                                        let S1 : Nat → Prop := fun r =>
                                          r < p.toNat ∨ (p.toNat ≤ r ∧ r < ec.toNat ∧
                                            ks.vals[(part0[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
                                        refine wp_join_state
                                          (fun x : BitVec 32 × List (BitVec 32) => (x.1, ()))
                                          (fun (out_mid, p2_mid) m_mid =>
                                            RefStageInv part0 ks.nv.toNat h.max_vars.toNat
                                              (swpPartNonSent part0 p.toNat + k_t) S1 out_mid
                                              p2_mid ∧
                                            (array (t := i32) h.wsort p2_mid ⋆
                                              array (t := i32) h.sim_sig part0 ⋆ Rro) m_mid)
                                          (fun _ (out_mid, p2_mid) m_mid ⟨hstm, hm_mid⟩ => by
                                            rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_loop_inv (ts := [i32, i32, i32])
                                                  (fun (out2, q2, nf, ()) m2 =>
                                                    p.toNat ≤ q2.toNat ∧ q2.toNat ≤ ec.toNat ∧
                                                    ∃ p2_2, RefPassInv part0 ks.vals 2#8
                                                      h.max_vars.toNat p.toNat out_mid.toNat
                                                      q2.toNat out2.toNat nf.toNat p2_mid p2_2 ∧
                                                      (array (t := i32) h.wsort p2_2 ⋆
                                                        array (t := i32) h.sim_sig part0 ⋆ Rro) m2)
                                                  (fun (_, q2, _, ()) _ => ec.toNat - q2.toNat)
                                                  ?_ ?_
                                                · intro _ hJ2
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact ⟨Nat.le_refl _, hpec, p2_mid,
                                                        refPassInv_init hstm.2.2.1, hm_mid⟩
                                                · rintro _ ⟨out2, q2, nf, ⟨⟩⟩ m2
                                                    ⟨hpq2, hqe2, p2_2, hp2, hm2⟩ hJ2
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have hq2_lt : q2.toNat < ec.toNat := by
                                                          assumption
                                                        have hq2_ne := hne_ec q2.toNat hpq2 hq2_lt
                                                        obtain ⟨hq2_inb, _, _, _, _, hkv2_inb⟩ :=
                                                          refPart_iter_bounds hpart0_ok hpart0_len
                                                            hmcl_len hval_len hkext_len hkvals_ge
                                                            hknv_mv hknv_le_L hcv_le (by omega)
                                                            hkext_get hkext_lt hpq2 hq2_lt hec_lt
                                                            hq2_ne
                                                        have hq2_1 :
                                                            (q2 + 1).toNat = q2.toNat + 1 := by
                                                          have := hpart0_ok.1; grind
                                                        have hskip2 := refPassInv_skip hpq2 hp2
                                                        dsimp only [Rro, Rread] at hm2
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic => rw [hq2_1]; omega
                                                          · ftactic =>
                                                              exact ⟨by rw [hq2_1]; omega,
                                                                by rw [hq2_1]; omega, p2_2,
                                                                by rw [hq2_1]; exact hskip2, hm2⟩
                                                          · ftactic => rw [hq2_1]; omega
                                                          · ftactic =>
                                                              exact ⟨by rw [hq2_1]; omega,
                                                                by rw [hq2_1]; omega, p2_2,
                                                                by rw [hq2_1]; exact hskip2, hm2⟩
                                                          · ftactic =>
                                                              refine wp_join_state
                                                                (fun x : BitVec 32 × BitVec 32 ×
                                                                  List (BitVec 32) =>
                                                                  (x.1, x.2.1, ()))
                                                                (fun (o', nf', p2') m' =>
                                                                  RefPassInv part0 ks.vals 2#8
                                                                    h.max_vars.toNat p.toNat
                                                                    out_mid.toNat (q2.toNat + 1)
                                                                    o'.toNat nf'.toNat p2_mid p2' ∧
                                                                  (array (t := i32) h.wsort p2' ⋆
                                                                    array (t := i32) h.sim_sig part0
                                                                    ⋆ Rro) m')
                                                                (fun _ _ _ hfin => by
                                                                  rw [Blocks.get_here]
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic => rw [hq2_1]; omega
                                                                    · ftactic =>
                                                                        exact ⟨by rw [hq2_1]; omega,
                                                                          by rw [hq2_1]; omega, _,
                                                                          by rw [hq2_1]
                                                                             exact hfin.1, hfin.2⟩)
                                                                (fun Jk2 hJk2 => by
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        let idx :=
                                                                          (part0[q2.toNat]'
                                                                            hq2_inb).toNat
                                                                        have hkv2 :
                                                                            ks.vals[idx]'hkv2_inb =
                                                                              2#8 := by
                                                                          have hc : BitVec.setWidth
                                                                            32 (ks.vals[idx]'
                                                                              hkv2_inb) = 2#32 := by
                                                                            assumption
                                                                          grind
                                                                        have := refPart_cnt_push_lt
                                                                          hpq2 hq2_lt hp2.2.2.1
                                                                          hq2_inb hkv2_inb hkv2
                                                                        have hout2_lt : out2.toNat <
                                                                            2 * h.max_vars.toNat :=
                                                                          by have := hstm.1
                                                                             have := hp2.2.1; omega
                                                                        exact refPart_store_push_wp
                                                                          (by rw [hp2.1]
                                                                              exact hout2_lt) hm2
                                                                          fun m' hm' => hJk2
                                                                            (out2 + 1, nf + 1, _) m'
                                                                            ⟨refPart_push_step
                                                                              hpart0_ok hmv_30 hpq2
                                                                              hq2_lt hec_lt hq2_inb
                                                                              hkv2_inb hq2_ne hkv2
                                                                              hp2 hout2_lt rfl, hm'⟩
                                                                    · ftactic =>
                                                                        exact hJk2 (out2, nf, p2_2)
                                                                          m2 ⟨hskip2, hm2⟩)
                                                    · ftactic =>
                                                        have hge : ¬(q2.toNat < ec.toNat) := by
                                                          assumption
                                                        have hq2_eq : q2.toNat = ec.toNat := by
                                                          omega
                                                        rw [hq2_eq] at hp2
                                                        have hec_p1 :
                                                            (ec + 1).toNat = ec.toNat + 1 := by
                                                          have := hpart0_ok.1; grind
                                                        have hns_ec1 :
                                                            swpPartNonSent part0 (ec + 1).toNat =
                                                              swpPartNonSent part0 ec.toNat := by
                                                          rw [hec_p1, swpPartNonSent_succ]
                                                          have heq : part0[ec.toNat]'hec_inb =
                                                              0xFFFFFFFF#32 := by assumption
                                                          rw [List.getElem?_eq_getElem hec_inb]
                                                          simp [heq]
                                                        have hS1_lt : ∀ r, S1 r →
                                                            r < (ec + 1).toNat := fun r hr => by
                                                          rw [hec_p1]
                                                          rcases hr with h1 | ⟨_, h2, _⟩ <;> omega
                                                        refine wp_join_state
                                                          (fun x : BitVec 32 × List (BitVec 32) =>
                                                            (x.1, ()))
                                                          (fun (out_f, p2_f) m_f =>
                                                            OuterInv out_f (ec + 1) m_f)
                                                          (fun _ _ _ houtf => by
                                                            rw [Blocks.get_here]
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic => rw [hec_p1]; omega
                                                              · ftactic => exact houtf)
                                                          (fun Jf2 hJf2 => by
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  have : nf = 1#32 := by assumption
                                                                  exact hJf2 (out2 - 1, p2_2) m2
                                                                    ⟨by rw [hec_p1]; omega, p2_2,
                                                                     refPart_pass_le1_step
                                                                      (by rw [hns_ec1, hns_ec]
                                                                          omega)
                                                                      hS1_lt hstm hp2
                                                                      (by have := hp2.2.1; grind),
                                                                     hm2⟩
                                                              · ftactic =>
                                                                  exact refPart_else_gt1_wp
                                                                    (by assumption) hm2
                                                                    (fun hgt => by
                                                                      rw [hp2.1]; have := hstm.1
                                                                      have := hp2.2.1
                                                                      have := hp2.2.2.1; omega)
                                                                    (fun hgt m' hm' =>
                                                                      hJf2 (out2 + 1, p2_2.set
                                                                        out2.toNat 0xFFFFFFFF#32) m'
                                                                        ⟨by rw [hec_p1]; omega, _,
                                                                         by
                                                                          rw [hec_p1]
                                                                          exact refPart_pass2_ge2
                                                                            hpart0_ok hpec hec_lt
                                                                            hknv_mv
                                                                            (by rw [← hec_p1]
                                                                                exact hns_ec1)
                                                                            hns_ec hns_ec_le
                                                                            hcnt_sum hstm hp2 hgt
                                                                            hmv_30, hm'⟩)
                                                                    (fun hnf0 =>
                                                                      hJf2 (out2, p2_2) m2
                                                                        ⟨by rw [hec_p1]; omega,
                                                                         p2_2, refPart_pass_le1_step
                                                                          (by rw [hns_ec1, hns_ec]
                                                                              omega)
                                                                          hS1_lt hstm hp2
                                                                          (by have := hp2.2.1
                                                                              grind), hm2⟩)))
                                          (fun Jf1 hJf1 => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have : nt = 1#32 := by assumption
                                                  exact hJf1 (out1 - 1, p2_1) m1
                                                    ⟨refPart_pass_le1_step (by omega)
                                                      (fun _ h => Or.inl h) hst0 hp1
                                                      (by have := hp1.2.1; grind), hm1⟩
                                              · ftactic =>
                                                  exact refPart_else_gt1_wp (by assumption) hm1
                                                    (fun hgt => by
                                                      rw [hp1.1]; have := hst0.1; have := hp1.2.1
                                                      have := hp1.2.2.1; omega)
                                                    (fun hgt m' hm' =>
                                                      hJf1 (out1 + 1, p2_1.set out1.toNat
                                                        0xFFFFFFFF#32) m'
                                                        ⟨refPart_pass1_ge2 hpart0_ok hpec hec_lt
                                                          hknv_mv hns_ec hns_ec_le hcnt_sum hst0 hp1
                                                          hgt hmv_30, hm'⟩)
                                                    (fun hnt0 =>
                                                      hJf1 (out1, p2_1) m1
                                                        ⟨refPart_pass_le1_step (by omega)
                                                          (fun _ h => Or.inl h) hst0 hp1
                                                          (by have := hp1.2.1; grind), hm1⟩))
                    · ftactic =>
                        exact refPart_copy_loop_wp hmv_30 hst0.2.2.2.1.1 hpart0_len hst0.2.2.1 hml
                          fun pt mc hpt_len hpt_eq hmc =>
                            hQ out_n p2 (swpPackU32List pt) mc hst0.2.2.1
                              (by rw [swpPackU32List_length, hpt_len]; omega)
                              (sweepPartStackOk_of_u32 (by rw [hpt_len]; omega)
                                (refPart_u32_eq_prefix hst0.2.2.2.1 hpt_eq))
                              (refPart_repack_post hk hscr_len hpt_len hL hL_scr hk_split
                                (by change (array _ _ ⋆ array _ _ ⋆ Rread ⋆ Rhdr ⋆ Ridle) mc
                                    dsimp only [Rro] at hmc
                                    exact sep_cast hmc (by simp only [sep_assoc])))

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
