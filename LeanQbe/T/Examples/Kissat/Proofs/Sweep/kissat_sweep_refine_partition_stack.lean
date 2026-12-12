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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_refine_partition_stack`
(`Proofs.Sweep.kissat_sweep_refine_partition_stack`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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
  simp only [sweepRefinePartStackArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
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
  have hsh : (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hand : (b &&& 1#32).toNat = b.toNat % 2 :=
    LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 1) b
  rw [BitVec.toNat_or, hsh, hand]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  cases k with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one b.toNat with h0 | h1
    · simp [Nat.testBit_zero, h0]
    · simp [Nat.testBit_zero, h1]
  | succ k' =>
    have h1 : (b.toNat % 2) / 2 = 0 := by omega
    have h2 : (2 * a.toNat + b.toNat % 2) / 2 = a.toNat := by omega
    have h3 : (2 * a.toNat) / 2 = a.toNat := by omega
    simp [Nat.testBit_succ, h1, h2, h3]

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
private noncomputable def refPartCountVal (part : List (BitVec 32)) (kvals : List (BitVec 8))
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
  have hop1 : (out_n + 1).toNat = out0.toNat + cnt + 1 := by
    change (out_n + 1#32).toNat = _
    rw [Common.bv32_add1_bv_toNat (by omega), hout_eq]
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
  have hshr : ((part[q]'hq_inb) >>> (1 : Nat)).toNat = (part[q]'hq_inb).toNat / 2 :=
    Common.bv32_shr1_toNat _
  have hov_mcl : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < mcl.length := by
    rw [hmcl_len, hshr]; omega
  have hov_kext : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < k_ext_sl.length := by
    rw [hkext_len, hshr]; omega
  have hgo : (((k_ext_sl[((part[q]'hq_inb) >>> (1 : Nat)).toNat]'hov_kext) <<< (1 : Nat)) |||
      ((part[q]'hq_inb) &&& 1#32)).toNat < vals.length := by
    have hki_lt : ((part[q]'hq_inb) >>> (1 : Nat)).toNat < maxV := by rw [hshr]; omega
    have hkeq : k_ext_sl[((part[q]'hq_inb) >>> (1 : Nat)).toNat]'hov_kext =
        scr[1280 + maxV + ((part[q]'hq_inb) >>> (1 : Nat)).toNat]?.getD 0#32 := by
      have hg := hkext_get _ hki_lt
      rw [List.getElem?_eq_getElem hov_kext] at hg; exact hg
    rw [hkeq]
    have hgv := hkext_lt ((part[q]'hq_inb) >>> (1 : Nat)).toNat (by rw [hshr]; omega)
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
  have ho_inc : (out_n + 1).toNat = out_n.toNat + 1 :=
    Common.bv32_add1_bv_toNat (by omega)
  have hc_inc : (cnt + 1).toNat = cnt.toNat + 1 :=
    Common.bv32_add1_bv_toNat (by have := hpass.2.1; omega)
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
      have h1 := hL.2.1; have hmv := kittenLayout_mv32_toNat hL; dsimp only [k_ext_ptr]
      change h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) = _
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, Common.bv32_setWidth64_toNat,
        BitVec.toNat_add, hmv, show ((1280 : BitVec 32)).toNat = 1280 from rfl]
      omega
    rw [had]
  have hfl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oFlags, BitVec.add_comm]
  have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oVals, BitVec.add_comm]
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
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oFlags, BitVec.add_comm]
  have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oVals, BitVec.add_comm]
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

private noncomputable def refPartElseGt1Expr (pWsort : BitVec 64) (cnt out : BitVec 32)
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

private noncomputable def refPartCopyExpr (pPart pWsort : BitVec 64) (out_n : BitVec 32) :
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
          have hci1 : (ci + 1).toNat = ci.toNat + 1 :=
            Common.bv32_add1_bv_toNat (by omega)
          rw [hci1]; omega
      · ftactic =>
          rename_i _ pt' hpt' _ hmc'
          have hci_lt : ci.toNat < out_n.toNat := by assumption
          have hci_inb2 : ci.toNat < p2.length := by rw [hp2_len]; omega
          have hci_inbt : ci.toNat < pt.length := by rw [hpt_len]; omega
          have hci1 : (ci + 1).toNat = ci.toNat + 1 :=
            Common.bv32_add1_bv_toNat (by omega)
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

private c0_subexpr_slice! refPartHeadSlice from kissat_sweep_refine_partition_stack_body at [] cut
  [kSetup at [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr_slice! refPartSetupSlice from kissat_sweep_refine_partition_stack_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF] cut
  [kOuter at [to_group]]

private c0_subexpr_slice! refPartOuterSlice from kissat_sweep_refine_partition_stack_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF, to_group] cut
  [kEndc at [to_group, body 0, to_jnz, jnzT, to_group],
   kCopy at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! refPartEndcSlice from kissat_sweep_refine_partition_stack_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF,
   to_group, to_group, body 0, to_jnz, jnzT, to_group] cut
  [kPass1 at [to_group, body 0, to_jnz, jnzF]]

private noncomputable def refPartFinishPassExpr (pWsort : BitVec 64) (cnt out : BitVec 32)
    (kNext : Val i32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group
    (fun _ => Blocks.cons (fun y : Tup Val [i32] => kNext y.fst) Blocks.nil)
    fun Js_f =>
      Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var cnt, Arg.imm 1, ())) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst)
        (Expr.let_ (Op.mk (.sub i32) (Arg.var out, Arg.imm 1, ())) fun y =>
         Expr.jump Js_f.fst (Arg.var y.fst, ()))
        (refPartElseGt1Expr pWsort cnt out Js_f.fst)

private noncomputable def refPartFilterIterExpr
    (pPart pValues pMclr pWsort kExtPtr kValsPtr : BitVec 64)
    (tv32 q out cnt : BitVec 32)
    (mkJump : Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var q, ())) fun p_3 =>
  Expr.let_ (Op.mk (.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pPart, Arg.var p_4.fst, ())) fun p_5 =>
  Expr.load i32 (Arg.var p_5.fst) fun other =>
  Expr.let_ (Op.mk (.add i32) (Arg.var q, Arg.imm 1, ())) fun qNext =>
  Expr.let_ (Op.mk (.lshr i32) (Arg.var other, Arg.imm 1, ())) fun p_7 =>
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_7.fst, ())) fun p_8 =>
  Expr.let_ (Op.mk (.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pMclr, Arg.var p_9.fst, ())) fun p_10 =>
  Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
  Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ld_1, Arg.imm 0, ())) fun p_11 =>
  Expr.jnz (Arg.var p_11.fst)
    (mkJump (Arg.var out) (Arg.var cnt) (Arg.var qNext.fst))
    (Expr.let_ (Op.mk (.lshr i32) (Arg.var other, Arg.imm 1, ())) fun p_12 =>
     Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_12.fst, ())) fun p_13 =>
     Expr.let_ (Op.mk (.mul i64) (Arg.var p_13.fst, Arg.imm 4, ())) fun p_14 =>
     Expr.let_ (Op.mk (.add i64) (Arg.var kExtPtr, Arg.var p_14.fst, ())) fun p_15 =>
     Expr.load i32 (Arg.var p_15.fst) fun ld_2 =>
     Expr.let_ (Op.mk (.shl i32) (Arg.var ld_2, Arg.imm 1, ())) fun p_16 =>
     Expr.let_ (Op.mk (.and i32) (Arg.var other, Arg.imm 1, ())) fun p_17 =>
     Expr.let_ (Op.mk (.or i32) (Arg.var p_16.fst, Arg.var p_17.fst, ())) fun p_18 =>
     Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_18.fst, ())) fun p_19 =>
     Expr.let_ (Op.mk (.add i64) (Arg.var pValues, Arg.var p_19.fst, ())) fun p_20 =>
     Expr.load i8 (Arg.var p_20.fst) fun ld_3 =>
     Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p_21 =>
     Expr.let_ (Op.mk (.sext 8 32) (Arg.var ld_3, ())) fun p_22 =>
     Expr.let_ (Op.mk (.sext 8 32) (Arg.var p_21.fst, ())) fun p_23 =>
     Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var p_22.fst, Arg.var p_23.fst, ())) fun p_24 =>
     Expr.jnz (Arg.var p_24.fst)
       (mkJump (Arg.var out) (Arg.var cnt) (Arg.var qNext.fst))
       (Expr.group
         (fun _ => Blocks.cons (fun p : Tup Val [i32, i32] =>
           mkJump (Arg.var p.fst) (Arg.var p.snd.fst) (Arg.var qNext.fst)) Blocks.nil)
         fun Js =>
         Expr.let_ (Op.mk (.zext 32 64) (Arg.var other, ())) fun p =>
         Expr.let_ (Op.mk (.add i64) (Arg.var kValsPtr, Arg.var p.fst, ())) fun p =>
         Expr.load i8 (Arg.var p.fst) fun ld =>
         Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm tv32, ())) fun p =>
         Expr.let_ (Op.mk (.zext 8 32) (Arg.var ld, ())) fun p_1 =>
         Expr.let_ (Op.mk (.zext 8 32) (Arg.var p.fst, ())) fun p =>
         Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var p_1.fst, Arg.var p.fst, ())) fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ (Op.mk (.zext 32 64) (Arg.var out, ())) fun p =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var p.fst, ())) fun p =>
            Expr.store (t := i32) (Arg.var other) (Arg.var p.fst)
              (Expr.let_ (Op.mk (.add i32) (Arg.var out, Arg.imm 1, ())) fun p =>
               Expr.let_ (Op.mk (.add i32) (Arg.var cnt, Arg.imm 1, ())) fun p_2 =>
               Expr.jump Js.fst (Arg.var p.fst, Arg.var p_2.fst, ())))
           (Expr.jump Js.fst (Arg.var out, Arg.var cnt, ()))))

private noncomputable def refPartPass2Expr
    (pPart pValues pMclr pWsort kExtPtr kValsPtr : BitVec 64)
    (out_mid p ec : BitVec 32) (Jouter : Cont [i32, i32]) : Expr Val Cont [i32] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun x : Tup Val [i32, i32, i32] =>
          Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var x.snd.fst, Arg.var ec, ())) fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (refPartFilterIterExpr pPart pValues pMclr pWsort kExtPtr kValsPtr
              2 x.snd.fst x.fst x.snd.snd.fst
              (fun o c qn => Expr.jump Js.fst (o, qn, c, ())))
            (refPartFinishPassExpr pWsort x.snd.snd.fst x.fst fun y =>
              Expr.let_ (Op.mk (.add i32) (Arg.var ec, Arg.imm 1, ())) fun p_3 =>
              Expr.jump Jouter (Arg.var y, Arg.var p_3.fst, ())))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var out_mid, Arg.var p, Arg.imm 0, ()))

private noncomputable def refPartPass1Ast
    (pPart pValues pMclr pWsort kExtPtr kValsPtr : BitVec 64)
    (out_n p ec : BitVec 32) (Jouter : Cont [i32, i32]) : Expr Val Cont [i32] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun x : Tup Val [i32, i32, i32] =>
          Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl)
            (Arg.var x.snd.snd.fst, Arg.var ec, ())) fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (refPartFilterIterExpr pPart pValues pMclr pWsort kExtPtr kValsPtr
              1 x.snd.snd.fst x.fst x.snd.fst
              (fun o c qn => Expr.jump Js.fst (o, c, qn, ())))
            (refPartFinishPassExpr pWsort x.snd.fst x.fst fun out_mid =>
              refPartPass2Expr pPart pValues pMclr pWsort kExtPtr kValsPtr out_mid p ec Jouter))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var out_n, Arg.imm 0, Arg.var p, ()))

private noncomputable def refPartEndcAst
    (pPart pValues pMclr pWsort kExtPtr kValsPtr : BitVec 64)
    (out_n p : BitVec 32) (Jouter : Cont [i32, i32]) : Expr Val Cont [i32] :=
  refPartEndcSlice pPart p fun ec =>
    refPartPass1Ast pPart pValues pMclr pWsort kExtPtr kValsPtr out_n p ec Jouter

private noncomputable def refPartOuterAst
    (pPart pValues pMclr pWsort kExtPtr kValsPtr : BitVec 64)
    (part_n : BitVec 32) : Expr Val Cont [i32] :=
  refPartOuterSlice part_n
    (fun Jouter out_n p =>
      refPartEndcAst pPart pValues pMclr pWsort kExtPtr kValsPtr out_n p Jouter.fst)
    (fun out_n => refPartCopyExpr pPart pWsort out_n)

private noncomputable def refPartSetupAst (hp : Val i64) (part_n mv : Val i32) :
    Expr Val Cont [i32] :=
  refPartSetupSlice hp mv fun pPart pWsort kExtPtr pValues pMclr kValsPtr =>
    refPartOuterAst pPart pValues pMclr pWsort kExtPtr kValsPtr part_n

private noncomputable def refPartTopAst (hp : Val i64) (nv part_n : Val i32) :
    Expr Val Cont [i32] :=
  refPartHeadSlice hp nv fun mv => refPartSetupAst hp part_n mv

set_option maxRecDepth 8192 in
private theorem refPartTopAst_eq (hp : Val i64) (nv part_n : Val i32) :
    kissat_sweep_refine_partition_stack_body Val Cont (hp, nv, part_n, ()) =
      refPartTopAst hp nv part_n :=
  rfl

attribute [irreducible] refPartElseGt1Expr refPartCopyExpr
  refPartFinishPassExpr refPartFilterIterExpr refPartPass2Expr refPartPass1Ast
  refPartEndcAst refPartOuterAst refPartSetupAst refPartTopAst

private theorem refPart_kv_eq_of_zext {kv : BitVec 8} {tv32 : BitVec 32} {tv8 : BitVec 8}
    (htv : tv8.toNat = tv32.toNat) (hc : BitVec.setWidth 32 kv = tv32) : kv = tv8 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat hc
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans kv.isLt (by decide))] at h1
  exact h1.trans htv.symm

private theorem refPart_filter_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pPart pValues pMclr pWsort kExtPtr kValsPtr : BitVec 64}
    {tv32 : BitVec 32} {tv8 : BitVec 8}
    {part0 k_ext_sl p2_0 p2 : List (BitVec 32)} {vals kvals : List (BitVec 8)}
    {mcl : List (BitVec 32)} {scr : List (BitVec 32)}
    {ks_nv max_vars cur_vars maxV part_n p out0 ec : Nat}
    {q out cnt : BitVec 32} (Rrest : Mem 64 → Prop) {m : Mem 64}
    {mkJump : Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont [i32]}
    (htv32 : BitVec.setWidth 32 (BitVec.setWidth 8 tv32) = tv32)
    (htv8 : tv8.toNat = tv32.toNat)
    (hmv_30 : max_vars < 2 ^ 30) (hcv_le : cur_vars ≤ max_vars)
    (hval_len : vals.length = 2 * max_vars) (hmcl_len : mcl.length = max_vars)
    (hpart0_len : part0.length = 2 * max_vars)
    (hpart0_ok : SweepPartU32Ok ks_nv max_vars part_n part0)
    (hknv_mv : ks_nv ≤ max_vars) (hknv_L : ks_nv ≤ maxV)
    (hkext_len : k_ext_sl.length = maxV) (hkvals_ge : 2 * ks_nv ≤ kvals.length)
    (hkext_get : ∀ i < maxV, k_ext_sl[i]?.getD 0#32 = scr[1280 + maxV + i]?.getD 0#32)
    (hkext_lt : ∀ kv < ks_nv, (scr[1280 + maxV + kv]?.getD 0#32).toNat < cur_vars)
    (hpq : p ≤ q.toNat) (hq_lt : q.toNat < ec) (hec_lt : ec < part_n)
    (hq_ne : part0[q.toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hout_bd : 2 * out0 + 3 * refPartCountVal part0 kvals tv8 p ec ≤ 3 * ks_nv)
    (hpass : RefPassInv part0 kvals tv8 max_vars p out0 q.toNat out.toNat cnt.toNat p2_0 p2)
    (hm : (array (t := i32) pWsort p2 ⋆ array (t := i32) pPart part0 ⋆
      ((array (t := i8) pValues vals ⋆ array (t := i32) pMclr mcl ⋆
        array (t := i32) kExtPtr k_ext_sl ⋆ array (t := i8) kValsPtr kvals) ⋆ Rrest)) m)
    (hNext : ∀ (o' c' : BitVec 32) (p2' : List (BitVec 32)) (m' : Mem 64),
      RefPassInv part0 kvals tv8 max_vars p out0 (q + 1).toNat o'.toNat c'.toNat p2_0 p2' →
      (array (t := i32) pWsort p2' ⋆ array (t := i32) pPart part0 ⋆
        ((array (t := i8) pValues vals ⋆ array (t := i32) pMclr mcl ⋆
          array (t := i32) kExtPtr k_ext_sl ⋆ array (t := i8) kValsPtr kvals) ⋆ Rrest)) m' →
      wp Γ Q X (mkJump (Arg.var o') (Arg.var c') (Arg.var (q + 1))) m') :
    wp Γ Q X
      (refPartFilterIterExpr pPart pValues pMclr pWsort kExtPtr kValsPtr tv32 q out cnt mkJump)
      m := by
  unfold refPartFilterIterExpr
  obtain ⟨hq_inb, _, _, _, _, hkv_inb⟩ :=
    refPart_iter_bounds hpart0_ok hpart0_len hmcl_len hval_len hkext_len hkvals_ge
      hknv_mv hknv_L hcv_le (by omega) hkext_get hkext_lt hpq hq_lt hec_lt hq_ne
  have hq1 : (q + 1).toNat = q.toNat + 1 :=
    Common.bv32_add1_bv_toNat (by have := hpart0_ok.1; omega)
  have hskip := refPassInv_skip hpq hpass
  let Rro := (array (t := i8) pValues vals ⋆ array (t := i32) pMclr mcl ⋆
    array (t := i32) kExtPtr k_ext_sl ⋆ array (t := i8) kValsPtr kvals) ⋆ Rrest
  sym =>
    fsteps_nogrp
    · ftactic => exact hNext out cnt p2 m (hq1.symm ▸ hskip) hm
    · ftactic => exact hNext out cnt p2 m (hq1.symm ▸ hskip) hm
    · ftactic =>
        refine wp_join_state
          (fun x : BitVec 32 × BitVec 32 × List (BitVec 32) => (x.1, x.2.1, ()))
          (fun (o', c', p2') m' =>
            RefPassInv part0 kvals tv8 max_vars p out0 (q.toNat + 1) o'.toNat c'.toNat p2_0 p2' ∧
            (array (t := i32) pWsort p2' ⋆ array (t := i32) pPart part0 ⋆ Rro) m')
          (fun _ ⟨o', c', p2'⟩ m' ⟨hfin, hm'⟩ => by
            rw [Blocks.get_here]
            exact hNext o' c' p2' m' (hq1.symm ▸ hfin) hm')
          (fun Jk hJk => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hc : BitVec.setWidth 32 (kvals[(part0[q.toNat]'hq_inb).toNat]'hkv_inb) =
                      BitVec.setWidth 32 (BitVec.setWidth 8 tv32) := by assumption
                  rw [htv32] at hc
                  have hkv := refPart_kv_eq_of_zext htv8 hc
                  have := refPart_cnt_push_lt hpq hq_lt hpass.2.2.1 hq_inb hkv_inb hkv
                  have hout_lt : out.toNat < 2 * max_vars := by
                    have := hpass.2.1; omega
                  have hout_inb64 : (out.setWidth 64).toNat < p2.length := by
                    rw [Common.bv32_setWidth64_toNat, hpass.1]; exact hout_lt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ p2' hp2' _ hm'
                      rw [hp2'] at hm'
                      exact hJk (out + 1, cnt + 1, _) _
                        ⟨refPart_push_step hpart0_ok hmv_30 hpq hq_lt hec_lt hq_inb hkv_inb hq_ne
                          hkv hpass hout_lt rfl,
                         sep_cast hm' (by dsimp only [Rro]; simp only [sep_assoc])⟩
              · ftactic => exact hJk (out, cnt, p2) m ⟨hskip, hm⟩)

private theorem refPart_finish_pass_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pWsort pPart : BitVec 64} {tv8 : BitVec 8}
    {part0 p2_0 p2_1 : List (BitVec 32)} {kvals : List (BitVec 8)}
    {nv mv p ec ns1 ns2 : Nat} {S1 S2 : Nat → Prop}
    {out0 out1 cnt : BitVec 32} (Rro : Mem 64 → Prop) {m1 : Mem 64}
    {kNext : Val i32 → Expr Val Cont [i32]}
    (hns : ns1 ≤ ns2) (hS : ∀ r, S1 r → S2 r)
    (hst : RefStageInv part0 nv mv ns1 S1 out0 p2_0)
    (hp : RefPassInv part0 kvals tv8 mv p out0.toNat ec out1.toNat cnt.toNat p2_0 p2_1)
    (hge2 : 1 < cnt.toNat →
      out1.toNat < p2_1.length ∧
      RefStageInv part0 nv mv ns2 S2 (out1 + 1) (p2_1.set out1.toNat 0xFFFFFFFF#32))
    (hm1 : (array (t := i32) pWsort p2_1 ⋆ array (t := i32) pPart part0 ⋆ Rro) m1)
    (hk : ∀ out_f p2_f m_f,
      RefStageInv part0 nv mv ns2 S2 out_f p2_f →
      (array (t := i32) pWsort p2_f ⋆ array (t := i32) pPart part0 ⋆ Rro) m_f →
      wp Γ Q X (kNext out_f) m_f) :
    wp Γ Q X (refPartFinishPassExpr pWsort cnt out1 kNext) m1 := by
  unfold refPartFinishPassExpr
  refine wp_join_state (fun x : BitVec 32 × List (BitVec 32) => (x.1, ()))
    (fun (out_f, p2_f) m_f =>
      RefStageInv part0 nv mv ns2 S2 out_f p2_f ∧
      (array (t := i32) pWsort p2_f ⋆ array (t := i32) pPart part0 ⋆ Rro) m_f)
    (fun _ ⟨out_f, p2_f⟩ m_f ⟨hst_f, hm_f⟩ => by
      rw [Blocks.get_here]; exact hk out_f p2_f m_f hst_f hm_f)
    (fun Jf hJf => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hc1 : cnt = 1#32 := by assumption
            have hc1n : cnt.toNat = 1 := by rw [hc1]; rfl
            have ho_sub : (out1 - 1).toNat = out0.toNat := by
              have hle : (1#32 : BitVec 32).toNat ≤ out1.toNat := by
                have := hp.2.1; change 1 ≤ out1.toNat; omega
              rw [show (out1 - 1 : BitVec 32) = out1 - 1#32 from rfl,
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
              have := hp.2.1; change out1.toNat - 1 = out0.toNat; omega
            exact hJf (out1 - 1, p2_1) m1
              ⟨refPart_pass_le1_step hns hS hst hp ho_sub, hm1⟩
        · ftactic =>
            exact refPart_else_gt1_wp (by assumption) hm1
              (fun hgt => (hge2 hgt).1)
              (fun hgt m' hm' =>
                hJf (out1 + 1, p2_1.set out1.toNat 0xFFFFFFFF#32) m' ⟨(hge2 hgt).2, hm'⟩)
              (fun h0 =>
                hJf (out1, p2_1) m1
                  ⟨refPart_pass_le1_step hns hS hst hp (by have := hp.2.1; omega), hm1⟩))

private theorem refPart_pass2_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    {part0 k_ext_sl p2_mid : List (BitVec 32)} {k_ext_ptr : BitVec 64}
    {part_n p ec out_mid : BitVec 32} {Rhdr Ridle : Mem 64 → Prop} {m_mid : Mem 64}
    {Jouter : Cont [i32, i32]}
    (hmv_30 : h.max_vars.toNat < 2 ^ 30) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hval_len : vs.values.length = 2 * h.max_vars.toNat)
    (hmcl_len : vs.min_clr.length = h.max_vars.toNat)
    (hpart0_len : part0.length = 2 * h.max_vars.toNat)
    (hpart0_ok : SweepPartU32Ok ks.nv.toNat h.max_vars.toNat part_n.toNat part0)
    (hknv_mv : ks.nv.toNat ≤ h.max_vars.toNat) (hknv_le_L : ks.nv.toNat ≤ L.maxV)
    (hkext_len : k_ext_sl.length = L.maxV) (hkvals_ge : 2 * ks.nv.toNat ≤ ks.vals.length)
    (hkext_get : ∀ i < L.maxV,
      k_ext_sl[i]?.getD 0#32 = vs.scratch_buf[1280 + L.maxV + i]?.getD 0#32)
    (hkext_lt : ∀ kv < ks.nv.toNat,
      (vs.scratch_buf[1280 + L.maxV + kv]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hpec : p.toNat ≤ ec.toNat) (hec_lt : ec.toNat < part_n.toNat)
    (hec_inb : ec.toNat < part0.length) (hec_sent : part0[ec.toNat]'hec_inb = 0xFFFFFFFF#32)
    (hne_ec : ∀ i, p.toNat ≤ i → i < ec.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hns_ec : swpPartNonSent part0 ec.toNat = swpPartNonSent part0 p.toNat + (ec.toNat - p.toNat))
    (hns_ec_le : swpPartNonSent part0 ec.toNat ≤ ks.nv.toNat)
    (hcnt_sum : refPartCountVal part0 ks.vals 1#8 p.toNat ec.toNat +
      refPartCountVal part0 ks.vals 2#8 p.toNat ec.toNat ≤ ec.toNat - p.toNat)
    (hstm : RefStageInv part0 ks.nv.toNat h.max_vars.toNat
      (swpPartNonSent part0 p.toNat + refPartCountVal part0 ks.vals 1#8 p.toNat ec.toNat)
      (fun r => r < p.toNat ∨ (p.toNat ≤ r ∧ r < ec.toNat ∧
        ks.vals[(part0[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8))
      out_mid p2_mid)
    (hm_mid : (array (t := i32) h.wsort p2_mid ⋆ array (t := i32) h.sim_sig part0 ⋆
      ((array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) k_ext_ptr k_ext_sl ⋆
        array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals) ⋆
        Rhdr ⋆ Ridle)) m_mid)
    (hJ : ∀ (out_f : BitVec 32) (p2_f : List (BitVec 32)) (m_f : Mem 64),
      (ec + 1).toNat ≤ part_n.toNat →
      RefStageInv part0 ks.nv.toNat h.max_vars.toNat
        (swpPartNonSent part0 (ec + 1).toNat) (fun r => r < (ec + 1).toNat) out_f p2_f →
      (array (t := i32) h.wsort p2_f ⋆ array (t := i32) h.sim_sig part0 ⋆
        ((array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
          array (t := i32) k_ext_ptr k_ext_sl ⋆
          array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals) ⋆
          Rhdr ⋆ Ridle)) m_f →
      part_n.toNat - (ec + 1).toNat < part_n.toNat - p.toNat →
      Jouter (out_f, ec + 1, ()) m_f) :
    wp Γ Q X
      (refPartPass2Expr h.sim_sig h.values h.min_clr h.wsort k_ext_ptr
        (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) out_mid p ec Jouter) m_mid := by
  let Rread : Mem 64 → Prop := array (t := i8) h.values vs.values ⋆
    array (t := i32) h.min_clr vs.min_clr ⋆ array (t := i32) k_ext_ptr k_ext_sl ⋆
    array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals
  let Rro : Mem 64 → Prop := Rread ⋆ Rhdr ⋆ Ridle
  let S1 : Nat → Prop := fun r => r < p.toNat ∨ (p.toNat ≤ r ∧ r < ec.toNat ∧
    ks.vals[(part0[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
  unfold refPartPass2Expr
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (out2, q2, nf, ()) m2 =>
      p.toNat ≤ q2.toNat ∧ q2.toNat ≤ ec.toNat ∧
      ∃ p2_2, RefPassInv part0 ks.vals 2#8 h.max_vars.toNat p.toNat out_mid.toNat
        q2.toNat out2.toNat nf.toNat p2_mid p2_2 ∧
        (array (t := i32) h.wsort p2_2 ⋆ array (t := i32) h.sim_sig part0 ⋆ Rro) m2)
    (fun (_, q2, _, ()) _ => ec.toNat - q2.toNat) ?_ ?_
  · intro _ hJ2
    sym => fsteps_nogrp; ftactic =>
      exact ⟨Nat.le_refl _, hpec, p2_mid, refPassInv_init hstm.2.2.1, hm_mid⟩
  · rintro _ ⟨out2, q2, nf, ⟨⟩⟩ m2 ⟨hpq2, hqe2, p2_2, hp2, hm2⟩ hJ2
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hq2_lt : q2.toNat < ec.toNat := by assumption
          have hq2_1 : (q2 + 1).toNat = q2.toNat + 1 :=
            Common.bv32_add1_bv_toNat (by have := hpart0_ok.1; omega)
          refine refPart_filter_iter_wp (Rhdr ⋆ Ridle) rfl
            (rfl : (2#8).toNat = (2 : BitVec 32).toNat)
            hmv_30 hcv_le hval_len hmcl_len hpart0_len hpart0_ok hknv_mv hknv_le_L
            hkext_len hkvals_ge hkext_get hkext_lt hpq2 hq2_lt hec_lt
            (hne_ec q2.toNat hpq2 hq2_lt) (by have := hstm.1; omega) hp2
            (by dsimp only [Rro, Rread] at hm2; exact sep_cast hm2 (by simp only [sep_assoc])) ?_
          intro o' nf' p2' m' hfin hm'
          sym =>
            fsteps_nogrp
            · ftactic => rw [hq2_1]; omega
            · ftactic =>
                exact ⟨by rw [hq2_1]; omega, by rw [hq2_1]; omega, p2', hfin,
                  sep_cast hm' (by dsimp only [Rro, Rread]; simp only [sep_assoc])⟩
      · ftactic =>
          have hge : ¬(q2.toNat < ec.toNat) := by assumption
          have hq2_eq : q2.toNat = ec.toNat := by omega
          rw [hq2_eq] at hp2
          have hec_p1 : (ec + 1).toNat = ec.toNat + 1 :=
            Common.bv32_add1_bv_toNat (by have := hpart0_ok.1; omega)
          have hns_ec1 : swpPartNonSent part0 (ec + 1).toNat = swpPartNonSent part0 ec.toNat := by
            rw [hec_p1, swpPartNonSent_succ, List.getElem?_eq_getElem hec_inb]
            simp [hec_sent]
          have hS1_lt : ∀ r, S1 r → r < (ec + 1).toNat := fun r hr => by
            rw [hec_p1]; rcases hr with h1 | ⟨_, h2, _⟩ <;> omega
          refine refPart_finish_pass_wp (ns2 := swpPartNonSent part0 (ec + 1).toNat)
            (S2 := fun r => r < (ec + 1).toNat) Rro
            (by rw [hns_ec1, hns_ec]; omega) hS1_lt hstm hp2
            (fun hgt => ⟨by rw [hp2.1]; have := hstm.1; have := hp2.2.1; have := hp2.2.2.1; omega,
              by rw [hec_p1]
                 exact refPart_pass2_ge2 hpart0_ok hpec hec_lt hknv_mv
                   (by rw [← hec_p1]; exact hns_ec1) hns_ec hns_ec_le hcnt_sum hstm hp2 hgt
                   hmv_30⟩)
            hm2 ?_
          intro out_f p2_f m_f hst_f hm_f
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ out_f p2_f m_f (by rw [hec_p1]; omega) hst_f hm_f (by rw [hec_p1]; omega)

private theorem refPart_pass1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    {part0 k_ext_sl p2 : List (BitVec 32)} {k_ext_ptr : BitVec 64}
    {part_n p ec out_n : BitVec 32} {Rhdr Ridle : Mem 64 → Prop} {ml : Mem 64}
    {Jouter : Cont [i32, i32]}
    (hmv_30 : h.max_vars.toNat < 2 ^ 30) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hval_len : vs.values.length = 2 * h.max_vars.toNat)
    (hmcl_len : vs.min_clr.length = h.max_vars.toNat)
    (hpart0_len : part0.length = 2 * h.max_vars.toNat)
    (hpart0_ok : SweepPartU32Ok ks.nv.toNat h.max_vars.toNat part_n.toNat part0)
    (hpart_ns_le : swpPartNonSent part0 part_n.toNat ≤ ks.nv.toNat)
    (hknv_mv : ks.nv.toNat ≤ h.max_vars.toNat) (hknv_le_L : ks.nv.toNat ≤ L.maxV)
    (hkext_len : k_ext_sl.length = L.maxV) (hkvals_ge : 2 * ks.nv.toNat ≤ ks.vals.length)
    (hkext_get : ∀ i < L.maxV,
      k_ext_sl[i]?.getD 0#32 = vs.scratch_buf[1280 + L.maxV + i]?.getD 0#32)
    (hkext_lt : ∀ kv < ks.nv.toNat,
      (vs.scratch_buf[1280 + L.maxV + kv]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hpec : p.toNat ≤ ec.toNat) (hec_lt : ec.toNat < part_n.toNat)
    (hec_inb : ec.toNat < part0.length) (hec_sent : part0[ec.toNat]'hec_inb = 0xFFFFFFFF#32)
    (hne_ec : ∀ i, p.toNat ≤ i → i < ec.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hst0 : RefStageInv part0 ks.nv.toNat h.max_vars.toNat
      (swpPartNonSent part0 p.toNat) (fun r => r < p.toNat) out_n p2)
    (hml : (array (t := i32) h.wsort p2 ⋆ array (t := i32) h.sim_sig part0 ⋆
      ((array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
        array (t := i32) k_ext_ptr k_ext_sl ⋆
        array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals) ⋆
        Rhdr ⋆ Ridle)) ml)
    (hJ : ∀ (out_f : BitVec 32) (p2_f : List (BitVec 32)) (m_f : Mem 64),
      (ec + 1).toNat ≤ part_n.toNat →
      RefStageInv part0 ks.nv.toNat h.max_vars.toNat
        (swpPartNonSent part0 (ec + 1).toNat) (fun r => r < (ec + 1).toNat) out_f p2_f →
      (array (t := i32) h.wsort p2_f ⋆ array (t := i32) h.sim_sig part0 ⋆
        ((array (t := i8) h.values vs.values ⋆ array (t := i32) h.min_clr vs.min_clr ⋆
          array (t := i32) k_ext_ptr k_ext_sl ⋆
          array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals) ⋆
          Rhdr ⋆ Ridle)) m_f →
      part_n.toNat - (ec + 1).toNat < part_n.toNat - p.toNat →
      Jouter (out_f, ec + 1, ()) m_f) :
    wp Γ Q X
      (refPartPass1Ast h.sim_sig h.values h.min_clr h.wsort k_ext_ptr
        (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) out_n p ec Jouter) ml := by
  have hns_ec := refPart_nonSent_class hpec hne_ec
  have hns_ec_le : swpPartNonSent part0 ec.toNat ≤ ks.nv.toNat :=
    Nat.le_trans (swpPartNonSent_mono (by omega)) hpart_ns_le
  have hcnt_sum := refPartCountVal_sum_le part0 ks.vals hpec
  let Rread : Mem 64 → Prop := array (t := i8) h.values vs.values ⋆
    array (t := i32) h.min_clr vs.min_clr ⋆ array (t := i32) k_ext_ptr k_ext_sl ⋆
    array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf) ks.vals
  let Rro : Mem 64 → Prop := Rread ⋆ Rhdr ⋆ Ridle
  unfold refPartPass1Ast
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (out1, nt, q, ()) m1 =>
      p.toNat ≤ q.toNat ∧ q.toNat ≤ ec.toNat ∧ ∃ p2_1,
        RefPassInv part0 ks.vals 1#8 h.max_vars.toNat
          p.toNat out_n.toNat q.toNat out1.toNat nt.toNat p2 p2_1 ∧
        (array (t := i32) h.wsort p2_1 ⋆ array (t := i32) h.sim_sig part0 ⋆ Rro) m1)
    (fun (_, _, q, ()) _ => ec.toNat - q.toNat) ?_ ?_
  · intro _ hJ1
    sym => fsteps_nogrp; ftactic =>
      exact ⟨Nat.le_refl _, hpec, p2, refPassInv_init hst0.2.2.1, hml⟩
  · rintro _ ⟨out1, nt, q, ⟨⟩⟩ m1 ⟨hpq, hqe, p2_1, hp1, hm1⟩ hJ1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hq_lt : q.toNat < ec.toNat := by assumption
          have hq1 : (q + 1).toNat = q.toNat + 1 :=
            Common.bv32_add1_bv_toNat (by have := hpart0_ok.1; omega)
          refine refPart_filter_iter_wp (Rhdr ⋆ Ridle) rfl
            (rfl : (1#8).toNat = (1 : BitVec 32).toNat)
            hmv_30 hcv_le hval_len hmcl_len hpart0_len hpart0_ok hknv_mv hknv_le_L
            hkext_len hkvals_ge hkext_get hkext_lt hpq hq_lt hec_lt
            (hne_ec q.toNat hpq hq_lt) (by have := hst0.1; omega) hp1
            (by dsimp only [Rro, Rread] at hm1; exact sep_cast hm1 (by simp only [sep_assoc])) ?_
          intro o' nt' p2' m' hfin hm'
          sym =>
            fsteps_nogrp
            · ftactic => rw [hq1]; omega
            · ftactic =>
                exact ⟨by rw [hq1]; omega, by rw [hq1]; omega, p2', hfin,
                  sep_cast hm' (by dsimp only [Rro, Rread]; simp only [sep_assoc])⟩
      · ftactic =>
          have hq_eq : q.toNat = ec.toNat := by
            have hge : ¬(q.toNat < ec.toNat) := by assumption
            omega
          rw [hq_eq] at hp1
          let S1 : Nat → Prop := fun r =>
            r < p.toNat ∨ (p.toNat ≤ r ∧ r < ec.toNat ∧
              ks.vals[(part0[r]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
          refine refPart_finish_pass_wp
            (ns2 :=
              swpPartNonSent part0 p.toNat + refPartCountVal part0 ks.vals 1#8 p.toNat ec.toNat)
            (S2 := S1) Rro (by omega)
            (fun _ hr => Or.inl hr) hst0 hp1
            (fun hgt => ⟨by rw [hp1.1]; have := hst0.1; have := hp1.2.1; have := hp1.2.2.1; omega,
              refPart_pass1_ge2 hpart0_ok hpec hec_lt hknv_mv hns_ec hns_ec_le hcnt_sum hst0 hp1
                hgt hmv_30⟩)
            hm1 ?_
          intro out_mid p2_mid m_mid hstm hm_mid
          exact refPart_pass2_wp hmv_30 hcv_le hval_len hmcl_len hpart0_len hpart0_ok hknv_mv
            hknv_le_L hkext_len hkvals_ge hkext_get hkext_lt hpec hec_lt hec_inb hec_sent hne_ec
            hns_ec hns_ec_le hcnt_sum hstm hm_mid hJ

private theorem refPart_endc_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pPart : BitVec 64} {part0 : List (BitVec 32)} {part_n p : BitVec 32}
    (R1 : Mem 64 → Prop) {ml : Mem 64}
    {kPass1 : Val i32 → Expr Val Cont [i32]}
    (hp_lt : p.toNat < part_n.toNat)
    (hpn_le : part_n.toNat ≤ part0.length)
    (hpn_30 : part_n.toNat < 2 ^ 31)
    (hpart_last : part0[part_n.toNat - 1]?.getD 0#32 = 0xFFFFFFFF#32)
    (hml : (array (t := i32) pPart part0 ⋆ R1) ml)
    (hk : ∀ (ec : BitVec 32) (hec_inb : ec.toNat < part0.length),
      p.toNat ≤ ec.toNat → ec.toNat < part_n.toNat →
      part0[ec.toNat]'hec_inb = 0xFFFFFFFF#32 →
      (∀ i, p.toNat ≤ i → i < ec.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) →
      wp Γ Q X (kPass1 ec) ml) :
    wp Γ Q X (refPartEndcSlice pPart p kPass1) ml := by
  dsimp only [refPartEndcSlice]
  refine wp_loop_inv (ts := [i32])
    (fun (ec, ()) me =>
      me = ml ∧ p.toNat ≤ ec.toNat ∧ ec.toNat < part_n.toNat ∧
      ∀ i, p.toNat ≤ i → i < ec.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (fun (ec, ()) _ => part_n.toNat - ec.toNat) ?_ ?_
  · intro _ _; sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.le_refl _, hp_lt, fun _ h1 h2 => by omega⟩
  · rintro _ ⟨ec, ⟨⟩⟩ me ⟨hme, hpec, hec_lt, hne_ec⟩ _
    rw [Blocks.get_here]; dsimp only; subst hme
    have hec_inb : ec.toNat < part0.length := by omega
    have hec_inb64 : (ec.setWidth 64).toNat < part0.length := by
      rwa [Common.bv32_setWidth64_toNat]
    have hec1 : (ec + 1).toNat = ec.toNat + 1 := Common.bv32_add1_bv_toNat (by omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have _ := refPart_ec_ne_last hec_inb hpart_last (by assumption)
          rw [hec1]; omega
      · ftactic =>
          have hne_v : part0[ec.toNat]'hec_inb ≠ 0xFFFFFFFF#32 := by assumption
          have _ := refPart_ec_ne_last hec_inb hpart_last hne_v
          refine ⟨rfl, by rw [hec1]; omega, by rw [hec1]; omega, fun i h1 h2 => ?_⟩
          rw [hec1] at h2
          by_cases hie : i = ec.toNat
          · subst hie; rw [List.getElem?_eq_getElem hec_inb]; exact hne_v
          · exact hne_ec i h1 (by omega)
      · ftactic =>
          exact hk ec hec_inb hpec hec_lt (by assumption) hne_ec

private theorem refPart_head_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {nv : BitVec 32} {h : FullHdr} {L : KittenLayout}
    {R0 R1 : Mem 64 → Prop} {m : Mem 64}
    {kSetup : Val i32 → Expr Val Cont [i32]}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32)
    (hmv_nat : L.mv32.toNat = L.maxV)
    (hmv_nz : L.mv32 ≠ 0#32)
    (hnv_L : nv.toNat ≤ L.maxV)
    (hm : (Eq (h.At hp) ⋆ R0 ⋆ R1) m)
    (hk : wp Γ Q X (kSetup L.mv32) m) :
    wp Γ Q X (refPartHeadSlice hp nv kSetup) m := by
  dsimp only [refPartHeadSlice]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic => rw [hmv_eq]; exact hk

private theorem refPart_perm_setup (A B C D E1 F G H1 I : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E1 ⋆ F ⋆ G ⋆ H1 ⋆ I) = (A ⋆ B ⋆ (C ⋆ D ⋆ E1 ⋆ F ⋆ G ⋆ H1 ⋆ I)) := by
  ac_rfl

private theorem refPart_setup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp pVals : BitVec 64} {mv kmv : BitVec 32} {h : FullHdr}
    {khdr : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kOuter : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i32]}
    (hkh_len : khdr.length = 32)
    (h21 : ∀ hlt : 21 < khdr.length, khdr[21]'hlt = kmv)
    (hpVals : (h.scratch_buf +
        BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4) +
        BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * kmv) * 4 = pVals)
    (hm : (Eq (h.At hp) ⋆
      array (t := i32)
        (h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4)
        khdr ⋆ R1) m)
    (hk : wp Γ Q X
      (kOuter h.sim_sig h.wsort
        (h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + mv) * 4#64)
        h.values h.min_clr pVals) m) :
    wp Γ Q X (refPartSetupSlice hp mv kOuter) m := by
  dsimp only [refPartSetupSlice]
  sym =>
    fsteps_nogrp
    ftactic =>
      simp only [Nat.add_sub_cancel_left]
      rw [h21 (by omega), hpVals]
      exact hk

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
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hk.2
  have hL : L.Valid := kittenLayoutOfCap_valid hk.2 hk.1.scratch_cap_lt
  have hmv_nat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  have hmv_nz : L.mv32 ≠ 0#32 := fun hz => by
    have : L.maxV = 0 := by rw [← hmv_nat, hz]; rfl
    have hge : 512 ≤ L.maxV := hL.1; omega
  refine func_wp_eq (refPartTopAst_eq hp nv part_n) ?_
  unfold refPartTopAst
  refine refPart_head_wp hMaxV hmv_eq hmv_nat hmv_nz hnv_L hm ?_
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
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oVals, BitVec.add_comm]
  have hkPtr : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (L.mv32 <<< OfNat.ofNat 1)) * 4 =
      L.kPtr h.scratch_buf := sim_kPtr_eq L hL h.scratch_buf
  have hpVals : (h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (L.mv32 <<< OfNat.ofNat 1)) * 4) +
      BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [hkPtr]; exact (swp_ptr_vals (L.kPtr h.scratch_buf) hE).trans hvl_addr
  unfold refPartSetupAst
  refine refPart_setup_wp _ hkh_len h21 hpVals
    (by rw [hkPtr]; exact sep_cast hm_pre (refPart_perm_setup _ _ _ _ _ _ _ _ _)) ?_
  have hm_loop0 : (array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.sim_sig part0 ⋆ Rro) m := refPart_pre_to_loop0 hm_pre
  clear hm_pre
  unfold refPartOuterAst; dsimp only [refPartOuterSlice]
  refine wp_loop_inv (ts := [i32, i32])
    (fun (out_n, p, ()) ml =>
      p.toNat ≤ part_n.toNat ∧ ∃ p2 : List (BitVec 32),
        RefStageInv part0 ks.nv.toNat h.max_vars.toNat
          (swpPartNonSent part0 p.toNat) (fun r => r < p.toNat) out_n p2 ∧
        (array (t := i32) h.wsort p2 ⋆ array (t := i32) h.sim_sig part0 ⋆ Rro) ml)
    (fun (_, p, ()) _ => part_n.toNat - p.toNat) ?_ ?_
  · intro _ _; sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨Nat.zero_le _, vs.wsort,
          ⟨by simp [swpPartNonSent_zero], Or.inl rfl, hws_len,
            refPart_u32_zero _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
          hm_loop0⟩
  · rintro Jouter ⟨out_n, p, ⟨⟩⟩ ml ⟨hp_le, p2, hst0, hml⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < part_n.toNat := by assumption
          unfold refPartEndcAst
          refine refPart_endc_wp (array (t := i32) h.wsort p2 ⋆ Rro) hp_lt
            (by rw [hpart0_len]; exact hpart0_ok.1)
            (by have := hpart0_ok.1; omega) (hpart0_ok.2.2.1 (by omega))
            (sep_cast hml (by ac_rfl)) ?_
          intro ec hec_inb hpec hec_lt hec_sent hne_ec
          exact refPart_pass1_wp hmv_30 hcv_le hval_len hmcl_len hpart0_len hpart0_ok
            hpart_ns_le hknv_mv hknv_le_L hkext_len hkvals_ge hkext_get hkext_lt
            hpec hec_lt hec_inb hec_sent hne_ec hst0 hml
            fun out_f p2_f m_f hle_f hst_f hm_f hlt =>
              hJ (out_f, ec + 1, ()) m_f hlt ⟨hle_f, p2_f, hst_f, hm_f⟩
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
