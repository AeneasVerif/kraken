/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_compute_failing_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Helpers & Post-Loop Cleanup/Learn WP for `kitten_compute_failing_cid` (`Proofs.Kitten.K2FailCid`)

Memory view, pointer arithmetic, soundness helpers, and cleanup/learn WP proof
used by `Proofs.Kitten.kitten_compute_failing_cid` under canonical `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Memory View, Pointer Arithmetic, and Pure Soundness Helpers -/

@[expose] public def kittenCfRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units

private theorem kcf_swap12 {A B C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem kcf_swap3_mid {A0 A1 A2 B0 B1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (B0 ⋆ (B1 ⋆ R))))) =
      (B0 ⋆ (B1 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R))))) := by
  have h1 : (A2 ⋆ (B0 ⋆ (B1 ⋆ R))) = (B0 ⋆ (B1 ⋆ (A2 ⋆ R))) := by
    rw [kcf_swap12 (A := A2), kcf_swap12 (A := A2)]
  have h2 : (A1 ⋆ (B0 ⋆ (B1 ⋆ (A2 ⋆ R)))) = (B0 ⋆ (B1 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
    rw [kcf_swap12 (A := A1), kcf_swap12 (A := A1)]
  rw [h1, h2, kcf_swap12 (A := A0), kcf_swap12 (A := A0)]

private theorem kcf_analyzeRest_eq (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenAnalyzeRest E kPtr ks =
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          kittenCfRest E kPtr ks)) := by
  unfold kittenAnalyzeRest kittenCfRest
  simp only [sep_assoc]
  exact kcf_swap3_mid

@[reducible, expose] public def K2CfMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenCfRest E kPtr ks ⋆ R))))))))))))

private theorem kcf_eq_k2Analyze (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) :
    K2AnalyzeMem E kPtr ks R = K2CfMem E kPtr ks R := by
  dsimp only [K2AnalyzeMem, K2CfMem]
  rw [kcf_analyzeRest_eq, sep_assoc, sep_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  exact kcf_swap3_mid

public theorem k2Analyze_to_k2Cf {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : K2AnalyzeMem E kPtr ks R m) :
    K2CfMem E kPtr ks R m :=
  (kcf_eq_k2Analyze E kPtr ks R) ▸ hm

private theorem k2Cf_to_k2Analyze {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : K2CfMem E kPtr ks R m) :
    K2AnalyzeMem E kPtr ks R m :=
  (kcf_eq_k2Analyze E kPtr ks R).symm ▸ hm

public theorem kcf_ptr_assump (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 (32#32 + 9#32 * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAssump) := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  refine congrArg (kPtr + ·) (BitVec.eq_of_toNat_eq ?_)
  have h9 : (9#32 * E.mv32).toNat = 9 * E.effV := by
    rw [BitVec.toNat_mul, hmv, show (9#32 : BitVec 32).toNat = 9 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hadd : (32#32 + 9#32 * E.mv32).toNat = E.oAssump := by
    rw [BitVec.toNat_add, h9, show (32#32 : BitVec 32).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]; rfl
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hadd, show (4 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat]
  have hoa : E.oAssump < 2 ^ 20 := by unfold KittenSub.oAssump; omega
  rw [Nat.mod_eq_of_lt (by omega : E.oAssump < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : E.oAssump * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * E.oAssump < 2 ^ 64), Nat.mul_comm]

public theorem kcf_ptr_clsz (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) :=
  k1_ptr_clsz_step kPtr hE

public theorem kcf_ptr_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) :=
  k1_ptr_wtail_step kPtr hE

public theorem kcf_ptr_arena (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.setWidth 64 (3#32 * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) :=
  k1_ptr_arena_of_wtail kPtr hE

private theorem kcf_hdr_set_alen_nc (ks : KittenState) (al nc' : BitVec 32) :
    ((kittenHdrWords ks).set (52 / 4) al).set (4 / 4) nc' =
      kittenHdrWords { ks with alen := al, nc := nc' } := rfl

public theorem kcf_rsn_bound {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {v : Nat} (hv : v < ks.nv.toNat) :
    ks.rsn[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (ks.rsn[v]?.getD 0xFFFFFFFF#32).toNat < ks.nc.toNat := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hr_len : v < ks.rsn.length := by rw [hsh.rsn_len]; omega
  by_cases hz : ks.vals[2 * v]?.getD 0#8 = 0#8
  · left
    have h0 := (hinv.assign.unass_lvl_zero v hv hz).2
    rw [List.getElem?_eq_getElem hr_len, Option.getD_some] at h0 ⊢
    exact h0
  · obtain ⟨i, hi_lt, hiv⟩ := (hinv.assign.vals_nz_iff_trl (2 * v) (by omega)).mp hz
    have hi_r := hinv.reasons i hi_lt
    have hv_eq : (ks.trl[i]?.getD 0#32).toNat / 2 = v := by omega
    dsimp only at hi_r
    rw [hv_eq] at hi_r
    rcases hi_r with hneg | ⟨hlt, _⟩
    · exact Or.inl hneg
    · exact Or.inr hlt

public theorem kcf_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => exact Nat.zero_le 0
    | cons x _ => exfalso; exact Nat.not_lt_zero x (hlt x List.mem_cons_self)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hnd' : (xs.erase m).Nodup := hnd.erase m
      have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx => by
        have hne : x ≠ m := fun heq => by
          subst heq
          have hmem : ∀ {k : Nat} {ys : List Nat}, ys.Nodup → k ∉ ys.erase k := by
            intro k ys hny; induction ys with
            | nil => simp
            | cons y tl ihy =>
              rw [List.nodup_cons] at hny; rw [List.erase_cons]; split
              · next he => have : y = k := beq_iff_eq.mp he; subst this; exact hny.1
              · next hne =>
                rw [List.mem_cons]; rintro (rfl | hm')
                · simp at hne
                · exact ihy hny.2 hm'
          exact hmem hnd hx
        have hxm := hlt x (List.mem_of_mem_erase hx)
        omega
      have hlen := ih hnd' hlt'
      have hle : xs.length ≤ (xs.erase m).length + 1 := by
        rw [List.length_erase_of_mem hm]; cases xs <;> simp_all <;> omega
      omega
    · exact Nat.le_trans (ih hnd fun x hx => by
        have h1 := hlt x hx; have hne : x ≠ m := fun heq => hm (heq ▸ hx); omega) (Nat.le_succ m)

@[reducible, expose] public noncomputable def KcfMarked (ks : KittenState) (fls : List (BitVec 32))
    (j : Nat) : Bool :=
  decide (((fls[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32) &&& 2#32) ≠ 0#32)

@[reducible, expose] public noncomputable def KcfPos (ks : KittenState) (fls : List (BitVec 32))
    (j : Nat) : Bool :=
  KcfMarked ks fls j &&
    decide (0 < (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)

private theorem kcf_countP_range_congr {n : Nat} {p1 p2 : Nat → Bool}
    (h : ∀ j < n, p2 j = p1 j) :
    (List.range n).countP p2 = (List.range n).countP p1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append,
      ih (fun j hj => h j (by omega))]
    simp [List.countP_cons, h m (Nat.lt_succ_self m)]

private theorem kcf_countP_range_eq_one_at {n i : Nat} {p : Nat → Bool}
    (hi : i < n) (hpi : p i = true) (hoth : ∀ j < n, j ≠ i → p j = false) :
    (List.range n).countP p = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.countP_append]
    by_cases him : i = m
    · subst him
      have hz : (List.range i).countP p = 0 := by
        rw [List.countP_eq_zero]
        intro j hj; rw [List.mem_range] at hj
        simp [hoth j (by omega) (by omega)]
      simp [hz, hpi]
    · have h1 := ih (by omega) (fun j hj hne => hoth j (by omega) hne)
      simp [h1, hoth m (Nat.lt_succ_self m) (Ne.symm him)]

private theorem kcf_countP_range_flip_at {n i : Nat} {p1 p2 : Nat → Bool}
    (hi : i < n) (h1 : p1 i = false) (h2 : p2 i = true)
    (hoth : ∀ j < n, j ≠ i → p2 j = p1 j) :
    (List.range n).countP p2 = (List.range n).countP p1 + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases him : i = m
    · subst him
      rw [kcf_countP_range_congr (fun j hj => hoth j (by omega) (by omega))]
      simp [h1, h2]
    · rw [ih (by omega) (fun j hj hne => hoth j (by omega) hne)]
      simp only [List.countP_cons, List.countP_nil, hoth m (Nat.lt_succ_self m) (Ne.symm him)]
      omega

private theorem kcf_exists_of_countP_pos {n : Nat} {p : Nat → Bool}
    (hpos : 0 < (List.range n).countP p) : ∃ j < n, p j = true := by
  by_cases hnone : ∃ j < n, p j = true
  · exact hnone
  · exfalso
    have hz : (List.range n).countP p = 0 := by
      rw [List.countP_eq_zero]; intro j hj; rw [List.mem_range] at hj
      exact fun hc => hnone ⟨j, hj, hc⟩
    omega

public theorem kcf_countP_pos_init {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {fv : Nat} (hj_fv : ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat / 2 = fv)
    (hpos : 0 < (ks.lvlArr[fv]?.getD 0#32).toNat) :
    let fls0 := ks.flags.set fv (ks.flags[fv]?.getD 0#32 ||| 2#32)
    (List.range ks.trl_end.toNat).countP (KcfPos ks fls0) = 1 := by
  intro fls0
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  obtain ⟨j_fv, hj_lt, hj_eq⟩ := hj_fv
  have hfl_len : fv < ks.flags.length := by
    have ht := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj_lt (by
      rw [hsh.trl_len]; have := hinv.assign.trl_end_le; have := hcl.nv_le; omega))
    rw [hsh.flags_len]; have := hcl.nv_le; omega
  refine kcf_countP_range_eq_one_at hj_lt ?_ fun j hj hne => ?_
  · simp only [KcfPos, KcfMarked, Bool.and_eq_true, decide_eq_true_eq, hj_eq]
    refine ⟨?_, hpos⟩
    simp only [fls0, List.getElem?_set_self hfl_len, Option.getD_some]
    exact k1a_fl_or2_and2_nz _
  · simp only [KcfPos, KcfMarked, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign hj hj_lt hne
    rw [hj_eq] at hneq
    have hlt_nv : (ks.trl[j]?.getD 0#32).toNat / 2 < ks.nv.toNat := by
      have ht := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj (by
        rw [hsh.trl_len]; have := hinv.assign.trl_end_le; have := hcl.nv_le; omega))
      omega
    simp only [fls0, List.getElem?_set_ne (Ne.symm hneq)]
    exact Classical.not_not.mpr (hcl.flags_clean _ hlt_nv)

public theorem kcf_countP_pos_mark {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls : List (BitVec 32)} {tidx : Nat} {ov : Nat}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hfl_len : fls.length = E.effV) (hov : ov < ks.nv.toNat)
    (htidx : tidx ≤ ks.trl_end.toNat)
    (hfl0 : (fls[ov]?.getD 0#32 &&& 2#32) = 0#32)
    (hmem : ∃ j < tidx, (ks.trl[j]?.getD 0#32).toNat / 2 = ov) :
    let fls' := fls.set ov (fls[ov]?.getD 0#32 ||| 2#32)
    (List.range tidx).countP (KcfPos ks fls') =
      (List.range tidx).countP (KcfPos ks fls) +
        if 0 < (ks.lvlArr[ov]?.getD 0#32).toNat then 1 else 0 := by
  intro fls'
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hov_len : ov < fls.length := by rw [hfl_len]; have := hcl.nv_le; omega
  obtain ⟨j_ov, hj_lt, hj_eq⟩ := hmem
  by_cases hpos : 0 < (ks.lvlArr[ov]?.getD 0#32).toNat
  · simp only [hpos, ↓reduceIte]
    refine kcf_countP_range_flip_at hj_lt ?_ ?_ fun j hj hne => ?_
    · simp [KcfPos, KcfMarked, hj_eq, hfl0]
    · simp only [KcfPos, KcfMarked, Bool.and_eq_true, decide_eq_true_eq, hj_eq]
      refine ⟨?_, hpos⟩
      simp only [fls', List.getElem?_set_self hov_len, Option.getD_some]
      exact k1a_fl_or2_and2_nz _
    · have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign (by omega) (by omega) hne
      rw [hj_eq] at hneq
      simp only [KcfPos, KcfMarked, fls', List.getElem?_set_ne (Ne.symm hneq)]
  · simp only [hpos, ↓reduceIte, Nat.add_zero]
    refine kcf_countP_range_congr fun j hj => ?_
    by_cases heq : (ks.trl[j]?.getD 0#32).toNat / 2 = ov
    · simp [KcfPos, heq, hpos]
    · simp only [KcfPos, KcfMarked, fls', List.getElem?_set_ne (Ne.symm heq)]

@[reducible, expose] public def KcfSoundInv (P : (Nat → Bool) → Prop) (ks : KittenState)
    (tidx : BitVec 32) (fls kl : List (BitVec 32)) (nkl : BitVec 32) : Prop :=
  ∀ β : Nat → Bool, P β →
    (∀ l ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β l = false) →
    ∃ j < tidx.toNat, KcfMarked ks fls j = true ∧ evalLitVal β (ks.trl[j]?.getD 0#32).toNat = false

public theorem kcf_entails_of_exit {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls kl : List (BitVec 32)} {failed nkl opn tidx : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (_hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hf_lt : failed.toNat < 2 * ks.nv.toNat)
    (hf_val : ks.vals[failed.toNat]? = some 2#8) (hnkl_pos : 1 ≤ nkl.toNat)
    (htidx : tidx.toNat ≤ ks.trl_end.toNat)
    (hkl0 : kl[0]? = some (failed ^^^ 1#32)) (hkl_len : kl.length = E.effV)
    (hopn : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      opn.toNat = (List.range tidx.toNat).countP (KcfPos ks fls))
    (hsnd : KcfSoundInv P ks tidx fls kl nkl)
    (hexit : opn = 0#32 ∨ tidx = 0#32) :
    kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat) := by
  have hev := kittenSub_effV_bounds hE
  by_cases hl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32
  · obtain ⟨j_fv, hj_lt, hj_eq⟩ := kitten_falsified_to_trail hinv.assign hsync hf_lt hf_val
    have hf1_eq : (failed ^^^ 1#32).toNat = failed.toNat ^^^ 1 := (k1_bv32_xor1_lt hf_lt).1
    have hjl0 : ks.lvlArr[(ks.trl[j_fv]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
      rw [hj_eq, k1a_xor1_div2]; exact hl0
    have hent1 := (hinv.assign.lvl0_ok j_fv hj_lt hjl0).2.2
    rw [hj_eq] at hent1
    refine kittenSemEntails_subset ?_ hent1
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    rw [List.mem_map]
    have hkl_0 : 0 < kl.length := by rw [hkl_len]; omega
    refine ⟨failed ^^^ 1#32, List.mem_iff_getElem.mpr ⟨0, by
      simp [List.length_take, hkl_len]; omega, by
      simp only [List.getElem_take]
      rw [← Option.some_inj, ← List.getElem?_eq_getElem hkl_0]; exact hkl0⟩, hf1_eq⟩
  · have hpos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat := by
      have : (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat ≠ 0 := by
        intro hz; exact hl0 (BitVec.eq_of_toNat_eq hz)
      omega
    have hopn_eq := hopn hpos
    intro β hP
    rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true]
    by_cases hnone : ∃ x ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β x = true
    · exact hnone
    · exfalso
      have hfal : ∀ l ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β l = false := by
        intro l hl; exact Bool.eq_false_iff.mpr fun hb => hnone ⟨l, hl, hb⟩
      obtain ⟨j, hj_lt, hmk, heval⟩ := hsnd β hP hfal
      have hj_te : j < ks.trl_end.toNat := by omega
      have hjp : 0 < (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
        by_cases hposj : 0 < (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
        · exact hposj
        · exfalso
          have hz : ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_zero]; omega)
          have hent := (hinv.assign.lvl0_ok j hj_te hz).2.2 β hP
          rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true] at hent
          obtain ⟨l, hl, hlt⟩ := hent
          simp only [List.mem_singleton] at hl; subst hl
          rw [hlt] at heval; cases heval
      have hcp : KcfPos ks fls j = true := by simp [KcfPos, hmk, hjp]
      have hc_pos : 0 < (List.range tidx.toNat).countP (KcfPos ks fls) := by
        rw [Nat.pos_iff_ne_zero]; intro hcz
        rw [List.countP_eq_zero] at hcz
        exact hcz j (List.mem_range.mpr hj_lt) hcp
      rcases hexit with rfl | rfl
      · simp at hopn_eq; omega
      · simp at hj_lt

private theorem kcf_learn_clause_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stF : KittenState} {ar7 : List (BitVec 32)} {nana nkl nant enc_na tk' : BitVec 32}
    (hE : E.Valid) (hinvF : KittenInv E.cap P stF) (hmvF : stF.max_v = E.mv32)
    (hsyncF : KittenTrailSynced stF) (htlF : kittenTailEq E.cap ks stF)
    (hnc_lt : stF.nc.toNat < E.maxCl) (hna_le : nana.toNat ≤ E.effV)
    (hnk_le : nkl.toNat ≤ E.effV) (hnkl_pos : 1 ≤ nkl.toNat)
    (hnant_le : stF.alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat,
      (stF.arena[stF.alen.toNat + j]?.getD 0#32).toNat < stF.nc.toNat)
    (hfit : stF.alen.toNat + nant.toNat + nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stF.alen.toNat + nant.toNat, ar7[k]? = stF.arena[k]?)
    (har7_lits : ∀ k < nkl.toNat,
      ar7[stF.alen.toNat + nant.toNat + k]? = stF.kl[k]?)
    (hkl_lt : ∀ k < nkl.toNat, (stF.kl[k]?.getD 0#32).toNat < 2 * stF.nv.toNat)
    (hent : kittenSemEntails P ((stF.kl.take nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ nant.toNat) (henc_16 : enc_na.toNat ≤ 0xFFFF) :
    let l_off := stF.alen + nant
    let stL : KittenState :=
      { stF with
        arena := ar7
        alen := l_off + nkl
        clOff := stF.clOff.set stF.nc.toNat l_off
        clSz := stF.clSz.set stF.nc.toNat (nkl ||| 0x4000#32 ||| (enc_na <<< 16#32))
        nc := stF.nc + 1#32
        ticks := tk' }
    KittenInv E.cap P stL ∧ KittenTrailSynced stL ∧ stL.ShapesOk E ∧
    kittenTailEq E.cap ks stL ∧ stF.nc.toNat < stL.nc.toNat ∧
    kittenClauseSize stL stF.nc.toNat = nkl.toNat := by
  intro l_off stL
  have hshF := kittenInv_shapes_at hE hinvF hmvF
  have hclF := kittenInv_clauses_at hE hinvF hmvF
  let stQ : KittenState :=
    { stF with nana := nana, nkl := nkl, hdrTail := stF.hdrTail.set 3 nant }
  have hshQ : stQ.ShapesOk E := { hshF with hdrTail_len := by simp [stQ, hshF.hdrTail_len] }
  have hht1 : stQ.hdrTail[1]? = stF.hdrTail[1]? := by simp [stQ]
  have hht4 : stQ.hdrTail[4]? = stF.hdrTail[4]? := by simp [stQ]
  have hht3 : stQ.hdrTail[3]?.getD 0#32 = nant := by
    simp [stQ, hshF.hdrTail_len]
  have hclLitsQ : ∀ c, kittenClauseLits stQ c = kittenClauseLits stF c := fun _ => rfl
  have hclOffQ : ∀ c, kittenClauseOff stQ c = kittenClauseOff stF c := fun _ => rfl
  have hclSzQ : ∀ c, kittenClauseSize stQ c = kittenClauseSize stF c := fun _ => rfl
  have htlLitsQ : kittenTrailLits stQ = kittenTrailLits stF := rfl
  have hclQ : KittenClausesOk E P stQ :=
    ⟨hclF.acap_eq, hclF.max_v_eq, hclF.max_orig_eq, hclF.max_cl_eq, hclF.nv_le, hclF.nc_le,
     hclF.alen_le, hclF.nassump_le, hnk_le, hna_le,
     (by rw [hht4]; exact hclF.nunits_le), hclF.cl_wf, hclF.cl_mono,
     fun i hi => by
       have hi' : i < (stF.hdrTail[4]?.getD 0#32).toNat := by
         rw [hht4] at hi; exact hi
       exact hclF.units_ok i hi',
     (by rw [hht1]; exact hclF.fail_cid_ok),
     hclF.incons_ok, hclF.assump_ok, hclF.flags_clean⟩
  have hwQ : KittenWatchesOk stQ := by
    obtain ⟨ch, ws, h1, h2, h3, h4, h5⟩ := hinvF.watches
    exact ⟨ch, ws, h1, h2, h3, h4, fun l hl w hw => by
      have hk := h5 l hl w hw
      dsimp only at hk ⊢
      rwa [hclSzQ, hclOffQ, hclLitsQ]⟩
  have haQ : KittenBaseAssignOk P stQ :=
    { hinvF.assign with
      trl_nodup := by rw [htlLitsQ]; exact hinvF.assign.trl_nodup
      trl_lt := by rw [htlLitsQ]; exact hinvF.assign.trl_lt }
  have hinvQ : KittenInv E.cap P stQ :=
    kittenInv_of_sub hE hshQ hclQ hwQ haQ fun i hi => by
      have hr := hinvF.reasons i hi
      dsimp only at hr ⊢
      rwa [hclLitsQ]
  have hsyncQ : KittenTrailSynced stQ := hsyncF
  have htlQ : kittenTailEq E.cap ks stQ :=
    kittenTailEq_trans htlF ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hinvL', hsyncL', hshL', htlL', hnc_lt_L, _, hsz_L', _⟩ :=
    k2a_learn_clause_preserves hE hinvQ hmvF hsyncQ htlQ hnc_lt hnkl_pos
      (by rw [hht3]; exact hnant_le) (by rw [hht3]; exact hant_ok)
      (by rw [hht3]; exact hfit) har7_len (by rw [hht3]; exact har7_old)
      (by rw [hht3]; exact har7_lits) hkl_lt hent
      (by rw [hht3]; exact henc_le) henc_16
  let l_off' := stQ.alen + stQ.hdrTail[3]?.getD 0#32
  let stL' : KittenState :=
    { stQ with
      arena := ar7, alen := l_off' + stQ.nkl,
      clOff := stQ.clOff.set stQ.nc.toNat l_off',
      clSz := stQ.clSz.set stQ.nc.toNat (stQ.nkl ||| 0x4000#32 ||| (enc_na <<< 16#32)),
      nc := stQ.nc + 1#32, ticks := tk' }
  have hl_off_eq : l_off' = l_off := by simp only [l_off', l_off, hht3]; rfl
  have hstL_alen : stL.alen = stL'.alen := by simp only [stL, stL', hl_off_eq]; rfl
  have hstL_clOff : stL.clOff = stL'.clOff := by simp only [stL, stL', hl_off_eq]; rfl
  have hstL_clSz : stL.clSz = stL'.clSz := rfl
  have hstL_ht : stL.hdrTail = stF.hdrTail := rfl
  have hstL'_ht : stL'.hdrTail = stF.hdrTail.set 3 nant := rfl
  have hhtL4 : stL.hdrTail[4]? = stL'.hdrTail[4]? := by
    rw [hstL_ht, hstL'_ht, List.getElem?_set_ne (by decide)]
  have hhtL1 : stL.hdrTail[1]? = stL'.hdrTail[1]? := by
    rw [hstL_ht, hstL'_ht, List.getElem?_set_ne (by decide)]
  have hclOffL : ∀ c, kittenClauseOff stL c = kittenClauseOff stL' c := fun c => by
    simp only [kittenClauseOff, hstL_clOff]
  have hclSzL : ∀ c, kittenClauseSize stL c = kittenClauseSize stL' c := fun c => by
    simp only [kittenClauseSize, hstL_clSz]
  have hclLitsL : ∀ c, kittenClauseLits stL c = kittenClauseLits stL' c := fun c => by
    simp only [kittenClauseLits, hclOffL c, hclSzL c]; rfl
  have htlLitsL : kittenTrailLits stL = kittenTrailLits stL' := rfl
  have hshL : stL.ShapesOk E :=
    { hshL' with
      clOff_len := by simp [stL, hshF.clOff_len]
      clSz_len := by simp [stL, hshF.clSz_len]
      arena_len := har7_len
      hdrTail_len := by rw [hstL_ht]; exact hshF.hdrTail_len }
  have hclL' := kittenInv_clauses_at hE hinvL' hmvF
  have hclL : KittenClausesOk E P stL :=
    ⟨hclL'.acap_eq, hclL'.max_v_eq, hclL'.max_orig_eq, hclL'.max_cl_eq, hclL'.nv_le, hclL'.nc_le,
     (by rw [hstL_alen]; exact hclL'.alen_le), hclL'.nassump_le, hclF.nkl_le, hclF.nana_le,
     (by rw [hhtL4]; exact hclL'.nunits_le),
     fun cid hcid => by
       have hc := hclL'.cl_wf cid hcid
       simp only [hclOffL, hclSzL, hclLitsL, hstL_alen, hstL_clSz] at hc ⊢
       exact hc,
     fun c1 c2 h12 h2 => by
       have hm := hclL'.cl_mono c1 c2 h12 h2
       simp only [hclOffL, hclSzL] at hm ⊢
       exact hm,
     fun i hi => by
       rw [hhtL4] at hi
       have hu := hclL'.units_ok i hi
       simp only [hclSzL] at hu ⊢
       exact hu,
     (by rw [hhtL1]; exact hclL'.fail_cid_ok),
     hclL'.incons_ok, hclL'.assump_ok, hclL'.flags_clean⟩
  have hwL : KittenWatchesOk stL := by
    obtain ⟨ch, ws, h1, h2, h3, h4, h5⟩ := hinvL'.watches
    exact ⟨ch, ws, h1, h2, h3, h4, fun l hl w hw => by
      have hk := h5 l hl w hw
      simp only [hclSzL, hclOffL, hclLitsL] at hk ⊢
      exact hk⟩
  have haL : KittenBaseAssignOk P stL :=
    { hinvL'.assign with
      trl_nodup := by rw [htlLitsL]; exact hinvL'.assign.trl_nodup
      trl_lt := by rw [htlLitsL]; exact hinvL'.assign.trl_lt }
  have hinvL : KittenInv E.cap P stL :=
    kittenInv_of_sub hE hshL hclL hwL haL fun i hi => by
      have hr := hinvL'.reasons i hi
      simp only [hclLitsL] at hr ⊢
      exact hr
  have htlL : kittenTailEq E.cap ks stL :=
    kittenTailEq_trans htlL' ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨hinvL, hsyncL', hshL, htlL, hnc_lt_L, by rw [hclSzL]; exact hsz_L'⟩

/-! ## 2. Cleanup & Learning Post-Loop (`kcf_cleanup_learn_wp`) -/

@[reducible, expose] public noncomputable def kcfWatchTailExpr (pWHead pWLink pWTail : BitVec 64)
    (l w : BitVec 32) (J : Cont []) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWTail, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
       fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWHead, Arg.var p.fst, ()) }
       fun p =>
     Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump J ()))
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
       fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWTail, Arg.var p.fst, ()) }
       fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
       fun p =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
       fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWLink, Arg.var p.fst, ()) }
       fun p =>
     Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump J ()))

@[reducible, expose] public noncomputable def kcfConnectTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl nc : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]])
    (fun _Js_c => Blocks.cons (fun _ => Expr.ret (Arg.var nc, ())) Blocks.nil)
    fun Js_c =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var nkl, Arg.imm 1, ()) } fun p_eq1 =>
      Expr.jnz (Arg.var p_eq1.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
           fun p1 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p1.fst, Arg.imm 4, ()) }
           fun p2 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p2.fst, ()) }
           fun p3 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var E.mv32, Arg.imm 1, ()) }
           fun p4 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p4.fst, ()) }
           fun p5 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p5.fst, Arg.imm 4, ()) }
           fun p6 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p3.fst, Arg.var p6.fst, ()) }
           fun p_un =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) } fun p7 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p7.fst, Arg.imm 4, ()) }
           fun p8 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p8.fst, ()) }
           fun p9 =>
         Expr.load i32 (Arg.var p9.fst) fun ld_nu =>
         Expr.group (sig := [[]])
           (fun _Js_u => Blocks.cons (fun _ => Expr.jump Js_c.fst ()) Blocks.nil)
           fun Js_u =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                 args := (Arg.var ld_nu, Arg.var E.mv32, ()) } fun p_lt =>
             Expr.jnz (Arg.var p_lt.fst)
               (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_nu, ()) }
                  fun p10 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p10.fst, Arg.imm 4, ()) } fun p11 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_un.fst, Arg.var p11.fst, ()) } fun p12 =>
                Expr.store (Arg.var (t := i32) nc) (Arg.var p12.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                     fun p13 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p13.fst, Arg.imm 4, ()) } fun p14 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var kPtr, Arg.var p14.fst, ()) } fun p15 =>
                   Expr.let_
                     { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var ld_nu, Arg.imm 1, ()) } fun p16 =>
                   Expr.store (Arg.var (t := i32) p16.fst) (Arg.var p15.fst)
                     (Expr.jump Js_u.fst ())))
               (Expr.jump Js_u.fst ()))
        (Expr.let_
           { sig := [i32, i32], code := OpCode.mul i32, args := (Arg.imm 10, Arg.var E.mv32, ()) }
           fun p1 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.add i32, args := (Arg.imm 32, Arg.var p1.fst, ()) }
           fun p2 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var E.mv32, Arg.imm 1, ()) }
           fun p3 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.add i32,
             args := (Arg.var p2.fst, Arg.var p3.fst, ()) }
           fun p4 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p4.fst, ()) }
           fun p5 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p5.fst, Arg.imm 4, ()) }
           fun p6 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p6.fst, ()) }
           fun p_wh =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var E.mv32, Arg.imm 1, ()) }
           fun p7 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p7.fst, ()) }
           fun p8 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p8.fst, Arg.imm 4, ()) }
           fun p9 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p_wh.fst, Arg.var p9.fst, ()) } fun p_wl =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
           fun p10 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p10.fst, Arg.imm 4, ()) }
           fun p11 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p11.fst, ()) }
           fun p_wt =>
         Expr.group (sig := [[i32]])
           (fun _Js_bf =>
             Blocks.cons
               (fun p_bf =>
                 Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) }
                   fun p12 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p12.fst, Arg.imm 4, ()) } fun p13 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p13.fst, ()) }
                   fun p14 =>
                 Expr.load i32 (Arg.var p14.fst) fun ld_l0 =>
                 Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                   fun p15 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p15.fst, Arg.imm 4, ()) } fun p16 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p16.fst, ()) }
                   fun p17 =>
                 Expr.load i32 (Arg.var p17.fst) fun ld_l1 =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nc, Arg.imm 1, ()) }
                   fun p_w0 =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.or i32,
                     args := (Arg.var p_w0.fst, Arg.imm 1, ()) } fun p_w1 =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var p_w0.fst, Arg.imm 1, ()) } fun p_w0p =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var p_w1.fst, Arg.imm 1, ()) } fun p_w1p =>
                 Expr.let_
                   { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_w0p.fst, ()) }
                   fun p18 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p18.fst, Arg.imm 4, ()) } fun p19 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_wl.fst, Arg.var p19.fst, ()) } fun p20 =>
                 Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p20.fst)
                   (Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_w0p.fst, Arg.imm 1, ()) } fun p21 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p21.fst, ()) }
                      fun p22 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p22.fst, Arg.imm 4, ()) } fun p23 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_wl.fst, Arg.var p23.fst, ()) } fun p24 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var ld_l1, Arg.var p_bf.fst, ()) } fun p25 =>
                    Expr.store (Arg.var (t := i32) p25.fst) (Arg.var p24.fst)
                      (Expr.group (sig := [[]])
                        (fun _Js1 =>
                          Blocks.cons
                            (fun _ =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld_l0, ()) } fun p26 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p26.fst, Arg.imm 4, ()) } fun p27 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p_wt.fst, Arg.var p27.fst, ()) } fun p28 =>
                              Expr.store (Arg.var (t := i32) p_w0.fst) (Arg.var p28.fst)
                                (Expr.let_
                                   { sig := [i32], code := OpCode.zext 32 64,
                                     args := (Arg.var p_w1p.fst, ()) } fun p29 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var p29.fst, Arg.imm 4, ()) } fun p30 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_wl.fst, Arg.var p30.fst, ()) } fun p31 =>
                                 Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p31.fst)
                                   (Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_w1p.fst, Arg.imm 1, ()) } fun p32 =>
                                    Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var p32.fst, ()) } fun p33 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p33.fst, Arg.imm 4, ()) } fun p34 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p_wl.fst, Arg.var p34.fst, ()) } fun p35 =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.or i32,
                                        args := (Arg.var ld_l0, Arg.var p_bf.fst, ()) } fun p36 =>
                                    Expr.store (Arg.var (t := i32) p36.fst) (Arg.var p35.fst)
                                      (Expr.group (sig := [[]])
                                        (fun _Js2 =>
                                          Blocks.cons
                                            (fun _ =>
                                              Expr.let_
                                                { sig := [i32], code := OpCode.zext 32 64,
                                                  args := (Arg.var ld_l1, ()) } fun p37 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.mul i64,
                                                  args := (Arg.var p37.fst, Arg.imm 4, ()) }
                                                fun p38 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var p_wt.fst, Arg.var p38.fst, ()) }
                                                fun p39 =>
                                              Expr.store (Arg.var (t := i32) p_w1.fst)
                                                (Arg.var p39.fst)
                                                (Expr.jump Js_c.fst ()))
                                            Blocks.nil)
                                        fun Js2 =>
                                          kcfWatchTailExpr p_wh.fst p_wl.fst p_wt.fst ld_l1
                                            p_w1.fst Js2.fst))))
                            Blocks.nil)
                        fun Js1 =>
                          kcfWatchTailExpr p_wh.fst p_wl.fst p_wt.fst ld_l0 p_w0.fst Js1.fst)))
               Blocks.nil)
           fun Js_bf =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var nkl, Arg.imm 2, ()) } fun p_eq2 =>
             Expr.jnz (Arg.var p_eq2.fst)
               (Expr.jump Js_bf.fst (Arg.imm 2147483648, ()))
               (Expr.jump Js_bf.fst (Arg.imm 0, ())))

@[reducible, expose] public noncomputable def kcfLearnTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl nc off32 enc_na : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nc, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_2.fst, ()) } fun p_3 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var nkl, Arg.imm 16384, ()) }
    fun p_4 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var enc_na, Arg.imm 16, ()) }
    fun p_5 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p_4.fst, Arg.var p_5.fst, ()) }
    fun p_6 =>
  Expr.store (Arg.var (t := i32) p_6.fst) (Arg.var p_3.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) } fun p_7 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 4, ()) }
      fun p_8 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var kPtr, Arg.var p_8.fst, ()) } fun p_9 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var off32, Arg.var nkl, ()) } fun p_10 =>
    Expr.store (Arg.var (t := i32) p_10.fst) (Arg.var p_9.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) } fun p_11 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 4, ()) }
        fun p_12 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_12.fst, ()) } fun p_13 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var nc, Arg.imm 1, ()) }
        fun p_14 =>
      Expr.store (Arg.var (t := i32) p_14.fst) (Arg.var p_13.fst)
        (Expr.call (as := [i64, i64]) (bs := []) "kitten_add_ticks"
          (Arg.var kPtr, Arg.imm 1, ()) fun _ =>
        kcfConnectTailExpr E kPtr nkl nc)))

private theorem kcf_step0_shl {w : BitVec 32} {mc : Nat}
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768) :
    (w <<< 1).toNat = 2 * w.toNat ∧
    (w <<< 1 + 1#32).toNat = 2 * w.toNat + 1 ∧
    (w <<< 1 + 1#32).toNat < 4 * mc := by
  have h1 : (w <<< 1).toNat = 2 * w.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (w <<< 1 + 1#32).toNat = 2 * w.toNat + 1 := by
    rw [BitVec.toNat_add, h1, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, by omega⟩

private theorem kcf_w0_shl1 {nc : Nat} {cid : BitVec 32} (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    ((cid <<< 1) <<< 1).toNat = 2 * (cid <<< 1).toNat ∧
    ((cid <<< 1) <<< 1 + 1#32).toNat = 2 * (cid <<< 1).toNat + 1 ∧
    ((cid <<< 1) <<< 1 + 1#32).toNat < 4 * nc :=
  kcf_step0_shl (k1_bv32_cid_w0 h hnc).2 hnc

private theorem kcf_w1_shl1 {nc : Nat} {cid : BitVec 32} (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    (((cid <<< 1) ||| 1#32) <<< 1).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat ∧
    (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat + 1 ∧
    (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat < 4 * nc :=
  kcf_step0_shl (k1_bv32_cid_w1 h hnc).2 hnc

private theorem kcf_w0_ne_w1 (cid : BitVec 32) (hcid : cid.toNat < 32768) :
    cid <<< 1 ≠ (cid <<< 1) ||| 1#32 := by
  have h0 := (k1_bv32_cid_w0 hcid (by omega)).1
  have h1 := (k1_bv32_cid_w1 hcid (by omega)).1
  intro h; rw [h] at h0; omega

private theorem kcf_step0_wl_even_odd {wn wb : List (BitVec 32)} {w vo : BitVec 32} {mc : Nat}
    (hwn_eq : wn.length = wb.length) (hwn_mc : wn.length = 2 * mc)
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768)
    {tl : BitVec 32} (_htl_ne : tl ≠ 0xFFFFFFFF#32)
    (htl_bd : tl.toNat < 2 * mc) (hne : w.toNat ≠ tl.toNat) :
    (((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo).set (tl <<< 1).toNat w =
      kittenInterleave ((wn.set tl.toNat w).set w.toNat 0xFFFFFFFF#32)
        (wb.set w.toNat vo) := by
  have hw_len : w.toNat < wn.length := by omega
  have htl_wn : tl.toNat < wn.length := by omega
  have hwp := kcf_step0_shl hw hmc
  have htp := (kcf_step0_shl htl_bd hmc).1
  have hev1 : (kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32 =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) wb := by
    rw [hwp.1]; exact kittenInterleave_set_even _ hwn_eq hw_len
  have hodd1 : (kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) wb).set
      (w <<< 1 + 1#32).toNat vo =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
    rw [hwp.2.1]; exact kittenInterleave_set_odd _ (by simp [hwn_eq]) (by simp [hw_len])
  have hev2 : (kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32)
      (wb.set w.toNat vo)).set (tl <<< 1).toNat w =
      kittenInterleave ((wn.set w.toNat 0xFFFFFFFF#32).set tl.toNat w)
        (wb.set w.toNat vo) := by
    rw [htp]; exact kittenInterleave_set_even _ (by simp [hwn_eq]) (by simp [htl_wn])
  rw [hev1, hodd1, hev2, List.set_comm 0xFFFFFFFF#32 w hne]

private theorem kcf_step0_wl_nil {wn wb : List (BitVec 32)} {w vo : BitVec 32} {mc : Nat}
    (hwn_eq : wn.length = wb.length) (hwn_mc : wn.length = 2 * mc)
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768) :
    ((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
  have hw_len : w.toNat < wn.length := by omega
  have hwp := kcf_step0_shl hw hmc
  rw [hwp.1, kittenInterleave_set_even _ hwn_eq hw_len, hwp.2.1,
    kittenInterleave_set_odd _ (by simp [hwn_eq]) (by simp [hw_len])]

private theorem kcf_watch_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {l w : BitVec 32}
    {hdr csz : List (BitVec 32)} {wh wn wb wt : List (BitVec 32)}
    {vo : BitVec 32} (hmc : E.maxCl ≤ 32768) (hev : l.toNat < 2 * E.effV)
    (hwn_eq : wn.length = wb.length) (hw : w.toNat < 2 * E.maxCl)
    (hwh_len : wh.length = 2 * E.effV) (hwt_len : wt.length = 2 * E.effV)
    (htl_bd : wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        wt[l.toNat]?.getD 0xFFFFFFFF#32 ≠ w))
    (hwn_mc : wn.length = 2 * E.maxCl)
    {pwl : List (BitVec 32)}
    (hpwl_eq : pwl = ((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo)
    {rest : Mem 64 → Prop} {m : Mem 64} (J : Cont [])
    (hm : (array (t := i32) kPtr hdr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) pwl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) csz ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ rest))))) m)
    (hJ : ∀ m',
      (array (t := i32) kPtr hdr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          (if wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then wh.set l.toNat w else wh) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
            (kittenInterleave
              ((if wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then wn
                else wn.set (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat w).set w.toNat 0xFFFFFFFF#32)
              (wb.set w.toNat vo)) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) csz ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ rest))))) m' →
      J () m') :
    wp Γ Q X (kcfWatchTailExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
      (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) l w J) m := by
  have htl_get : wt[l.toNat]'(by omega) = wt[l.toNat]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hpwl_len : pwl.length = 4 * E.maxCl := by
    rw [hpwl_eq]; simp [kittenInterleave_length hwn_eq, hwn_mc]; omega
  dsimp only [kcfWatchTailExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pwh pwh_h _ hm1
        have htl_eq : wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
          rw [← htl_get]; assumption
        have hpwl_nil :
            pwl = kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
          rw [hpwl_eq]; exact kcf_step0_wl_nil hwn_eq hwn_mc hw hmc
        simp only [htl_eq, ↓reduceIte, ← pwh_h, ← hpwl_nil]
        exact hm1
    · ftactic =>
        have htl_ne : wt[l.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
          rw [← htl_get]; assumption
        have htl_b := htl_bd.resolve_left htl_ne
        have htl_lt : (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl := htl_b.1
        have htl_shl : ((wt[l.toNat]'(by omega)) <<< 1).toNat < 4 * E.maxCl := by
          rw [htl_get]; have := (kcf_step0_shl htl_lt hmc).1; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pwl2 pwl2_h _ hm1
            have hne_w : w.toNat ≠ (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat :=
              fun h => htl_b.2 (BitVec.eq_of_toNat_eq h.symm)
            have hpwl_ev : pwl2 = kittenInterleave
                ((wn.set (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat w).set w.toNat 0xFFFFFFFF#32)
                (wb.set w.toNat vo) := by
              rw [pwl2_h, hpwl_eq, htl_get]
              exact kcf_step0_wl_even_odd hwn_eq hwn_mc hw hmc htl_ne htl_lt hne_w
            simp only [htl_ne, ↓reduceIte, ← hpwl_ev]
            exact hm1

private theorem kcf_hdr29_eq (ks : KittenState) (h : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[116 / 4]'(by rw [kittenHdrWords_length h]; decide) =
      ks.hdrTail[4]?.getD 0#32 := by
  unfold kittenHdrWords
  rw [List.getElem_append_right (by simp), List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp

@[reducible, expose] public noncomputable def kcfWatchBodyExpr (E : KittenSub) (kPtr : BitVec 64)
    (nc bf : BitVec 32) (Js_c : Cont []) : Expr Val Cont [i32] :=
  let p_wh := kPtr + BitVec.ofNat 64 (4 * E.oWHead)
  let p_wl := kPtr + BitVec.ofNat 64 (4 * E.oWLink)
  let p_wt := kPtr + BitVec.ofNat 64 (4 * E.oWTail)
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p12 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p12.fst, Arg.imm 4, ()) }
    fun p13 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p13.fst, ()) } fun p14 =>
  Expr.load i32 (Arg.var p14.fst) fun ld_l0 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p15 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p15.fst, Arg.imm 4, ()) }
    fun p16 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p16.fst, ()) } fun p17 =>
  Expr.load i32 (Arg.var p17.fst) fun ld_l1 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var nc, Arg.imm 1, ()) }
    fun p_w0 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p_w0.fst, Arg.imm 1, ()) }
    fun p_w1 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var p_w0.fst, Arg.imm 1, ()) }
    fun p_w0p =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var p_w1.fst, Arg.imm 1, ()) }
    fun p_w1p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_w0p.fst, ()) } fun p18 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p18.fst, Arg.imm 4, ()) }
    fun p19 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_wl, Arg.var p19.fst, ()) }
    fun p20 =>
  Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p20.fst)
    (Expr.let_
       { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_w0p.fst, Arg.imm 1, ()) }
       fun p21 =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p21.fst, ()) } fun p22 =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p22.fst, Arg.imm 4, ()) }
       fun p23 =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_wl, Arg.var p23.fst, ()) }
       fun p24 =>
     Expr.let_
       { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld_l1, Arg.var bf, ()) }
       fun p25 =>
     Expr.store (Arg.var (t := i32) p25.fst) (Arg.var p24.fst)
       (Expr.group (sig := [[]])
         (fun _Js1 =>
           Blocks.cons
             (fun _ =>
               Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_l0, ()) }
                 fun p26 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p26.fst, Arg.imm 4, ()) } fun p27 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p_wt, Arg.var p27.fst, ()) } fun p28 =>
               Expr.store (Arg.var (t := i32) p_w0.fst) (Arg.var p28.fst)
                 (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_w1p.fst, ()) }
                    fun p29 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p29.fst, Arg.imm 4, ()) } fun p30 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_wl, Arg.var p30.fst, ()) } fun p31 =>
                  Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p31.fst)
                    (Expr.let_
                       { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_w1p.fst, Arg.imm 1, ()) } fun p32 =>
                     Expr.let_
                       { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p32.fst, ()) }
                       fun p33 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p33.fst, Arg.imm 4, ()) } fun p34 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_wl, Arg.var p34.fst, ()) } fun p35 =>
                     Expr.let_
                       { sig := [i32, i32], code := OpCode.or i32,
                         args := (Arg.var ld_l0, Arg.var bf, ()) } fun p36 =>
                     Expr.store (Arg.var (t := i32) p36.fst) (Arg.var p35.fst)
                       (Expr.group (sig := [[]])
                         (fun _Js2 =>
                           Blocks.cons
                             (fun _ =>
                               Expr.let_
                                 { sig := [i32], code := OpCode.zext 32 64,
                                   args := (Arg.var ld_l1, ()) } fun p37 =>
                               Expr.let_
                                 { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var p37.fst, Arg.imm 4, ()) } fun p38 =>
                               Expr.let_
                                 { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var p_wt, Arg.var p38.fst, ()) } fun p39 =>
                               Expr.store (Arg.var (t := i32) p_w1.fst) (Arg.var p39.fst)
                                 (Expr.jump Js_c ()))
                             Blocks.nil)
                         fun Js2 =>
                           kcfWatchTailExpr p_wh p_wl p_wt ld_l1 p_w1.fst Js2.fst))))
             Blocks.nil)
         fun Js1 =>
           kcfWatchTailExpr p_wh p_wl p_wt ld_l0 p_w0.fst Js1.fst))

set_option framecalc.foldPk false in
private theorem kcf_connect_watch_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {stL : KittenState} {cid bf l0 l1 : BitVec 32}
    {Js_c : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsh : stL.ShapesOk E) (hcid : cid.toNat < E.maxCl)
    (hl0_eq : stL.kl[0]? = some l0) (hl1_eq : stL.kl[1]? = some l1)
    (hl0 : l0.toNat < 2 * E.effV) (hl1 : l1.toNat < 2 * E.effV)
    (hbf_eq : (if ((stL.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
      then 0x80000000#32 else 0#32) = bf)
    (htl0 : stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 ≠ cid <<< 1))
    (htl1 : stL.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((stL.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        stL.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ ((cid <<< 1) ||| 1#32)))
    (hm : (kittenMem E kPtr stL ⋆ R) m)
    (hJ : ∀ m', (kittenMem E kPtr (kittenWatchStep stL cid l0 l1) ⋆ R) m' → Js_c () m') :
    wp Γ Q X (kcfWatchBodyExpr E kPtr cid bf Js_c) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have h0_kl : 0 < stL.kl.length := by rw [hsh.kl_len]; omega
  have h1_kl : 1 < stL.kl.length := by rw [hsh.kl_len]; omega
  have hkl0_get : stL.kl[0]'h0_kl = l0 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem h0_kl]; exact hl0_eq
  have hkl1_get : stL.kl[1]'h1_kl = l1 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem h1_kl]; exact hl1_eq
  have hwl_eq : stL.wnext.length = stL.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have hwl_len : (kittenInterleave stL.wnext stL.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq, hsh.wnext_len]; omega
  have hw0 := k1_bv32_cid_w0 hcid hmc_b.2
  have hw1 := k1_bv32_cid_w1 hcid hmc_b.2
  have hw0p := kcf_w0_shl1 hcid hmc_b.2
  have hw1p := kcf_w1_shl1 hcid hmc_b.2
  have hwh_len := hsh.whead_len
  have hwt_len := hsh.wtail_len
  let w0 : BitVec 32 := cid <<< 1
  let w1 : BitVec 32 := w0 ||| 1#32
  let ks1 := kittenWatchStep0 stL w0 l0 (l1 ||| bf)
  let ks2 := kittenWatchStep stL cid l0 l1
  have hks2_def : ks2 = kittenWatchStep stL cid l0 l1 := rfl
  clear_value ks2
  have hstep_eq : ks2 = kittenWatchStep0 ks1 w1 l1 (l0 ||| bf) := by
    rw [hks2_def]; dsimp only [kittenWatchStep, kittenClauseSize, ks1]; rw [hbf_eq]
  have hsh1 : ks1.ShapesOk E := kittenWatchStep0_preserves_shapes hsh _ _ _
  have hwl_eq1 : ks1.wnext.length = ks1.wblit.length := hsh1.wnext_len.trans hsh1.wblit_len.symm
  have hwl_len1 : (kittenInterleave ks1.wnext ks1.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq1, hsh1.wnext_len]; omega
  have hks1_def : ks1 = kittenWatchStep0 stL w0 l0 (l1 ||| bf) := rfl
  clear_value ks1
  have hmA := kittenMem_to_k2Analyze hm
  dsimp only [kcfWatchBodyExpr, K2AnalyzeMem] at hmA ⊢
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      clear hmA
      rw [hkl0_get, hkl1_get]
      rw [kittenMem_eq_watch, sep_assoc] at hm
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join0 (fun m1 =>
            (array (t := i32) kPtr (kittenHdrWords stL) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                  (kittenInterleave ks1.wnext ks1.wblit) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) stL.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) stL.wtail ⋆
                      (kittenWatchRest E kPtr stL ⋆ R)))))) m1) ?_ ?_
          · intro _J1 m1 hm1
            rw [Blocks.get_here]
            have htl1_bd : ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
                ((ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
                  ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ w1) := by
              rw [hks1_def]; dsimp only [kittenWatchStep0]
              by_cases hl01 : l0.toNat = l1.toNat
              · rw [← hl01, List.getElem?_set_self (by rw [hsh.wtail_len]; exact hl0),
                  Option.getD_some]
                right; exact ⟨hw0.2, kcf_w0_ne_w1 cid (Nat.lt_of_lt_of_le hcid hmc_b.2)⟩
              · rw [List.getElem?_set_ne hl01]; exact htl1
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i pwt0 pwt0_h _ _ _ pwl0 pwl0_h _ _ _ pwl1 pwl1_h _ hm1'
                have hpwt0_eq : pwt0 = ks1.wtail := by rw [pwt0_h, hks1_def]; rfl
                rw [hpwt0_eq] at hm1'
                refine wp_join0 (fun m2 =>
                  (array (t := i32) kPtr (kittenHdrWords stL) ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks2.whead ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                        (kittenInterleave ks2.wnext ks2.wblit) ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) stL.clSz ⋆
                          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
                            (kittenWatchRest E kPtr stL ⋆ R)))))) m2) ?_ ?_
                · intro _J2 m2 hm2
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ pwt pwt_h _ hm3
                      have hwt_eq : pwt = ks2.wtail := by rw [pwt_h, hstep_eq]; rfl
                      have hhdr_eq : kittenHdrWords ks2 = kittenHdrWords stL := by
                        rw [hks2_def]; rfl
                      have hcsz_eq : ks2.clSz = stL.clSz := by rw [hks2_def]; rfl
                      have hrest_eq : kittenWatchRest E kPtr ks2 = kittenWatchRest E kPtr stL := by
                        rw [hks2_def]; rfl
                      simp only [← hks2_def, kittenMem_eq_watch, sep_assoc, hhdr_eq, ← hwt_eq,
                        hcsz_eq, hrest_eq]
                      exact hm3
                · intro _J2 hJ2
                  refine kcf_watch_tail_wp hmc_b.2 hl1 hwl_eq1 hw1.2 hsh1.whead_len hsh1.wtail_len
                    htl1_bd hsh1.wnext_len (by rw [pwl1_h, pwl0_h]) _J2 hm1' ?_
                  intro m2 hm2
                  have hw2 : ks2.whead =
                      (if ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                      then ks1.whead.set l1.toNat (cid <<< 1 ||| 1#32) else ks1.whead) := by
                    rw [hstep_eq]; rfl
                  have hn2 : ks2.wnext =
                      ((if ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                      then ks1.wnext
                      else ks1.wnext.set (ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat
                        (cid <<< 1 ||| 1#32)).set (cid <<< 1 ||| 1#32).toNat 0xFFFFFFFF#32) := by
                    rw [hstep_eq]; rfl
                  have hb2 : ks2.wblit = ks1.wblit.set (cid <<< 1 ||| 1#32).toNat (l0 ||| bf) := by
                    rw [hstep_eq]; rfl
                  rw [← hw2, ← hn2, ← hb2] at hm2
                  exact hJ2 m2 hm2
          · intro _J1 hJ1
            rename_i pwl0 pwl0_h _ _ _ pwl1 pwl1_h _ hm1
            refine kcf_watch_tail_wp hmc_b.2 hl0 hwl_eq hw0.2 hsh.whead_len hsh.wtail_len
              htl0 hsh.wnext_len (by rw [pwl1_h, pwl0_h]) _J1 hm1 ?_
            intro m1 hm1'
            have hw1' : ks1.whead =
                (if stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                then stL.whead.set l0.toNat (cid <<< 1) else stL.whead) := by rw [hks1_def]; rfl
            have hn1' : ks1.wnext =
                ((if stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                then stL.wnext
                else stL.wnext.set (stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32).toNat
                  (cid <<< 1)).set (cid <<< 1).toNat 0xFFFFFFFF#32) := by rw [hks1_def]; rfl
            have hb1' : ks1.wblit = stL.wblit.set (cid <<< 1).toNat (l1 ||| bf) := by
              rw [hks1_def]; rfl
            rw [← hw1', ← hn1', ← hb1'] at hm1'
            exact hJ1 m1 hm1'

set_option framecalc.foldPk false in
private theorem kcf_connect_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF stL : KittenState} {nkl : BitVec 32} {R : Mem 64 → Prop} {mTk : Mem 64}
    (hE : E.Valid) (hinvF : KittenInv E.cap P stF) (hmvF : stF.max_v = E.mv32)
    (hinvL : KittenInv E.cap P stL) (hmvL : stL.max_v = E.mv32)
    (hshL : stL.ShapesOk E) (hsyncL : KittenTrailSynced stL)
    (htlL : kittenTailEq E.cap ks stL) (hpresF : KittenAnaPreserved ks stF)
    (hnc_lt_max : stF.nc.toNat < E.maxCl) (hnc_lt_L : stF.nc.toNat < stL.nc.toNat)
    (hnkl_pos : 1 ≤ nkl.toNat)
    (hsz_L : kittenClauseSize stL stF.nc.toNat = nkl.toNat)
    (hlits_L : ∀ k < nkl.toNat,
      stL.arena[kittenClauseOff stL stF.nc.toNat + k]? = stL.kl[k]?)
    (hkl_lt : ∀ k < nkl.toNat, (stL.kl[k]?.getD 0#32).toNat < 2 * stL.nv.toNat)
    (hL_nv : stL.nv = stF.nv) (hL_lvl : stL.lvl = stF.lvl)
    (hL_nass : stL.nassump = stF.nassump) (hL_ass : stL.assump = stF.assump)
    (hL_inc : stL.incons = stF.incons) (hL_neq : stL.neq = stF.neq)
    (hL_wh : stL.whead = stF.whead) (hL_wn : stL.wnext = stF.wnext)
    (hL_wt : stL.wtail = stF.wtail)
    (hmTk : (kittenMem E kPtr stL ⋆ R) mTk)
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfConnectTailExpr E kPtr nkl stF.nc) mTk := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hclL := kittenInv_clauses_at hE hinvL hmvL
  have hnvL := hclL.nv_le
  have hkhL : (kittenHdrWords stL).length = 32 := kittenHdrWords_length hshL.hdrTail_len
  dsimp only [kcfConnectTailExpr]
  refine wp_unroll_group fun JsC hJsC => ?_
  have hDoneC : ∀ (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → KittenTrailSynced ks' → kittenTailEq E.cap ks ks' →
      ks'.nv = ks.nv → ks'.lvl = ks.lvl → ks'.nassump = ks.nassump →
      ks'.assump = ks.assump → ks'.incons = ks.incons → ks'.neq = ks.neq →
      stF.nc.toNat < ks'.nc.toNat → (kittenMem E kPtr ks' ⋆ R) m' → JsC () m' :=
    fun ks' m' hi hs ht h1 h2 h3 h4 h5 h6 hnc hm' =>
      hJsC () m' (by
        rw [Blocks.get_here]
        exact hQ stF.nc ks' m' hi hs ht h1 h2 h3 h4 h5 h6 (Or.inr hnc) hm')
  sym =>
    fstep
    ftactic =>
      refine ⟨fun heq1_t => ?_, fun heq1_f => ?_⟩
      · have hnkl1 : nkl = 1#32 := by simpa [Arg.val, liftCmp, CmpOp.evalBits] using heq1_t
        have hsz1 : kittenClauseSize stL stF.nc.toNat = 1 := by rw [hsz_L, hnkl1]; rfl
        have hmLA := kittenMem_to_k2Analyze hmTk
        have h29_L := kcf_hdr29_eq stL hshL.hdrTail_len
        let nu := stL.hdrTail[4]?.getD 0#32
        let stU := if nu.toNat < E.effV then
          { stL with
            hdrTail := stL.hdrTail.set 4 (nu + 1#32)
            units := stL.units.set nu.toNat stF.nc }
          else stL
        obtain ⟨hinvU, hsyncU, _, htlU, hnc_lt_U, hu_lvl, hu_nv, _, _, _, _, _,
          hu_nass, hu_ass, hu_inc, _, hu_nq, _⟩ :=
          k2a_add_unit_preserves hE hinvL hmvL hsyncL htlL hnc_lt_L hsz1
        dsimp only [K2AnalyzeMem] at hmLA
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [h29_L, k1_ptr_units_step kPtr hE]
            refine wp_unroll_group fun JsU hJsU => ?_
            have hDoneU : ∀ mU, (kittenMem E kPtr stU ⋆ R) mU → JsU () mU := fun mU hmU =>
              hJsU () mU (by
                rw [Blocks.get_here]
                exact hDoneC stU mU hinvU hsyncU htlU
                  (hu_nv.trans (hL_nv.trans hpresF.nv)) (hu_lvl.trans (hL_lvl.trans hpresF.lvl))
                  (hu_nass.trans (hL_nass.trans hpresF.nassump))
                  (hu_ass.trans (hL_ass.trans hpresF.assump))
                  (hu_inc.trans (hL_inc.trans hpresF.incons))
                  (hu_nq.trans (hL_neq.trans hpresF.neq)) hnc_lt_U hmU)
            sym =>
              fstep
              ftactic =>
                refine ⟨fun hnu_t => ?_, fun hnu_f => ?_⟩
                · have hnu_lt : nu.toNat < E.effV := by
                    simpa [Arg.val, BitVec.ult, hmv_nat] using hnu_t
                  have hnu_len : nu.toNat < stL.units.length := by rw [hshL.units_len]; exact hnu_lt
                  have hmLU := hmLA
                  rw [k2a_units_to_front] at hmLU
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ pUn pUn_h _ _ mU pNu pNu_h _ hmU
                      rw [pNu_h, pUn_h] at hmU
                      have hstU_eq : stU = { stL with
                          hdrTail := stL.hdrTail.set 4 (nu + 1#32)
                          units := stL.units.set nu.toNat stF.nc } := by
                        dsimp only [stU]; exact k1a_ite_t hnu_lt
                      have hhdr_u := k2a_hdr_set_nunits stL (nu + 1#32) hshL.hdrTail_len
                        (pk := (kittenHdrWords stL).set (116 / 4) (nu + 1#32)) rfl
                      rw [hhdr_u] at hmU
                      have hmU' : K2AnalyzeMem E kPtr stU R mU := by
                        rw [hstU_eq]; dsimp only [K2AnalyzeMem]
                        rw [k2a_units_to_front]; simp only [sep_assoc]; exact hmU
                      exact hQ stF.nc stU mU hinvU hsyncU htlU
                        (hu_nv.trans (hL_nv.trans hpresF.nv))
                        (hu_lvl.trans (hL_lvl.trans hpresF.lvl))
                        (hu_nass.trans (hL_nass.trans hpresF.nassump))
                        (hu_ass.trans (hL_ass.trans hpresF.assump))
                        (hu_inc.trans (hL_inc.trans hpresF.incons))
                        (hu_nq.trans (hL_neq.trans hpresF.neq))
                        (Or.inr hnc_lt_U) (k2Analyze_to_kittenMem hmU')
                · have hnu_ge : ¬ nu.toNat < E.effV := by
                    simpa [Arg.val, BitVec.ult, hmv_nat] using hnu_f
                  have hstU_eq : stU = stL := by dsimp only [stU]; exact k1a_ite_f hnu_ge
                  exact hDoneU mTk (by rw [hstU_eq]; exact hmTk)
      · have hnkl_ge2 : 2 ≤ nkl.toNat := by
          have hc : nkl ≠ 1#32 := by simpa [Arg.val, liftCmp, CmpOp.evalBits] using heq1_f
          have : nkl.toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
          omega
        have h0_kl : 0 < stL.kl.length := by rw [hshL.kl_len]; omega
        have h1_kl : 1 < stL.kl.length := by rw [hshL.kl_len]; omega
        let l0 := stL.kl[0]'h0_kl
        let l1 := stL.kl[1]'h1_kl
        have hl0_lt : l0.toNat < 2 * stL.nv.toNat := by
          have h := hkl_lt 0 (by omega)
          rwa [List.getElem?_eq_getElem h0_kl, Option.getD_some] at h
        have hl1_lt : l1.toNat < 2 * stL.nv.toNat := by
          have h := hkl_lt 1 (by omega)
          rwa [List.getElem?_eq_getElem h1_kl, Option.getD_some] at h
        have hl0_eff : l0.toNat < 2 * E.effV := by omega
        have hl1_eff : l1.toNat < 2 * E.effV := by omega
        let bf : BitVec 32 := if nkl = 2#32 then 0x80000000#32 else 0#32
        have hbf_eq : (if ((stL.clSz[stF.nc.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
            then 0x80000000#32 else 0#32) = bf := by
          have hsz_eq : ((stL.clSz[stF.nc.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = nkl.toNat :=
            hsz_L
          rw [hsz_eq]; dsimp only [bf]
          by_cases h2 : nkl = 2#32
          · subst h2; rfl
          · have h2n : nkl.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
            simp [h2, h2n]
        have hw0 := k1_bv32_cid_w0 hnc_lt_max hmc_b.2
        have hw1 := k1_bv32_cid_w1 hnc_lt_max hmc_b.2
        have htl0 := k2a_watch_wtail_pre hE hinvF hmvF rfl hnc_lt_max hL_wt
          (by rw [← hL_nv]; exact hl0_lt) (by rw [hw0.1]; omega)
        have htl1_pre := k2a_watch_wtail_pre hE hinvF hmvF rfl hnc_lt_max hL_wt
          (by rw [← hL_nv]; exact hl1_lt) (by rw [hw1.1]; omega)
        have hlit0 : (stL.arena[kittenClauseOff stL stF.nc.toNat]?.getD 0#32).toNat = l0.toNat := by
          have h := hlits_L 0 (by omega)
          rw [Nat.add_zero] at h
          rw [h, List.getElem?_eq_getElem h0_kl, Option.getD_some]
        have hlit1 :
            (stL.arena[kittenClauseOff stL stF.nc.toNat + 1]?.getD 0#32).toNat = l1.toNat := by
          have h := hlits_L 1 (by omega)
          rw [h, List.getElem?_eq_getElem h1_kl, Option.getD_some]
        have hl0_mem : l0.toNat ∈ kittenClauseLits stL stF.nc.toNat := by
          have hwf := hclL.cl_wf stF.nc.toNat hnc_lt_L
          have hal_le := hclL.alen_le
          have har_lt : kittenClauseOff stL stF.nc.toNat < stL.arena.length := by
            rw [hshL.arena_len]; omega
          unfold kittenClauseLits; rw [List.mem_map]
          refine ⟨stL.arena[kittenClauseOff stL stF.nc.toNat]'har_lt, ?_, ?_⟩
          · rw [List.mem_take_iff_getElem]
            refine ⟨0, by rw [List.length_drop, hshL.arena_len]; omega, by simp [List.getElem_drop]⟩
          · rw [← hlit0, List.getElem?_eq_getElem har_lt, Option.getD_some]
        have hl1_mem : l1.toNat ∈ kittenClauseLits stL stF.nc.toNat := by
          have hwf := hclL.cl_wf stF.nc.toNat hnc_lt_L
          have hal_le := hclL.alen_le
          have har_lt : kittenClauseOff stL stF.nc.toNat + 1 < stL.arena.length := by
            rw [hshL.arena_len]; omega
          unfold kittenClauseLits; rw [List.mem_map]
          refine ⟨stL.arena[kittenClauseOff stL stF.nc.toNat + 1]'har_lt, ?_, ?_⟩
          · rw [List.mem_take_iff_getElem]
            refine ⟨1, by rw [List.length_drop, hshL.arena_len]; omega, by simp [List.getElem_drop]⟩
          · rw [← hlit1, List.getElem?_eq_getElem har_lt, Option.getD_some]
        have ⟨hinvW, hsyncW, _, htlW⟩ := k2a_watch_step_preserves_inv hE hinvF hinvL hmvL hsyncL
          htlL rfl hnc_lt_L hL_nv hL_wh hL_wn hL_wt hl0_lt hl1_lt (by omega) hl0_mem hl1_mem
          hlit0 hlit1
        have hptr_wh := k1_ptr_whead kPtr hE
        have hptr_wl := k1_ptr_wlink_step kPtr hE
        have hptr_wt := k1_ptr_wtail_step kPtr hE
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hptr_wh, hptr_wl, hptr_wt]
            refine k1_wp_val_group (bf, ()) ?_ ?_
            · intro Jbf
              rw [Blocks.get_here]
              exact kcf_connect_watch_wp hE hshL hnc_lt_max
                (List.getElem?_eq_getElem h0_kl) (List.getElem?_eq_getElem h1_kl)
                hl0_eff hl1_eff hbf_eq htl0 htl1_pre hmTk fun m' hm' =>
                hDoneC (kittenWatchStep stL stF.nc l0 l1) m' hinvW hsyncW htlW
                  (hL_nv.trans hpresF.nv) (hL_lvl.trans hpresF.lvl)
                  (hL_nass.trans hpresF.nassump) (hL_ass.trans hpresF.assump)
                  (hL_inc.trans hpresF.incons) (hL_neq.trans hpresF.neq) hnc_lt_L hm'
            · intro Jbf hJbf
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have h2 : nkl = 2#32 := by assumption
                    have hbf : (2147483648 : BitVec 32) = bf := by
                      dsimp only [bf]; simp only [h2, ↓reduceIte]; rfl
                    rw [hbf]; exact hJbf
                · ftactic =>
                    have h2 : nkl ≠ 2#32 := by assumption
                    have hbf : (0 : BitVec 32) = bf := by
                      dsimp only [bf]; simp only [eq_false h2, ↓reduceIte]; rfl
                    rw [hbf]; exact hJbf

set_option framecalc.foldPk false in
private theorem kcf_learn_ticks_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF : KittenState} {ar7 : List (BitVec 32)} {nana nkl nant enc_na : BitVec 32}
    {R : Mem 64 → Prop} {mOff : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinvF : KittenInv E.cap P stF) (hmvF : stF.max_v = E.mv32)
    (hshF : stF.ShapesOk E) (hsyncF : KittenTrailSynced stF) (htlF : kittenTailEq E.cap ks stF)
    (hpresF : KittenAnaPreserved ks stF)
    (hnc_lt : stF.nc.toNat < E.maxCl) (hna_le : nana.toNat ≤ E.effV)
    (hnk_le : nkl.toNat ≤ E.effV) (hnkl_pos : 1 ≤ nkl.toNat)
    (hnant_le : stF.alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat,
      (stF.arena[stF.alen.toNat + j]?.getD 0#32).toNat < stF.nc.toNat)
    (hfit : stF.alen.toNat + nant.toNat + nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stF.alen.toNat + nant.toNat, ar7[k]? = stF.arena[k]?)
    (har7_lits : ∀ k < nkl.toNat,
      ar7[stF.alen.toNat + nant.toNat + k]? = stF.kl[k]?)
    (hkl_lt : ∀ k < nkl.toNat, (stF.kl[k]?.getD 0#32).toNat < 2 * stF.nv.toNat)
    (hent : kittenSemEntails P ((stF.kl.take nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ nant.toNat) (henc_16 : enc_na.toNat ≤ 0xFFFF)
    (hmOff : K2CfMem E kPtr
      { stF with arena := ar7, clOff := stF.clOff.set stF.nc.toNat (stF.alen + nant) } R mOff)
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfLearnTailExpr E kPtr nkl stF.nc (stF.alen + nant) enc_na) mOff := by
  have hmc_b := kittenSub_maxCl_bounds hE
  have hcs_len : stF.nc.toNat < stF.clSz.length := by rw [hshF.clSz_len]; exact hnc_lt
  let l_off := stF.alen + nant
  let stPre : KittenState :=
    { stF with
      arena := ar7, alen := l_off + nkl,
      clOff := stF.clOff.set stF.nc.toNat l_off,
      clSz := stF.clSz.set stF.nc.toNat (nkl ||| 16384#32 ||| (enc_na <<< 16#32)),
      nc := stF.nc + 1#32 }
  have hshPre : stPre.ShapesOk E :=
    { hshF with
      clOff_len := by simp [stPre, hshF.clOff_len]
      clSz_len := by simp [stPre, hshF.clSz_len]
      arena_len := har7_len }
  have hkhOff : (kittenHdrWords { stF with
      arena := ar7,
      clOff := stF.clOff.set stF.nc.toNat (stF.alen + nant) }).length = 32 :=
    kittenHdrWords_length hshF.hdrTail_len
  dsimp only [kcfLearnTailExpr, K2CfMem] at hmOff ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pCo_h _ _ pCs_h _ _ _ _ pAl_h _ _ _ _ pNc_h _ hmPre
      have hrestPre :
          kittenCfRest E kPtr
              { stF with arena := ar7, clOff := stF.clOff.set stF.nc.toNat (stF.alen + nant) } =
            kittenCfRest E kPtr stPre := rfl
      rw [pNc_h, pAl_h, pCs_h, pCo_h, kcf_hdr_set_alen_nc, hrestPre] at hmPre
      have hmPre' : (kittenMem E kPtr stPre ⋆ R) _ :=
        k2Analyze_to_kittenMem (k2Cf_to_k2Analyze hmPre)
      refine wp_call_of_spec _ _
        (hAddTicks (kPtr, 1#64, ()) _ _ _ ⟨E, stPre, R, hE, hshPre, hmPre', ?_⟩)
      intro tk' mTk hmTk
      let stL := { stPre with ticks := tk' }
      obtain ⟨hinvL, hsyncL, hshL, htlL, hnc_lt_L, hsz_L⟩ :=
        kcf_learn_clause_preserves (tk' := tk') hE hinvF hmvF hsyncF htlF hnc_lt hna_le hnk_le
          hnkl_pos hnant_le hant_ok hfit har7_len har7_old har7_lits hkl_lt hent henc_le henc_16
      have hac := kittenSub_acap_bounds hE
      have hlits_L : ∀ k < nkl.toNat,
          stL.arena[kittenClauseOff stL stF.nc.toNat + k]? = stL.kl[k]? := by
        intro k hk
        have hoff : kittenClauseOff stL stF.nc.toNat = stF.alen.toNat + nant.toNat := by
          dsimp only [kittenClauseOff, stL, stPre, l_off]
          rw [List.getElem?_set_self (by rw [hshF.clOff_len]; exact hnc_lt), Option.getD_some]
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [hoff]; exact har7_lits k hk
      exact kcf_connect_wp hE hinvF hmvF hinvL hmvF hshL hsyncL htlL hpresF hnc_lt hnc_lt_L
        hnkl_pos hsz_L hlits_L hkl_lt rfl rfl rfl rfl rfl rfl rfl rfl rfl hmTk hQ

@[reducible, expose] public noncomputable def kcfCopyKlExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl base32 : BitVec 32) (cont : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js_cp =>
      Blocks.cons
        (fun p_108 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_108.fst, Arg.var nkl, ()) } fun p_109 =>
          Expr.jnz (Arg.var p_109.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var base32, Arg.var p_108.fst, ()) } fun p_1 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_1.fst, ()) }
              fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_3.fst, ()) }
              fun p_4 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_108.fst, ()) }
              fun p_5 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p_6.fst, ()) }
              fun p_7 =>
            Expr.load i32 (Arg.var p_7.fst) fun ld =>
            Expr.store (Arg.var (t := i32) ld) (Arg.var p_4.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_108.fst, Arg.imm 1, ()) } fun p_8 =>
              Expr.jump Js_cp.fst (Arg.var p_8.fst, ())))
            cont)
        Blocks.nil)
    fun Js_cp => Expr.jump Js_cp.fst (Arg.imm 0, ())

private theorem kcf_copy_kl_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {kl ar : List (BitVec 32)}
    {nkl alen nant : BitVec 32} {cont : Expr Val Cont [i32]} {Rest : Mem 64 → Prop}
    {m0 : Mem 64}
    (hev : E.effV ≤ 8192) (hac : E.acap ≤ dimacsBound)
    (har_len : ar.length = E.acap) (hkl_len : kl.length = E.effV)
    (hnk_le : nkl.toNat ≤ E.effV) (hfit : alen.toNat + nant.toNat + nkl.toNat ≤ E.acap)
    (hm0 : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆ Rest)) m0)
    (hcont : ∀ ar7 m7, ar7.length = E.acap →
      (∀ k < alen.toNat + nant.toNat, ar7[k]? = ar[k]?) →
      (∀ k < nkl.toNat, ar7[alen.toNat + nant.toNat + k]? = kl[k]?) →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar7 ⋆ Rest)) m7 →
      wp Γ Q X cont m7) :
    wp Γ Q X (kcfCopyKlExpr E kPtr nkl (alen + nant) cont) m0 := by
  let base := alen.toNat + nant.toNat
  dsimp only [kcfCopyKlExpr]
  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun p => nkl.toNat - p.1.toNat)
    (fun p m7 => p.1.toNat ≤ nkl.toNat ∧ p.2.length = E.acap ∧
      (∀ k < base, p.2[k]? = ar[k]?) ∧ (∀ k < p.1.toNat, p.2[base + k]? = kl[k]?) ∧
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) p.2 ⋆ Rest)) m7)
    (fun L7 hL7 => hL7 (0#32, ar) m0
      ⟨Nat.zero_le _, har_len, fun _ _ => rfl,
       fun _ hk => by simp only [BitVec.toNat_zero] at hk; omega, hm0⟩) ?_
  rintro L7 ⟨i7, ar7⟩ m7 ⟨hi7_le, har7_len, har7_old, har7_lits, hm7⟩ ih7
  rw [Blocks.get_here]
  dsimp only at hi7_le har7_len har7_old har7_lits hm7
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hi7_t => ?_, fun hi7_f => ?_⟩
      · have hi7_lt : i7.toNat < nkl.toNat := by simpa [Arg.val, BitVec.ult] using hi7_t
        have hi7_kl : i7.toNat < kl.length := by rw [hkl_len]; omega
        have hoff_i : (alen + nant + i7).toNat = base + i7.toNat := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, BitVec.toNat_add,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hoff_ar : (alen + nant + i7).toNat < ar7.length := by rw [hoff_i, har7_len]; omega
        have hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1 := by
          have : nkl.toNat ≤ 8192 := by omega
          bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pAr pAr_h _ hm7'
            let ar7' := ar7.set (base + i7.toNat) kl[i7.toNat]
            have hpAr_eq : pAr = ar7' := by rw [pAr_h, hoff_i]
            rw [hpAr_eq] at hm7'
            refine ih7 (i7 + 1#32, ar7') _ (by dsimp only; rw [hi7_1]; omega)
              ⟨by dsimp only; rw [hi7_1]; omega, by simp [ar7', har7_len], ?_, ?_, hm7'⟩
            · intro k hk
              rw [List.getElem?_set_ne (by omega : base + i7.toNat ≠ k)]
              exact har7_old k hk
            · intro k hk
              dsimp only at hk; rw [hi7_1] at hk
              by_cases hki : k = i7.toNat
              · subst hki
                have hbi_lt : base + i7.toNat < ar7.length := by
                  dsimp only [base]; rw [har7_len]; omega
                dsimp only [ar7']
                rw [List.getElem?_set_self hbi_lt, List.getElem?_eq_getElem hi7_kl]
              · have hne : base + i7.toNat ≠ base + k := by omega
                dsimp only [ar7']
                rw [List.getElem?_set_ne hne]
                exact har7_lits k (by omega)
      · have hi7_eq : i7.toNat = nkl.toNat := by
          have hc : ¬ i7.toNat < nkl.toNat := by simpa [Arg.val, BitVec.ult] using hi7_f
          omega
        rw [hi7_eq] at har7_lits
        exact hcont ar7 m7 har7_len har7_old har7_lits hm7

private theorem kcf_swap_kl_arena (A0 A1 A2 A3 A4 A5 KL A7 A8 A9 A10 AR REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (KL ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (AR ⋆ REST)))))))))))) =
    (KL ⋆ (AR ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ REST)))))))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem kcf_swap_cloff (A0 A1 A2 A3 A4 A5 A6 A7 A8 CO REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (CO ⋆ REST)))))))))) =
    (CO ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ REST)))))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

@[reducible, expose] public noncomputable def kcfClOffEncExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl nc nant off32 : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nc, ()) } fun p_1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_2.fst, ()) } fun p_3 =>
  Expr.store (Arg.var (t := i32) off32) (Arg.var p_3.fst)
    (Expr.group (sig := [[i32]])
      (fun _Js_enc =>
        Blocks.cons (fun p_e => kcfLearnTailExpr E kPtr nkl nc off32 p_e.fst) Blocks.nil)
      fun Js_enc =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
            args := (Arg.var nant, Arg.imm 65535, ()) } fun p_4 =>
        Expr.jnz (Arg.var p_4.fst)
          (Expr.jump Js_enc.fst (Arg.imm 65535, ()))
          (Expr.jump Js_enc.fst (Arg.var nant, ())))

private theorem kcf_cloff_enc_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {clOff0 : List (BitVec 32)}
    {nkl nc alen nant : BitVec 32} {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hco_len : nc.toNat < clOff0.length)
    (hm0 : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff0 ⋆ Rest) m0)
    (hCont : ∀ (enc_na : BitVec 32) mOff, enc_na.toNat ≤ nant.toNat → enc_na.toNat ≤ 0xFFFF →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (clOff0.set nc.toNat (alen + nant)) ⋆ Rest) mOff →
      wp Γ Q X (kcfLearnTailExpr E kPtr nkl nc (alen + nant) enc_na) mOff) :
    wp Γ Q X (kcfClOffEncExpr E kPtr nkl nc nant (alen + nant)) m0 := by
  dsimp only [kcfClOffEncExpr]
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      rename_i _ pCo pCo_h _ hmOff
      rw [pCo_h] at hmOff
      refine wp_unroll_group fun Js_e hJs_e => ?_
      sym =>
        fstep
        ftactic =>
          refine ⟨fun hgt_t => ?_, fun hgt_f => ?_⟩
          · have hgt : 65535 < nant.toNat := by
              simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_t
            refine hJs_e (65535#32, ()) _ ?_
            rw [Blocks.get_here]
            exact hCont 65535#32 _ (by change 65535 ≤ _; omega) (by decide) hmOff
          · have hle : nant.toNat ≤ 65535 := by
              have hc : ¬ 65535 < nant.toNat := by
                simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hgt_f
              omega
            refine hJs_e (nant, ()) _ ?_
            rw [Blocks.get_here]
            exact hCont nant _ (Nat.le_refl _) hle hmOff

@[reducible, expose] public noncomputable def kcfCleanupLearnExpr (E : KittenSub) (kPtr : BitVec 64)
    (nana nkl nant nc alen acap : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons
        (fun p_99 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_99.fst, Arg.var nana, ()) } fun p_100 =>
          Expr.jnz (Arg.var p_100.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_99.fst, ()) }
              fun p_1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_2.fst, ()) }
              fun p_3 =>
            Expr.load i32 (Arg.var p_3.fst) fun ld_v =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v, ()) }
              fun p_4 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                  Arg.var p_5.fst, ()) } fun p_6 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_99.fst, ()) }
              fun p_7a =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_7a.fst, Arg.imm 4, ()) } fun p_7b =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_7b.fst, ()) }
              fun p_7c =>
            Expr.load i32 (Arg.var p_7c.fst) fun ld_v2 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v2, ()) }
              fun p_7 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                  Arg.var p_8.fst, ()) } fun p_9 =>
            Expr.load i32 (Arg.var p_9.fst) fun ld_f =>
            Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 2, ()) } fun p_10 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_f, Arg.var p_10.fst, ()) } fun p_11 =>
            Expr.store (Arg.var (t := i32) p_11.fst) (Arg.var p_6.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_99.fst, Arg.imm 1, ()) } fun p_12 =>
              Expr.jump Js.fst (Arg.var p_12.fst, ())))
            (Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var nant, Arg.imm 0, ()) } fun p_101 =>
            Expr.jnz (Arg.var p_101.fst)
              (Expr.ret (Arg.imm 4294967295, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var nant, Arg.imm 1, ()) } fun p_102 =>
              Expr.jnz (Arg.var p_102.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var alen, ()) }
                  fun p_1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                      Arg.var p_2.fst, ()) } fun p_3 =>
                Expr.load i32 (Arg.var p_3.fst) fun ld =>
                Expr.ret (Arg.var ld, ()))
                (Expr.group (sig := [[]])
                  (fun _Js =>
                    Blocks.cons
                      (fun _ =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var alen, ()) }
                          fun p_1 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                              Arg.var p_2.fst, ()) } fun p_3 =>
                        Expr.load i32 (Arg.var p_3.fst) fun ld =>
                        Expr.ret (Arg.var ld, ()))
                      Blocks.nil)
                  fun Js_fb =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
                        args := (Arg.var nc, Arg.var E.mc32, ()) } fun p_103 =>
                    Expr.jnz (Arg.var p_103.fst)
                      (Expr.jump Js_fb.fst ())
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var alen, Arg.var nant, ()) } fun p_104 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_104.fst, Arg.var nkl, ()) } fun p_105 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                          args := (Arg.var p_105.fst, Arg.var acap, ()) } fun p_106 =>
                      Expr.jnz (Arg.var p_106.fst)
                        (Expr.jump Js_fb.fst ())
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var alen, Arg.var nant, ()) } fun p_107 =>
                        kcfCopyKlExpr E kPtr nkl p_107.fst
                          (kcfClOffEncExpr E kPtr nkl nc nant p_107.fst)))))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem kcf_cleanup_learn_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fls ana kl ar : List (BitVec 32)} {nana nkl nant : BitVec 32}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) (har_len : ar.length = E.acap)
    (hna_le : nana.toNat ≤ E.effV) (hnk_le : nkl.toNat ≤ E.effV) (hnk_pos : 1 ≤ nkl.toNat)
    (hfl_len : fls.length = E.effV) (hana_len : ana.length = E.effV) (hkl_len : kl.length = E.effV)
    (hseen : ∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      ∃ i < nana.toNat, (ana[i]?.getD 0#32).toNat = w)
    (hana_lt : ∀ i < nana.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hfl_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?)
    (hnant_le : ks.alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (hkl_lt : ∀ k < nkl.toNat, (kl[k]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hent : 0 < nant.toNat → kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat))
    (hm0 : K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m0)
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfCleanupLearnExpr E kPtr nana nkl nant ks.nc ks.alen ks.acap) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hmc32 := kittenSub_mc32_toNat hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hca_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)]
  let stMid : KittenState :=
    { ks with flags := fls, ana := ana, kl := kl, arena := ar, nana := nana }
  dsimp only [kcfCleanupLearnExpr]
  dsimp only [K2CfMem] at hm0 ⊢
  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun p => nana.toNat - p.1.toNat)
    (fun p m => p.1.toNat ≤ nana.toNat ∧ p.2.length = E.effV ∧
      (∀ v < ks.nv.toNat, (∃ j < p.1.toNat, (ana[j]?.getD 0#32).toNat = v) →
        (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
      (∀ v < ks.nv.toNat, (fls[v]?.getD 0#32 &&& 2#32) = 0#32 →
        (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
      (∀ v, ks.nv.toNat ≤ v → v < E.effV → p.2[v]? = fls[v]?) ∧
      K2CfMem E kPtr { ks with flags := p.2, ana := ana, kl := kl, arena := ar } R m)
    (fun L hL => hL (0#32, fls) m0
      ⟨Nat.zero_le _, hfl_len, fun _ _ ⟨_, hj, _⟩ => by simp only [BitVec.toNat_zero] at hj; omega,
       fun _ _ h0 => h0, fun _ _ _ => rfl, hm0⟩) ?_
  rintro L ⟨ai, fls_i⟩ m_i ⟨hai_le, hfl_i_len, hdone_i, horig_i, htl_i, hm_i⟩ ih
  rw [Blocks.get_here]
  dsimp only at hai_le hfl_i_len hdone_i horig_i htl_i hm_i
  dsimp only [K2CfMem] at hm_i
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hai_t => ?_, fun hai_f => ?_⟩
      · have hai_lt : ai.toNat < nana.toNat := by simpa [Arg.val, BitVec.ult] using hai_t
        have hai_ana : ai.toNat < ana.length := by rw [hana_len]; omega
        have hav_lt : (ana[ai.toNat]?.getD 0#32).toNat < ks.nv.toNat := hana_lt ai.toNat hai_lt
        have hav_fl : (ana[ai.toNat]'hai_ana).toNat < fls_i.length := by
          rw [hfl_i_len, List.getElem?_eq_getElem hai_ana, Option.getD_some] at *
          omega
        have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := by
          have : nana.toNat ≤ 8192 := by omega
          bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pFl pFl_h _ hm_next
            have hcf := k2a_clear_flags_step_inv (stB := stMid) hfl_i_len
              (by dsimp only [stMid]; exact hnv) (by dsimp only [stMid]; exact hai_lt)
              hav_lt hai1 hdone_i horig_i htl_i
            have hpFl_eq : pFl = fls_i.set ((ana[ai.toNat]?.getD 0#32).toNat)
                (fls_i[(ana[ai.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& ~~~2#32) := by
              rw [pFl_h, List.getElem?_eq_getElem hai_ana, Option.getD_some,
                List.getElem?_eq_getElem hav_fl, Option.getD_some]
            rw [hpFl_eq] at hm_next
            exact ih (ai + 1#32, _) _ (by dsimp only; rw [hai1]; omega)
              ⟨hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2, hm_next⟩
      · have hai_eq : ai.toNat = nana.toNat := by
          have hc : ¬ ai.toNat < nana.toNat := by simpa [Arg.val, BitVec.ult] using hai_f
          omega
        rw [hai_eq] at hdone_i
        let stF : KittenState :=
          { ks with flags := fls_i, ana := ana, kl := kl, arena := ar }
        have hfl_clean : ∀ v < stF.nv.toNat, (stF.flags[v]?.getD 0#32 &&& 2#32) = 0#32 := by
          intro v hv
          by_cases hnz : (fls[v]?.getD 0#32 &&& 2#32) = 0#32
          · exact horig_i v hv hnz
          · exact hdone_i v hv (hseen v hv hnz)
        have hshF : stF.ShapesOk E :=
          { hsh with
            flags_len := hfl_i_len
            ana_len := hana_len
            kl_len := hkl_len
            arena_len := har_len }
        have hpresF : KittenAnaPreserved ks stF :=
          kittenAnaPreserved_frame_ar ks har_old
        have ⟨hinvF, hsyncF⟩ :=
          k1a_inv_of_ana_clean hE hinv hmv hsync hshF hpresF hcl.alen_le
            hcl.nkl_le hcl.nana_le hfl_clean hcl.nunits_le hcl.units_ok hcl.fail_cid_ok
        have htlF : kittenTailEq E.cap ks stF := by
          refine ⟨rfl, rfl, fun w hw1 hw2 => ?_⟩
          have hwe : w < E.effV := by rw [hmv, kittenSub_mv32_toNat hE] at hw2; exact hw2
          have hfl_i_eq : fls_i[w]? = ks.flags[w]? := by
            rw [htl_i w hw1 hwe, hfl_tail w hw1 hwe]
          exact ⟨rfl, rfl, hfl_i_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hkhF :
            kittenHdrWords { ks with flags := fls_i, ana := ana, kl := kl, arena := ar } =
              kittenHdrWords stF := rfl
        have hrestF : kittenCfRest E kPtr
            { ks with flags := fls_i, ana := ana, kl := kl, arena := ar } =
            kittenCfRest E kPtr stF := rfl
        rw [hkhF, hrestF] at hm_i
        have hmF_kit : (kittenMem E kPtr stF ⋆ R) m_i :=
          k2Analyze_to_kittenMem (k2Cf_to_k2Analyze hm_i)
        clear L ih hai_le hai_eq hfl_i_len hdone_i horig_i htl_i hseen hana_lt hfl_tail hm0 stMid
        sym =>
          fstep
          ftactic =>
            refine ⟨fun _ => ?_, fun hnant_ne0 => ?_⟩
            · sym =>
                fstep
                ftactic =>
                  exact hQ 0xFFFFFFFF#32 stF m_i hinvF hsyncF htlF htlF.1 hpresF.lvl
                    hpresF.nassump hpresF.assump hpresF.incons hpresF.neq (Or.inl rfl) hmF_kit
            · have hnant_pos : 0 < nant.toNat := by
                have hc : nant ≠ 0#32 := by
                  simpa [Arg.val, liftCmp, CmpOp.evalBits] using hnant_ne0
                have : nant.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
                omega
              sym =>
                fstep
                ftactic =>
                  refine ⟨fun _ => ?_, fun _ => ?_⟩
                  · have hal_ar : ks.alen.toNat < ar.length := by rw [har_len]; omega
                    have har0_lt : (ar[ks.alen.toNat]?.getD 0#32).toNat < stF.nc.toNat :=
                      hant_ok 0 hnant_pos
                    sym =>
                      fstep; fstep; fstep; fstep; fstep
                      ftactic =>
                        have har_eq : ar[ks.alen.toNat]'hal_ar = ar[ks.alen.toNat]?.getD 0#32 := by
                          rw [List.getElem?_eq_getElem hal_ar, Option.getD_some]
                        rw [har_eq]
                        exact hQ _ stF m_i hinvF hsyncF htlF htlF.1 hpresF.lvl
                          hpresF.nassump hpresF.assump hpresF.incons hpresF.neq
                          (Or.inr har0_lt) hmF_kit
                  · refine wp_unroll_group fun Js_fb hJs_fb => ?_
                    have hfb : Js_fb () m_i := by
                      refine hJs_fb () m_i ?_
                      rw [Blocks.get_here]
                      have hal_ar : ks.alen.toNat < ar.length := by rw [har_len]; omega
                      have har0_lt : (ar[ks.alen.toNat]?.getD 0#32).toNat < stF.nc.toNat :=
                        hant_ok 0 hnant_pos
                      sym =>
                        fstep; fstep; fstep; fstep; fstep
                        ftactic =>
                          have har_eq : ar[ks.alen.toNat]'hal_ar =
                              ar[ks.alen.toNat]?.getD 0#32 := by
                            rw [List.getElem?_eq_getElem hal_ar, Option.getD_some]
                          rw [har_eq]
                          exact hQ _ stF m_i hinvF hsyncF htlF htlF.1 hpresF.lvl
                            hpresF.nassump hpresF.assump hpresF.incons hpresF.neq
                            (Or.inr har0_lt) hmF_kit
                    sym =>
                      fstep
                      ftactic =>
                        refine ⟨fun _ => ?_, fun hnc_f => ?_⟩
                        · sym => fstep; ftactic => exact hfb
                        · have hnc_lt : stF.nc.toNat < E.maxCl := by
                            have hc : ¬ E.mc32.toNat ≤ ks.nc.toNat := by
                              simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule, hmc32]
                                using hnc_f
                            dsimp only [stF]; omega
                          sym =>
                            fstep; fstep; fstep
                            ftactic =>
                              refine ⟨fun _ => ?_, fun hfit_f => ?_⟩
                              · sym => fstep; ftactic => exact hfb
                              · have hfit : ks.alen.toNat + nant.toNat + nkl.toNat ≤ E.acap := by
                                  have hc : ¬ ks.acap.toNat < ((ks.alen + nant) + nkl).toNat := by
                                    simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]
                                      using hfit_f
                                  have hadd : (ks.alen + nant).toNat =
                                      ks.alen.toNat + nant.toNat := by
                                    unfold dimacsBound at hac
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                  have hadd2 : ((ks.alen + nant) + nkl).toNat =
                                      ks.alen.toNat + nant.toNat + nkl.toNat := by
                                    unfold dimacsBound at hac
                                    rw [BitVec.toNat_add, hadd, Nat.mod_eq_of_lt (by omega)]
                                  omega
                                clear hmF_kit hfb hJs_fb
                                sym =>
                                  fstep
                                  ftactic =>
                                    rw [kcf_swap_kl_arena] at hm_i
                                    refine kcf_copy_kl_loop_wp hev.2.1 (Nat.le_of_lt hac.2)
                                      har_len hkl_len hnk_le hfit
                                      hm_i fun ar7 m7 har7_len har7_old har7_lits hm7' => ?_
                                    rw [← kcf_swap_kl_arena, kcf_swap_cloff] at hm7'
                                    have hco_len : ks.nc.toNat < ks.clOff.length := by
                                      rw [hsh.clOff_len]; exact hnc_lt
                                    clear hm_i
                                    refine kcf_cloff_enc_wp hco_len hm7'
                                      fun enc_na mOff henc_le henc_16 hmOff => ?_
                                    rw [← kcf_swap_cloff] at hmOff
                                    exact kcf_learn_ticks_wp (ks := ks) (stF := stF) hAddTicks hE
                                      hinvF (by dsimp only [stF]; exact hmv)
                                      hshF hsyncF htlF hpresF hnc_lt hna_le hnk_le
                                      hnk_pos hnant_le hant_ok
                                      hfit har7_len har7_old har7_lits hkl_lt (hent hnant_pos)
                                      henc_le henc_16 hmOff hQ

/-! ## 3. Inner Reason-Clause Loop (`kcf_j_step_add_lit`, `kcf_j_step_push`, `kcf_j_loop_wp`) -/


end LeanQbe.T.Examples.Kissat.Proofs.Kitten
