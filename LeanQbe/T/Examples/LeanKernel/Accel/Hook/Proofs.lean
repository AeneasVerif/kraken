/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Formal `FrameCalc` / `WP` Read-Only Non-Mutation & Codec Proofs (`Accel/Hook/Proofs`)

Proves (`0` `sorry`, `<= std3`, `XPost := False`):
1. **`NON_GROUND_MASK` Cache-Invariance Equivalence (`exprDataIsGround_iff`)**:
   `(d &&& 0xFFFFFF0000000000#64) == 0#64` iff all 4 non-ground flags (`hasFVar`, `hasExprMVar`,
   `hasLevelMVar`, `hasLevelParam`) are `false` AND `looseBVarRange == 0`.
2. **`EnvPinned` Accept & Tamper-Rejection Theorems over Live `SpecEnv.roVerifyEnvPinnedPure`**
   (`roCheckPinEntryPure_*`, `roVerifyEnvPinnedPure_*` — directly coupled to C0 `WP` proofs).
3. **End-to-end `WP` & Codec Foundations**: `NON_GROUND_MASK` equivalence
   + `EnvPinned` accept/tamper theorems + `FrameCalc`/`WP` memory safety
   & strictly read-only non-mutation proofs (`Eq m_ro`)
   for ALL `14` `Hook/Codec` functions (`lk_ro_is_scalar` .. `lk_ro_sized_bytes_copy`) plus the
   `4` base `EnvPinned` read-only primitives (`lk_ro_name_hash`, `lk_ro_expr_data`,
   `lk_ro_expr_is_ground`, `lk_ro_extract_nat_lit`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open scoped LeanQbe.T.FC

public section

/-! ## 1. `LK_EXPR_NON_GROUND_MASK` Cache-Invariance Equivalence -/

theorem exprDataIsGround_iff (d : BitVec 64) :
    exprDataIsGround d = true ↔
      exprDataHasFVar d = false ∧
      exprDataHasExprMVar d = false ∧
      exprDataHasLevelMVar d = false ∧
      exprDataHasLevelParam d = false ∧
      exprDataLooseBVarRange d = 0 := by
  unfold exprDataIsGround lkNonGroundMask exprDataHasFVar exprDataHasExprMVar
    exprDataHasLevelMVar exprDataHasLevelParam exprDataLooseBVarRange
  have hmask : ∀ (i : Nat), i < 64 →
      (0xFFFFFF0000000000#64 : BitVec 64).getLsbD i = decide (40 ≤ i) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
      i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
      i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
      i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
      i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbit : ∀ (k : BitVec 64), k.toNat < 64 →
      ((((d >>> k) &&& 1#64) != 0#64) = false ↔ d.getLsbD k.toNat = false) := by
    intro k hk
    simp only [bne_eq_false_iff_eq]
    constructor
    · intro h
      have := congrArg (fun x => x.getLsbD 0) h
      simpa [BitVec.ushiftRight_eq'] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [BitVec.ushiftRight_eq', h]
      · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
          cases i with
          | zero => exact absurd rfl hi0
          | succ j => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
        simp [h1]
  have hbvr : (d >>> (44 : BitVec 64)).toNat = 0 ↔
      ∀ j, 44 ≤ j → j < 64 → d.getLsbD j = false := by
    constructor
    · intro h j hj1 hj2
      have hbv : d >>> (44 : BitVec 64) = 0#64 := BitVec.eq_of_toNat_eq h
      have := congrArg (fun x => x.getLsbD (j - 44)) hbv
      simpa [BitVec.ushiftRight_eq', show 44 + (j - 44) = j by omega] using this
    · intro hall
      have hbv : d >>> (44 : BitVec 64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
        have h44 : ((44 : BitVec 64).toNat) = 44 := rfl
        rw [h44]
        by_cases h44i : 44 + i < 64
        · exact hall (44 + i) (by omega) h44i
        · rw [BitVec.getLsbD_eq_getElem?_getD,
            BitVec.getElem?_eq_none (by omega : 64 ≤ 44 + i)]; rfl
      rw [hbv]; rfl
  simp only [beq_iff_eq]
  rw [hbit (40 : BitVec 64) (by decide), hbit (41 : BitVec 64) (by decide),
    hbit (42 : BitVec 64) (by decide), hbit (43 : BitVec 64) (by decide), hbvr]
  change (d &&& 0xFFFFFF0000000000#64 = 0#64) ↔
    d.getLsbD 40 = false ∧ d.getLsbD 41 = false ∧ d.getLsbD 42 = false ∧
    d.getLsbD 43 = false ∧ ∀ j, 44 ≤ j → j < 64 → d.getLsbD j = false
  constructor
  · intro h
    have hhi : ∀ j, 40 ≤ j → j < 64 → d.getLsbD j = false := by
      intro j hj1 hj2
      have := congrArg (fun x => x.getLsbD j) h
      simp [hmask j hj2, hj1] at this
      exact this
    exact ⟨hhi 40 (by omega) (by omega), hhi 41 (by omega) (by omega),
      hhi 42 (by omega) (by omega), hhi 43 (by omega) (by omega),
      fun j hj1 hj2 => hhi j (by omega) hj2⟩
  · rintro ⟨h40, h41, h42, h43, h44⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask i hi]
    by_cases h40le : 40 ≤ i
    · have : i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ 44 ≤ i := by omega
      rcases this with rfl | rfl | rfl | rfl | h
      · rw [h40]; rfl
      · rw [h41]; rfl
      · rw [h42]; rfl
      · rw [h43]; rfl
      · rw [h44 i h hi]; simp [h40le]
    · simp [h40le]

/-! ## 2. Live `SpecEnv` `EnvPinned` Accept & Tamper-Rejection Theorems -/

theorem roCheckPinEntryPure_fuelAcc_thm_ok (cv : RoConstVal) :
    roCheckPinEntryPure (.thmInfo cv) (.thmInfo cv) 0#32 = true := by
  simp [roCheckPinEntryPure]

theorem roCheckPinEntryPure_fuelAcc_stub_ok (cv : RoConstVal) :
    roCheckPinEntryPure (.axInfo cv 0#8) (.thmInfo cv) 0#32 = true := by
  simp [roCheckPinEntryPure]

theorem roCheckPinEntryPure_fuelAcc_rejects_unsafe (cv : RoConstVal) (u : BitVec 8)
    (hu : u ≠ 0#8) (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.axInfo cv u) exp 0#32 = false := by
  unfold roCheckPinEntryPure
  cases exp <;> simp only [beq_self_eq_true, ↓reduceIte]
  all_goals (split <;> first | rfl | simp_all)

theorem roCheckPinEntryPure_fuelAcc_rejects_type_tamper (gcv ecv : RoConstVal)
    (hne : gcv ≠ ecv) :
    roCheckPinEntryPure (.thmInfo gcv) (.thmInfo ecv) 0#32 = false ∧
    roCheckPinEntryPure (.axInfo gcv 0#8) (.thmInfo ecv) 0#32 = false := by
  simp [roCheckPinEntryPure, hne]

theorem roCheckPinEntryPure_defn_rejects_axiom_shadow (cv : RoConstVal) (u : BitVec 8)
    (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.axInfo cv u) exp 1#32 = false := by
  cases exp <;> rfl

theorem roCheckPinEntryPure_defn_rejects_value_tamper (cv : RoConstVal) (gv ev : RoExprVal)
    (hne : gv ≠ ev) (h : RoHintsVal) (all : List RoNameVal) :
    roCheckPinEntryPure (.defnInfo cv gv h 1#8 all) (.defnInfo cv ev h 1#8 all) 1#32 = false := by
  simp [roCheckPinEntryPure, hne]

theorem roCheckPinEntryPure_defn_rejects_hints_tamper (cv : RoConstVal) (v : RoExprVal)
    (gh eh : RoHintsVal) (hne : gh ≠ eh) (all : List RoNameVal) :
    roCheckPinEntryPure (.defnInfo cv v gh 1#8 all) (.defnInfo cv v eh 1#8 all) 1#32 = false := by
  simp [roCheckPinEntryPure, hne]

theorem roCheckPinEntryPure_defn_rejects_unsafe_or_partial (cv : RoConstVal) (v : RoExprVal)
    (h : RoHintsVal) (all : List RoNameVal) (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.defnInfo cv v h 0#8 all) exp 1#32 = false ∧
    roCheckPinEntryPure (.defnInfo cv v h 2#8 all) exp 1#32 = false := by
  cases exp <;> simp [roCheckPinEntryPure]

theorem roCheckPinEntryPure_induct_rejects_unsafe (cv : RoConstVal) (p i n : Nat)
    (all ct : List RoNameVal) (r rf u : BitVec 8) (hu : u ≠ 0#8) (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.inductInfo cv p i n all ct r u rf) exp 2#32 = false := by
  unfold roCheckPinEntryPure
  cases exp <;> simp only [show (2#32 == 0#32) = false by decide,
    show (2#32 == 1#32) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  all_goals (split <;> first | rfl | simp_all)

theorem roCheckPinEntryPure_ctor_rejects_unsafe (cv : RoConstVal) (ind : RoNameVal)
    (cidx p f : Nat) (u : BitVec 8) (hu : u ≠ 0#8) (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.ctorInfo cv ind cidx p f u) exp 3#32 = false := by
  unfold roCheckPinEntryPure
  cases exp <;> simp only [show (3#32 == 0#32) = false by decide,
    show (3#32 == 1#32) = false by decide, show (3#32 == 2#32) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  all_goals (split <;> first | rfl | simp_all)

theorem roCheckPinEntryPure_rec_rejects_unsafe (cv : RoConstVal) (all : List RoNameVal)
    (p i mo mi : Nat) (rs : List RoRecRuleVal) (k u : BitVec 8) (hu : u ≠ 0#8)
    (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.recInfo cv all p i mo mi rs k u) exp 4#32 = false := by
  unfold roCheckPinEntryPure
  cases exp <;> simp only [show (4#32 == 0#32) = false by decide,
    show (4#32 == 1#32) = false by decide, show (4#32 == 2#32) = false by decide,
    show (4#32 == 3#32) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  all_goals (split <;> first | rfl | simp_all)

theorem roEnvFindPure_local_override (env : RoEnvModel) (name : RoNameVal)
    (ci : RoConstInfoVal) (hloc : env.localMap name = some ci) :
    roEnvFindPure env name = some ci := by
  simp [roEnvFindPure, hloc]

theorem roEnvFindPure_unforced_thunk_fail_closed (env : RoEnvModel) (name : RoNameVal)
    (hloc : env.localMap name = none) (himp : env.importedLookup name = .unforcedThunk) :
    roEnvFindPure env name = none := by
  simp [roEnvFindPure, hloc, himp]

theorem roCheckPinEntryPure_quot_accepts (cv : RoConstVal) (qk : BitVec 8)
    (hqk : qk.toNat ≤ 3) :
    roCheckPinEntryPure (.quotInfo cv qk) (.quotInfo cv qk) 5#32 = true := by
  simp [roCheckPinEntryPure, hqk]

theorem roCheckPinEntryPure_quot_rejects_defn (cv : RoConstVal) (v : RoExprVal)
    (h : RoHintsVal) (saf : BitVec 8) (all : List RoNameVal) (exp : RoConstInfoVal) :
    roCheckPinEntryPure (.defnInfo cv v h saf all) exp 5#32 = false := by
  unfold roCheckPinEntryPure
  cases exp <;> simp [show (5#32 == 0#32) = false by decide,
    show (5#32 == 1#32) = false by decide, show (5#32 == 2#32) = false by decide,
    show (5#32 == 3#32) = false by decide, show (5#32 == 4#32) = false by decide]

theorem roCheckPinEntryPure_quot_rejects_kind_mismatch (cv : RoConstVal) (gqk eqk : BitVec 8)
    (hne : gqk ≠ eqk) :
    roCheckPinEntryPure (.quotInfo cv gqk) (.quotInfo cv eqk) 5#32 = false := by
  simp [roCheckPinEntryPure, hne]

theorem roVerifyEnvPinnedPure_rejects_empty (env : RoEnvModel) :
    roVerifyEnvPinnedPure env [] = false := rfl

theorem roVerifyEnvPinnedPure_rejects_unforced_thunk (env : RoEnvModel)
    (table : List RoPinSpec) (entry : RoPinSpec) (hmem : entry ∈ table)
    (hloc : env.localMap entry.name = none)
    (himp : env.importedLookup entry.name = .unforcedThunk) :
    roVerifyEnvPinnedPure env table = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  unfold roVerifyEnvPinnedPure at hall
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hall).2 entry hmem
  rw [roEnvFindPure_unforced_thunk_fail_closed env entry.name hloc himp] at h
  cases h

theorem roVerifyEnvPinnedPure_rejects_local_tamper (env : RoEnvModel)
    (table : List RoPinSpec) (entry : RoPinSpec) (badCi : RoConstInfoVal)
    (hmem : entry ∈ table) (hloc : env.localMap entry.name = some badCi)
    (hbad : roCheckPinEntryPure badCi entry.expected entry.kind = false) :
    roVerifyEnvPinnedPure env table = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  unfold roVerifyEnvPinnedPure at hall
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hall).2 entry hmem
  rw [roEnvFindPure_local_override env entry.name badCi hloc] at h
  dsimp only at h
  rw [hbad] at h
  cases h

theorem roVerifyEnvPinnedPure_rejects_missing (env : RoEnvModel)
    (table : List RoPinSpec) (entry : RoPinSpec) (hmem : entry ∈ table)
    (hloc : env.localMap entry.name = none)
    (himp : env.importedLookup entry.name = .missing) :
    roVerifyEnvPinnedPure env table = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  unfold roVerifyEnvPinnedPure at hall
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hall).2 entry hmem
  simp [roEnvFindPure, hloc, himp] at h

/-! ## 3. `FrameCalc` / `WP` Read-Only Non-Mutation & Safety Proofs (`XPost := False`) -/

private theorem bv64_and1_cases (o : BitVec 64) :
    (o &&& 1#64) = 0#64 ∨ (o &&& 1#64) = 1#64 := by
  have hm : (o &&& 1#64).toNat = o.toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod o.toNat 1
  have hlt : o.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : o.toNat % 2 = 0
  · left; exact BitVec.eq_of_toNat_eq (hm.trans h0)
  · right; exact BitVec.eq_of_toNat_eq (by rw [hm]; change _ = 1; omega)

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem mpz_top_addr_eq {mpSize : BitVec 32} (hpos : mpSize.sle 0#32 = false) :
    (mpSize - 1#32).signExtend 64 * 8#64 = (mpSize - 1#32).setWidth 64 <<< (3 : BitVec 64) := by
  have hgt : 0 < mpSize.toInt := by
    unfold BitVec.sle at hpos; simp at hpos; exact hpos
  have hlt : mpSize.toNat < 2 ^ 31 := by
    have hti := mpSize.toInt_eq_toNat_cond
    by_cases h : 2 * mpSize.toNat < 2 ^ 32
    · omega
    · simp [h] at hti; have := mpSize.isLt; omega
  have hge1 : 1 ≤ mpSize.toNat := by
    have hti := mpSize.toInt_eq_toNat_cond
    have h : 2 * mpSize.toNat < 2 ^ 32 := by omega
    simp [h] at hti; omega
  have hsub : (mpSize - 1#32).toNat = mpSize.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge1)]; rfl
  have hse : (mpSize - 1#32).signExtend 64 = (mpSize - 1#32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have hmsb : (mpSize - 1#32).msb = false := by
      rw [BitVec.msb_eq_decide, hsub]; simp; omega
    simp [hmsb, hsub]
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq, show (8#64 : BitVec 64).toNat = 8 from rfl]

theorem lk_ro_is_scalar_wp (Γ : Env) :
    ∀ xs m Q X, lkRoIsScalarSpec xs m Q X → Func.wp Γ lk_ro_is_scalar.body xs m Q X := by
  dsimp [lk_ro_is_scalar]; rintro ⟨o, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_ro_is_scalar_body; dsimp only [lkRoIsScalarSpec] at hQ
  rcases bv64_and1_cases o with h0 | h1
  · simp only [h0, show (0#64 == 1#64) = false by decide, Bool.false_eq_true, ↓reduceIte] at hQ
    sym => fsteps
  · simp only [h1, beq_self_eq_true, ↓reduceIte] at hQ
    sym => fsteps

theorem lk_ro_is_ptr_wp (Γ : Env) :
    ∀ xs m Q X, lkRoIsPtrSpec xs m Q X → Func.wp Γ lk_ro_is_ptr.body xs m Q X := by
  dsimp [lk_ro_is_ptr]; rintro ⟨o, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_ro_is_ptr_body; dsimp only [lkRoIsPtrSpec] at hQ
  by_cases ho0 : o = 0#64
  · subst ho0; simp at hQ; sym => fsteps
  · have hneB : (o != 0#64) = true := bne_iff_ne.mpr ho0
    rcases bv64_and1_cases o with h0 | h1
    · simp only [hneB, h0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hQ
      sym => fsteps
    · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] at hQ
      sym => fsteps

theorem lk_ro_obj_tag_wp (Γ : Env) :
    ∀ xs m Q X, lkRoObjTagSpec xs m Q X → Func.wp Γ lk_ro_obj_tag.body xs m Q X := by
  dsimp [lk_ro_obj_tag]; rintro ⟨o, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_obj_tag_body; dsimp only [lkRoObjTagSpec] at hSpec
  rcases hSpec with ⟨h1, hQ⟩ | ⟨h0, hQ⟩ | ⟨hdr, R, hne, heven, hm, hQ⟩
  · sym => fsteps
  · subst h0; sym => fsteps
  · unfold hdrTag at hQ
    sym => fsteps

theorem lk_ro_ctor_num_objs_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec) :
    ∀ xs m Q X, lkRoCtorNumObjsSpec xs m Q X → Func.wp Γ lk_ro_ctor_num_objs.body xs m Q X := by
  dsimp [lk_ro_ctor_num_objs]; rintro ⟨o, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_ctor_num_objs_body; dsimp only [lkRoCtorNumObjsSpec] at hSpec
  rcases hSpec with ⟨hbad, hQ⟩ | ⟨hdr, R, hne, heven, hm, hQ⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        rcases hbad with rfl | h1
        · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
        · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
  · unfold hdrNumObjs at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym => fsteps

theorem lk_ro_ctor_get_wp (Γ : Env) :
    ∀ xs m Q X, lkRoCtorGetSpec xs m Q X → Func.wp Γ lk_ro_ctor_get.body xs m Q X := by
  dsimp [lk_ro_ctor_get]; rintro ⟨o, i, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ro_ctor_get_body
  sym => fsteps

theorem lk_ro_ctor_get_u8_wp (Γ : Env) :
    ∀ xs m Q X, lkRoCtorGetU8Spec xs m Q X → Func.wp Γ lk_ro_ctor_get_u8.body xs m Q X := by
  dsimp [lk_ro_ctor_get_u8]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨b, R, hm, hQ⟩
  unfold Func.wp lk_ro_ctor_get_u8_body
  sym => fsteps

theorem lk_ro_ctor_get_u64_wp (Γ : Env) :
    ∀ xs m Q X, lkRoCtorGetU64Spec xs m Q X → Func.wp Γ lk_ro_ctor_get_u64.body xs m Q X := by
  dsimp [lk_ro_ctor_get_u64]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ro_ctor_get_u64_body
  sym => fsteps

theorem lk_ro_mpz_valid_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) :
    ∀ xs m Q X, lkRoMpzValidSpec xs m Q X → Func.wp Γ lk_ro_mpz_valid.body xs m Q X := by
  dsimp [lk_ro_mpz_valid]; rintro ⟨o, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_mpz_valid_body; dsimp only [lkRoMpzValidSpec] at hSpec
  rcases hSpec with ⟨hbad, hQ⟩ | ⟨hdr, R, hne, heven, hm, hnt, hQ⟩ |
    ⟨hdr, mpAlloc, mpSize, mpD, R, hne, heven, hm, htag, hfail, hQ⟩ |
    ⟨hdr, mpAlloc, mpSize, mpD, top, R, hne, heven, hm, htag, hszPos, hallGe, hdNe, hQ⟩ |
    ⟨m_ro, hdr, mpAlloc, mpSize, mpD, top, R, hne, heven, hm, hmpz, htopCell,
      htag, hszPos, hallGe, hdNe, hQ⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        rcases hbad with rfl | h1
        · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
        · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨hdr, R, hne, heven, hm, ?_⟩)
            sym => fsteps
  · unfold lkMpzCell at hm
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨hdr,
              (cell (t := i32) (o + 8#64) mpAlloc ⋆ cell (t := i32) (o + 12#64) mpSize ⋆
               cell64 (o + 16#64) mpD ⋆ R), hne, heven, by sep_ac hm, ?_⟩)
            rw [htag]
            rcases hfail with hle | hlt | hd0
            · sym => fsteps
            · by_cases hle : mpSize.sle 0#32 = true
              · sym => fsteps
              · have hle' : mpSize.sle 0#32 = false := Bool.eq_false_iff.mpr hle
                sym => fsteps
            · subst hd0
              by_cases hle : mpSize.sle 0#32 = true
              · sym => fsteps
              · have hle' : mpSize.sle 0#32 = false := Bool.eq_false_iff.mpr hle
                by_cases hlt : mpAlloc.slt mpSize = true
                · sym => fsteps
                · have hlt' : mpAlloc.slt mpSize = false := Bool.eq_false_iff.mpr hlt
                  sym => fsteps
  · unfold lkMpzCell at hm
    rw [← mpz_top_addr_eq hszPos] at hm
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨hdr,
              (cell (t := i32) (o + 8#64) mpAlloc ⋆ cell (t := i32) (o + 12#64) mpSize ⋆
               cell64 (o + 16#64) mpD ⋆
               cell64 (mpD + (mpSize - 1#32).signExtend 64 * 8#64) top ⋆ R),
              hne, heven, by sep_ac hm, ?_⟩)
            rw [htag]
            by_cases htop : top = 0#64
            · subst htop; simp at hQ; sym => fsteps
            · simp only [beq_false_of_ne htop, Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_obj_tag_ptr hTag hne heven (roMpz_hdr hmpz) hm ?_
            rw [htag]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_load_ro32 (roMpz_alloc hmpz) hm ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_load_ro32 (roMpz_size hmpz) hm ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_load_ro64 (roMpz_d hmpz) hm ?_
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have htop' : RoCell64 m_ro
                                (mpD + (mpSize - 1#32).signExtend 64 * 8#64) top := by
                              rw [mpz_top_addr_eq hszPos]; exact htopCell
                            refine wp_load_ro64 htop' hm ?_
                            by_cases htop : top = 0#64
                            · subst htop; simp at hQ; sym => fsteps
                            · simp only [beq_false_of_ne htop, Bool.false_eq_true, ↓reduceIte] at hQ
                              sym => fsteps

theorem lk_ro_nat_to_u64_wp (Γ : Env)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec) :
    ∀ xs m Q X, lkRoNatToU64Spec xs m Q X → Func.wp Γ lk_ro_nat_to_u64.body xs m Q X := by
  dsimp [lk_ro_nat_to_u64]; rintro ⟨o, outPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_nat_to_u64_body; dsimp only [lkRoNatToU64Spec] at hSpec
  rcases hSpec with ⟨old, R, h1, hm, hQ⟩ |
    ⟨hdr, mpAlloc, mpD, v, old, R, hne, heven, hm, htag, hall, hdne, hvne, hQ⟩ |
    ⟨m_ro, n, old, R, hnat, hm, hLt, hGe⟩
  · sym => fsteps; ftactic => sep_ac ‹_›
  · have hidx0 : mpD + ((1#32 - 1#32).setWidth 64 <<< (3 : BitVec 64)) = mpD := by simp
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hValid; dsimp only [vals, Arg.val, lkRoMpzValidSpec]
        refine .inr (.inr (.inr (.inl ⟨hdr, mpAlloc, 1#32, mpD, v, (cell64 outPtr old ⋆ R),
          hne, heven, by rw [hidx0]; sep_ac hm, htag, by decide, hall, hdne, ?_⟩)))
        simp only [beq_false_of_ne hvne, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : v.ule 0x7FFFFFFFFFFFFFFF#64 = true
        · simp only [hle, ↓reduceIte] at hQ
          unfold lkMpzCell at hm
          sym => fsteps
        · have hle' : v.ule 0x7FFFFFFFFFFFFFFF#64 = false := Bool.eq_false_iff.mpr hle
          simp only [hle', Bool.false_eq_true, ↓reduceIte] at hQ
          unfold lkMpzCell at hm hQ
          sym =>
            fsteps
            ftactic =>
              clear hm
              sep_ac ‹_›
  · have hmRo : (Eq m_ro ⋆ (cell64 outPtr old ⋆ R)) m := by sep_ac hm
    rcases hnat with ⟨h1, rfl⟩ |
      ⟨hdr, mpAlloc, mpSize, mpD, limbs, hne, hev, htag, hszPos, hall, hdne, hlen, _, hlast,
        hsmall, hmpz, harr, rfl⟩
    · have hlt64 : (o >>> (1 : BitVec 64)).toNat < u64Mod := (o >>> (1 : BitVec 64)).isLt
      have hbv : BitVec.ofNat 64 (o >>> (1 : BitVec 64)).toNat = o >>> (1 : BitVec 64) :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
      have hQ' := hLt hlt64
      rw [hbv] at hQ'
      sym =>
        fsteps
        ftactic =>
          exact hQ' _ (by clear hm hmRo; sep_ac ‹_›)
    · obtain ⟨hge1, _, _, _⟩ := mpz_size_pos_props hszPos
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_ro_mpz_valid_roNat hValid hne hev htag hszPos hall hdne hlen hlast
            hmpz harr hmRo ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_load_ro32 (roMpz_size hmpz) hmRo ?_
              by_cases hs1 : mpSize = 1#32
              · subst hs1
                have hl1 : limbs.length = 1 := hlen
                rcases limbs with _ | ⟨v, _ | _⟩
                · simp at hl1
                · have hvSmall := hsmall rfl
                  simp only [List.getElem?_cons_zero, Option.getD_some] at hvSmall
                  have hvCell : RoCell64 m_ro (mpD + 0#64 * 8#64) v := by
                    simpa using roArray64_cell64 harr (i := 0) (by simp)
                  have hvEq : limbsVal [v] = v.toNat := by simp
                  have hlt64 : limbsVal [v] < u64Mod := by rw [hvEq]; exact v.isLt
                  have hbv : BitVec.ofNat 64 (limbsVal [v]) = v := by
                    rw [hvEq]
                    exact BitVec.eq_of_toNat_eq
                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt])
                  have hQ' := hLt hlt64
                  rw [hbv] at hQ'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_load_ro64 (roMpz_d hmpz) hmRo ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_load_ro64 hvCell hmRo ?_
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ' _ (by clear hm hmRo; sep_ac ‹_›)
                · simp at hl1
              · have hsNe1 : mpSize.toNat ≠ 1 := fun h => hs1 (BitVec.eq_of_toNat_eq h)
                have hlGe2 : 2 ≤ limbs.length := by omega
                have hgePow := limbsVal_ge_of_last_ne_zero (xs := limbs)
                  (by intro he; rw [he] at hlGe2; simp at hlGe2) hlast
                have hpow64 : u64Mod ≤ 2 ^ (64 * (limbs.length - 1)) := by
                  unfold u64Mod
                  exact Nat.pow_le_pow_right (by decide : 0 < 2)
                    (show 64 ≤ 64 * (limbs.length - 1) by omega)
                have hQ' := hGe (Nat.le_trans hpow64 hgePow)
                sym =>
                  fsteps
                  ftactic => exact hQ'

theorem lk_ro_name_hash_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hGet64 : Γ.Has "lk_ro_ctor_get_u64" lkRoCtorGetU64Spec) :
    ∀ xs m Q X, lkRoNameHashSpec xs m Q X → Func.wp Γ lk_ro_name_hash.body xs m Q X := by
  dsimp [lk_ro_name_hash]; rintro ⟨n, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_name_hash_body; dsimp only [lkRoNameHashSpec] at hSpec
  rcases hSpec with ⟨rfl, hQ⟩ | ⟨hne1, hbad, hQ⟩ | ⟨h, R, hne0, heven, hm, hQ⟩
  · sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        rcases hbad with rfl | h1
        · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
        · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
  · have hne1 : n ≠ 1#64 := fun heq => by subst heq; exact absurd heven (by decide)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne0, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet64; dsimp only [vals, Arg.val, lkRoCtorGetU64Spec]
            have haddr : n + 8#64 + (16#32 : BitVec 32).setWidth 64 = n + 24#64 := by
              rw [BitVec.add_assoc]; rfl
            exact ⟨h, R, haddr.symm ▸ hm, by sym => fsteps⟩

theorem lk_ro_expr_data_wp (Γ : Env)
    (hNum : Γ.Has "lk_ro_ctor_num_objs" lkRoCtorNumObjsSpec) :
    ∀ xs m Q X, lkRoExprDataSpec xs m Q X → Func.wp Γ lk_ro_expr_data.body xs m Q X := by
  dsimp [lk_ro_expr_data]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, d, R, hne, heven, hm, hQ⟩
  unfold Func.wp lk_ro_expr_data_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNum; dsimp only [vals, Arg.val, lkRoCtorNumObjsSpec]
      refine .inr ⟨hdr,
        (cell64 (o + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) d ⋆ R),
        hne, heven, by sep_ac hm, ?_⟩
      sym => fsteps

theorem lk_ro_expr_is_ground_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec) :
    ∀ xs m Q X, lkRoExprIsGroundSpec xs m Q X → Func.wp Γ lk_ro_expr_is_ground.body xs m Q X := by
  dsimp [lk_ro_expr_is_ground]; rintro ⟨o, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_expr_is_ground_body; dsimp only [lkRoExprIsGroundSpec] at hSpec
  rcases hSpec with ⟨hbad, hQ⟩ | ⟨hdr, R, hne, heven, hm, hgt, hQ⟩ |
    ⟨hdr, d, R, hne, heven, hm, hle, hQ⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        rcases hbad with rfl | h1
        · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
        · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨hdr, R, hne, heven, hm, ?_⟩)
            sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨hdr,
              (cell64 (o + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) d ⋆ R),
              hne, heven, by sep_ac hm, ?_⟩)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val, lkRoExprDataSpec]
                refine ⟨hdr, d, R, hne, heven, hm, ?_⟩
                unfold exprDataIsGround lkNonGroundMask at hQ
                by_cases hg : (d &&& 0xFFFFFF0000000000#64) = 0#64
                · simp only [hg, beq_self_eq_true, ↓reduceIte] at hQ
                  sym => fsteps
                · simp only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte] at hQ
                  sym => fsteps

theorem lk_ro_extract_nat_lit_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkRoExtractNatLitSpec xs m Q X → Func.wp Γ lk_ro_extract_nat_lit.body xs m Q X := by
  dsimp [lk_ro_extract_nat_lit]; rintro ⟨e, outPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_extract_nat_lit_body; dsimp only [lkRoExtractNatLitSpec] at hSpec
  rcases hSpec with ⟨hbad, hQ⟩ | ⟨hdr, R, hne, heven, hm, hnt, hQ⟩ |
    ⟨eHdr, lit, R, hene, heev, hlbad, hm, heTag, hQ⟩ |
    ⟨eHdr, lit, lHdr, R, hene, heev, hlne, hlev, hm, heTag, hlnt, hQ⟩ |
    ⟨eHdr, lit, lHdr, natObj, old, R, hene, heev, hlne, hlev, hm, heTag, hlTag, hQ⟩ |
    ⟨m_ro, eHdr, lit, R, hene, heev, hlbad, hcE, hcL, heTag, hm, hQ⟩ |
    ⟨m_ro, eHdr, lit, lHdr, R, hene, heev, hlne, hlev, hcE, hcL, hcLH, heTag, hlnt, hm, hQ⟩ |
    ⟨m_ro, eHdr, lit, lHdr, natObj, old, R, hene, heev, hlne, hlev, hcE, hcL, hcLH, hcLN,
      heTag, hlTag, hm, hQ⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        rcases hbad with rfl | h1
        · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
        · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hne, heven, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨hdr, R, hne, heven, hm, ?_⟩)
            sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨eHdr, (cell64 (e + 8#64) lit ⋆ R), hene, heev, by sep_ac hm, ?_⟩)
            rw [heTag]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkRoCtorGetSpec]
                have h0e : e + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
                    e + 8#64 := by simp
                refine ⟨lit, (cell64 e eHdr ⋆ R), h0e.symm ▸ (by sep_ac hm), ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
                    rcases hlbad with rfl | h1
                    · simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      sym => fsteps
                    · simp only [h1, show (1#64 == 0#64) = false by decide, Bool.and_false,
                        Bool.false_eq_true, ↓reduceIte]
                      sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨eHdr, (cell64 (e + 8#64) lit ⋆ cell64 lit lHdr ⋆ R),
              hene, heev, by sep_ac hm, ?_⟩)
            rw [heTag]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkRoCtorGetSpec]
                have h0e : e + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
                    e + 8#64 := by simp
                refine ⟨lit, (cell64 e eHdr ⋆ cell64 lit lHdr ⋆ R), h0e.symm ▸ (by sep_ac hm), ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
                    simp only [bne_iff_ne.mpr hlne, hlev, beq_self_eq_true,
                      Bool.and_self, ↓reduceIte]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hTag
                        dsimp only [vals, Arg.val, lkRoObjTagSpec]
                        refine .inr (.inr ⟨lHdr,
                          (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆ R),
                          hlne, hlev, by sep_ac hm, ?_⟩)
                        sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
        simp only [bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkRoObjTagSpec]
            refine .inr (.inr ⟨eHdr,
              (cell64 (e + 8#64) lit ⋆ cell64 lit lHdr ⋆ cell64 (lit + 8#64) natObj ⋆
               cell64 outPtr old ⋆ R), hene, heev, by sep_ac hm, ?_⟩)
            rw [heTag]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkRoCtorGetSpec]
                have h0e : e + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
                    e + 8#64 := by simp
                refine ⟨lit,
                  (cell64 e eHdr ⋆ cell64 lit lHdr ⋆ cell64 (lit + 8#64) natObj ⋆
                   cell64 outPtr old ⋆ R), h0e.symm ▸ (by sep_ac hm), ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hIsPtr; dsimp only [vals, Arg.val, lkRoIsPtrSpec]
                    simp only [bne_iff_ne.mpr hlne, hlev, beq_self_eq_true,
                      Bool.and_self, ↓reduceIte]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hTag
                        dsimp only [vals, Arg.val, lkRoObjTagSpec]
                        refine .inr (.inr ⟨lHdr,
                          (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆ cell64 (lit + 8#64) natObj ⋆
                           cell64 outPtr old ⋆ R), hlne, hlev, by sep_ac hm, ?_⟩)
                        rw [hlTag]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkRoCtorGetSpec]
                            have h0l : lit + 8#64 +
                                ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
                                lit + 8#64 := by simp
                            refine ⟨natObj,
                              (cell64 e eHdr ⋆ cell64 (e + 8#64) lit ⋆ cell64 lit lHdr ⋆
                               cell64 outPtr old ⋆ R), h0l.symm ▸ (by sep_ac hm), ?_⟩
                            sym =>
                              fsteps
                              ftactic =>
                                clear hm
                                sep_ac ‹_›
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_ro_is_ptr hIsPtr ?_
        simp only [Arg.val, bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_obj_tag_ptr hTag hene heev hcE hm ?_
            rw [heTag]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_ctor_get hGet (by simpa using hcL) hm ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_is_ptr hIsPtr ?_
                    rcases hlbad with rfl | h1
                    · simp only [Arg.val, bne_self_eq_false, Bool.false_and,
                        Bool.false_eq_true, ↓reduceIte]
                      sym => fsteps
                    · simp only [Arg.val, h1, show (1#64 == 0#64) = false by decide,
                        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_ro_is_ptr hIsPtr ?_
        simp only [Arg.val, bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_obj_tag_ptr hTag hene heev hcE hm ?_
            rw [heTag]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_ctor_get hGet (by simpa using hcL) hm ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_is_ptr hIsPtr ?_
                    simp only [Arg.val, bne_iff_ne.mpr hlne, hlev, beq_self_eq_true,
                      Bool.and_self, ↓reduceIte]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_ro_obj_tag_ptr hTag hlne hlev hcLH hm ?_
                        sym => fsteps
  · have hmRo : (Eq m_ro ⋆ (cell64 outPtr old ⋆ R)) m := by sep_ac hm
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_ro_is_ptr hIsPtr ?_
        simp only [Arg.val, bne_iff_ne.mpr hene, heev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_obj_tag_ptr hTag hene heev hcE hmRo ?_
            rw [heTag]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_ctor_get hGet (by simpa using hcL) hmRo ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_is_ptr hIsPtr ?_
                    simp only [Arg.val, bne_iff_ne.mpr hlne, hlev, beq_self_eq_true,
                      Bool.and_self, ↓reduceIte]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_ro_obj_tag_ptr hTag hlne hlev hcLH hmRo ?_
                        rw [hlTag]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_ro_ctor_get hGet (by simpa using hcLN) hmRo ?_
                            sym =>
                              fsteps
                              ftactic =>
                                rename_i hmOut
                                sep_ac hmOut

/-! ### Remaining `5` Read-Only `Codec` WP Proofs (`nat_eq`, `string_eq`, `top_sentinel_rem`,
`sized_bytes_len`, `sized_bytes_copy`) -/

private theorem bv64_shr1_ne_of_ne_odd {a b : BitVec 64}
    (ha : (a &&& 1#64) = 1#64) (hb : (b &&& 1#64) = 1#64) (hne : a ≠ b) :
    (a >>> (1 : BitVec 64)).toNat ≠ (b >>> (1 : BitVec 64)).toNat := by
  intro heq
  apply hne
  apply BitVec.eq_of_toNat_eq
  have hma : a.toNat % 2 = 1 := by
    have h := congrArg BitVec.toNat ha
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  have hmb : b.toNat % 2 = 1 := by
    have h := congrArg BitVec.toNat hb
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight] at heq
  change a.toNat >>> 1 = b.toNat >>> 1 at heq
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at heq
  omega

theorem lk_ro_nat_eq_wp (Γ : Env)
    (hIsScalar : Γ.Has "lk_ro_is_scalar" lkRoIsScalarSpec)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec) :
    ∀ xs m Q X, lkRoNatEqSpec xs m Q X → Func.wp Γ lk_ro_nat_eq.body xs m Q X := by
  dsimp [lk_ro_nat_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨m_ro, na, nb, R, ha, hb, hm, hQ⟩
  unfold Func.wp lk_ro_nat_eq_body
  by_cases hab : a = b
  · subst hab
    have hEq : na = nb := roNat_det ha hb
    subst hEq
    simp only [beq_self_eq_true, ↓reduceIte] at hQ
    rcases ha with ⟨h1, _⟩ |
      ⟨hdr, mpAlloc, mpSize, mpD, limbs, hne, hev, htag, hszPos, hall, hdne, hlen, _, hlast,
        _, hmpz, harr, _⟩
    · sym => fsteps
    · sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_ro_mpz_valid_roNat hValid hne hev htag hszPos hall hdne hlen hlast
            hmpz harr hm ?_
          sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_ro_is_scalar hIsScalar
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_scalar hIsScalar
            rcases ha with ⟨ha1, rfl⟩ |
              ⟨hdra, alloca, sza, da, la, hnea, heva, htaga, hszaPos, halla, hdnea, hlena, _,
                hlasta, hsmalla, hmpza, harra, rfl⟩
            · simp only [Arg.val, ha1, beq_self_eq_true, ↓reduceIte]
              have hneNat : (a >>> (1 : BitVec 64)).toNat ≠ nb := by
                by_cases hb1 : (b &&& 1#64) = 1#64
                · rcases hb with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hevb, _⟩
                  · exact bv64_shr1_ne_of_ne_odd ha1 hb1 hab
                  · rw [hb1] at hevb; cases hevb
                · have hevb : (b &&& 1#64) = 0#64 := (bv64_and1_cases b).resolve_right hb1
                  have hlt := roNat_scalar_lt (m_ro := m_ro)
                    (show RoNat m_ro a (a >>> (1 : BitVec 64)).toNat from .inl ⟨ha1, rfl⟩) ha1
                  have hge := roNat_mpz_ge hb hevb
                  omega
              simp only [beq_false_of_ne hneNat, Bool.false_eq_true, ↓reduceIte] at hQ
              rcases bv64_and1_cases b with hb0 | hb1
              · simp only [hb0, show (0#64 == 1#64) = false by decide, Bool.false_eq_true,
                  ↓reduceIte]
                sym => fsteps
              · simp only [hb1, beq_self_eq_true, ↓reduceIte]; sym => fsteps
            · simp only [Arg.val, heva, show (0#64 == 1#64) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              rcases hb with ⟨hb1, rfl⟩ |
                ⟨hdrb, allocb, szb, db, lb, hneb, hevb, htagb, hszbPos, hallb, hdneb, hlenb, _,
                  hlastb, hsmallb, hmpzb, harrb, rfl⟩
              · simp only [hb1, beq_self_eq_true, ↓reduceIte]
                have hge := roNat_mpz_ge
                  (.inr ⟨hdra, alloca, sza, da, la, hnea, heva, htaga, hszaPos, halla, hdnea,
                    hlena, by omega, hlasta, hsmalla, hmpza, harra, rfl⟩) heva
                have hlt := roNat_scalar_lt (m_ro := m_ro)
                  (show RoNat m_ro b (b >>> (1 : BitVec 64)).toNat from .inl ⟨hb1, rfl⟩) hb1
                have hneNat : limbsVal la ≠ (b >>> (1 : BitVec 64)).toNat := by omega
                simp only [beq_false_of_ne hneNat, Bool.false_eq_true, ↓reduceIte] at hQ
                sym => fsteps
              · simp only [hevb, show (0#64 == 1#64) = false by decide,
                  Bool.false_eq_true, ↓reduceIte]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_mpz_valid_roNat hValid hnea heva htaga hszaPos halla hdnea
                      hlena hlasta hmpza harra hm ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_ro_mpz_valid_roNat hValid hneb hevb htagb hszbPos hallb hdneb
                          hlenb hlastb hmpzb harrb hm ?_
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_load_ro32 (roMpz_size hmpza) hm ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_load_ro32 (roMpz_size hmpzb) hm ?_
                                by_cases hszEq : sza = szb
                                · subst hszEq
                                  obtain ⟨_, _, hse, _⟩ := mpz_size_pos_props hszaPos
                                  have hlenEq : la.length = lb.length := by omega
                                  have hnToNat : (sza.signExtend 64).toNat = la.length := by
                                    rw [hse, BitVec.toNat_setWidth,
                                      Nat.mod_eq_of_lt (Nat.lt_trans sza.isLt (by decide))]; omega
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_load_ro32 (roMpz_size hmpza) hm ?_
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          let Inv : Tup Val [i64] → Mem 64 → Prop :=
                                            fun (i, ()) m' =>
                                            i.toNat ≤ la.length ∧
                                            (∀ k, k < i.toNat → la[k]? = lb[k]?) ∧ m' = m
                                          refine wp_loop_inv Inv
                                            (fun (i, ()) _ => la.length - i.toNat)
                                            (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
                                          · exact hJ (0#64, ()) m
                                              ⟨Nat.zero_le _, fun _ hk => absurd hk (by simp), rfl⟩
                                          · rcases hInv with ⟨hiLe, hpref, rfl⟩
                                            by_cases hiLt : i.toNat < la.length
                                            · have hult : i.ult (sza.signExtend 64) = true := by
                                                unfold BitVec.ult; simp [hnToNat, hiLt]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine wp_load_ro64 (roMpz_d hmpza) hm ?_
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      have hia : RoCell64 m_ro (da + i * 8#64)
                                                          (la[i.toNat]'hiLt) := by
                                                        have hmul : i * 8#64 =
                                                            BitVec.ofNat 64 (i.toNat * 8) := by
                                                          apply BitVec.eq_of_toNat_eq
                                                          rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
                                                          rfl
                                                        rw [hmul]; exact roArray64_cell64 harra hiLt
                                                      refine wp_load_ro64 hia hm ?_
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine wp_load_ro64 (roMpz_d hmpzb) hm ?_
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              have hiLtB : i.toNat < lb.length := by
                                                                omega
                                                              have hib : RoCell64 m_ro
                                                                  (db + i * 8#64)
                                                                  (lb[i.toNat]'hiLtB) := by
                                                                have hmul : i * 8#64 =
                                                                    BitVec.ofNat 64
                                                                      (i.toNat * 8) := by
                                                                  apply BitVec.eq_of_toNat_eq
                                                                  rw [BitVec.toNat_mul,
                                                                    BitVec.toNat_ofNat]
                                                                  rfl
                                                                rw [hmul]
                                                                exact roArray64_cell64 harrb hiLtB
                                                              refine wp_load_ro64 hib hm ?_
                                                              by_cases helem :
                                                                  la[i.toNat]'hiLt =
                                                                    lb[i.toNat]'hiLtB
                                                              · sym =>
                                                                  fsteps_nogrp
                                                                  · tactic => bv_omega
                                                                  · tactic =>
                                                                      have hnext : (i + 1).toNat =
                                                                          i.toNat + 1 := by bv_omega
                                                                      refine ⟨by omega, ?_, rfl⟩
                                                                      intro k hk
                                                                      by_cases hki : k = i.toNat
                                                                      · subst hki
                                                                        simp [
                                                                          List.getElem?_eq_getElem
                                                                            hiLt,
                                                                          List.getElem?_eq_getElem
                                                                            hiLtB,
                                                                          helem]
                                                                      · exact hpref k (by omega)
                                                              · have hneL :
                                                                    limbsVal la ≠ limbsVal lb := by
                                                                  intro heq
                                                                  have hll :=
                                                                    limbsVal_inj hlasta hlastb heq
                                                                  subst hll; exact helem rfl
                                                                simp only [beq_false_of_ne hneL,
                                                                  Bool.false_eq_true,
                                                                  ↓reduceIte] at hQ
                                                                sym => fsteps
                                            · have hult : i.ult (sza.signExtend 64) = false := by
                                                unfold BitVec.ult; simp [hnToNat, hiLt]
                                              have hEqL : la = lb := by
                                                apply List.ext_getElem hlenEq
                                                intro k hka hkb
                                                have h := hpref k (by omega)
                                                rw [List.getElem?_eq_getElem hka,
                                                  List.getElem?_eq_getElem hkb] at h
                                                exact Option.some.inj h
                                              subst hEqL
                                              simp only [beq_self_eq_true, ↓reduceIte] at hQ
                                              sym => fsteps
                                · have hneL : limbsVal la ≠ limbsVal lb := by
                                    intro heq
                                    have hll := limbsVal_inj hlasta hlastb heq
                                    have hlenE := congrArg List.length hll
                                    exact hszEq (BitVec.eq_of_toNat_eq (by omega))
                                  simp only [beq_false_of_ne hneL, Bool.false_eq_true,
                                    ↓reduceIte] at hQ
                                  sym => fsteps

theorem lk_ro_string_eq_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) :
    ∀ xs m Q X, lkRoStringEqSpec xs m Q X → Func.wp Γ lk_ro_string_eq.body xs m Q X := by
  dsimp [lk_ro_string_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨m_ro, bsa, bsb, R, ha, hb, hm, hQ⟩
  unfold Func.wp lk_ro_string_eq_body
  obtain ⟨hdra, hnea, heva, htaga, hlta, hca, hsza, hba⟩ := ha
  obtain ⟨hdrb, hneb, hevb, htagb, hltb, hcb, hszb, hbb⟩ := hb
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true,
            Bool.and_self, ↓reduceIte]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_ro_obj_tag_ptr hTag hnea heva hca hm ?_
              rw [htaga]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcb hm ?_
                  rw [htagb]
                  by_cases hab : a = b
                  · subst hab
                    have hEq : bsa = bsb :=
                      roString_det ⟨hdra, hnea, heva, htaga, hlta, hca, hsza, hba⟩
                        ⟨hdrb, hneb, hevb, htagb, hltb, hcb, hszb, hbb⟩
                    subst hEq
                    simp only [beq_self_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_load_ro64 hsza hm ?_
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_load_ro64 hszb hm ?_
                            by_cases hlenEq : bsa.length = bsb.length
                            · have hbvEq :
                                BitVec.ofNat 64 bsa.length = BitVec.ofNat 64 bsb.length :=
                                congrArg (BitVec.ofNat 64) hlenEq
                              rw [hbvEq]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_load_ro64 (hbvEq ▸ hsza) hm ?_
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
                                        i.toNat ≤ bsb.length ∧
                                        (∀ k, k < i.toNat → bsa[k]? = bsb[k]?) ∧ m' = m
                                      refine wp_loop_inv Inv (fun (i, ()) _ => bsb.length - i.toNat)
                                        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
                                      · exact hJ (0#64, ()) m
                                          ⟨Nat.zero_le _, fun _ hk => absurd hk (by simp), rfl⟩
                                      · rcases hInv with ⟨hiLe, hpref, rfl⟩
                                        have hmodLen : (BitVec.ofNat 64 bsb.length).toNat =
                                            bsb.length := by
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltb]
                                        by_cases hiLt : i.toNat < bsb.length
                                        · have hult :
                                            i.ult (BitVec.ofNat 64 bsb.length) = true := by
                                            unfold BitVec.ult; simp [hmodLen, hiLt]
                                          have hiLtA : i.toNat < bsa.length := by omega
                                          have hcaI : RoCell8 m_ro (a + 32#64 + i)
                                              (bsa[i.toNat]'hiLtA).toBitVec := by
                                            have hiBv : a + 32#64 + i =
                                                a + 32#64 + BitVec.ofNat 64 i.toNat := by
                                              congr 1
                                              exact (BitVec.eq_of_toNat_eq
                                                (by rw [BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt i.isLt])).symm
                                            rw [hiBv]
                                            exact roBytes_cell8 hba hiLtA (Nat.le_of_lt hlta)
                                          have hcbI : RoCell8 m_ro (b + 32#64 + i)
                                              (bsb[i.toNat]'hiLt).toBitVec := by
                                            have hiBv : b + 32#64 + i =
                                                b + 32#64 + BitVec.ofNat 64 i.toNat := by
                                              congr 1
                                              exact (BitVec.eq_of_toNat_eq
                                                (by rw [BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt i.isLt])).symm
                                            rw [hiBv]
                                            exact roBytes_cell8 hbb hiLt (Nat.le_of_lt hltb)
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_load_ro8 hcaI hm ?_
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine wp_load_ro8 hcbI hm ?_
                                                  by_cases heqB :
                                                      (bsa[i.toNat]'hiLtA).toBitVec =
                                                        (bsb[i.toNat]'hiLt).toBitVec
                                                  · have heqU :
                                                        bsa[i.toNat]'hiLtA = bsb[i.toNat]'hiLt := by
                                                      apply UInt8.eq_of_toBitVec_eq heqB
                                                    sym =>
                                                      fsteps_nogrp
                                                      · tactic => bv_omega
                                                      · tactic =>
                                                          have hnext : (i + 1).toNat =
                                                              i.toNat + 1 := by bv_omega
                                                          refine ⟨by omega, ?_, rfl⟩
                                                          intro k hk
                                                          by_cases hki : k = i.toNat
                                                          · subst hki
                                                            simp [List.getElem?_eq_getElem hiLtA,
                                                              List.getElem?_eq_getElem hiLt, heqU]
                                                          · exact hpref k (by omega)
                                                  · have hneS : bsa ≠ bsb := by
                                                      intro he; subst he; exact heqB rfl
                                                    simp only [beq_false_of_ne hneS,
                                                      Bool.false_eq_true, ↓reduceIte] at hQ
                                                    sym => fsteps
                                        · have hult :
                                            i.ult (BitVec.ofNat 64 bsb.length) = false := by
                                            unfold BitVec.ult; simp [hmodLen, hiLt]
                                          have hEqS : bsa = bsb := by
                                            apply List.ext_getElem hlenEq
                                            intro k hka hkb
                                            have h := hpref k (by omega)
                                            rw [List.getElem?_eq_getElem hka,
                                              List.getElem?_eq_getElem hkb] at h
                                            exact Option.some.inj h
                                          subst hEqS
                                          simp only [beq_self_eq_true, ↓reduceIte] at hQ
                                          sym => fsteps
                            · have hbvNe :
                                  BitVec.ofNat 64 bsa.length ≠ BitVec.ofNat 64 bsb.length := by
                                intro heq
                                have ht := congrArg BitVec.toNat heq
                                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlta,
                                  Nat.mod_eq_of_lt hltb] at ht
                                exact hlenEq ht
                              have hneS : bsa ≠ bsb := fun h => hlenEq (congrArg List.length h)
                              simp only [beq_false_of_ne hneS, Bool.false_eq_true, ↓reduceIte] at hQ
                              sym => fsteps

theorem lk_ro_top_sentinel_rem_wp (Γ : Env) :
    ∀ xs m Q X, lkRoTopSentinelRemSpec xs m Q X →
      Func.wp Γ lk_ro_top_sentinel_rem.body xs m Q X := by
  dsimp [lk_ro_top_sentinel_rem]; rintro ⟨top, outPtr, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ro_top_sentinel_rem_body
  by_cases htop0 : top = 0#64
  · subst htop0
    simp only [topSentinelRem?, beq_self_eq_true, ↓reduceIte] at hQ
    sym => fsteps
  · have hremEq : topSentinelRem? top = topSentinelRemAux top 7 := by
      unfold topSentinelRem?
      simp only [beq_false_of_ne htop0, Bool.false_eq_true, ↓reduceIte]
    rw [hremEq] at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        let Inv : Tup Val [i64] → Mem 64 → Prop := fun (rem, ()) m' =>
          rem.toNat ≤ 7 ∧ topSentinelRemAux top 7 = topSentinelRemAux top rem.toNat ∧ m' = m
        refine wp_loop_inv Inv (fun (rem, ()) _ => rem.toNat)
          (fun J hJ => ?_) (fun J (rem, ()) m' hInv ih => ?_)
        · exact hJ (7#64, ()) m ⟨by decide, rfl, rfl⟩
        · rcases hInv with ⟨hremLe, hauxEq, rfl⟩
          by_cases hremPos : 0 < rem.toNat
          · have hgt : (0#64 : BitVec 64).ult rem = true := by unfold BitVec.ult; simp [hremPos]
            let k := rem.toNat - 1
            have hkSucc : rem.toNat = k + 1 := by omega
            have hshEq : ((rem <<< (3 : BitVec 64)).toNat % 64) = (k + 1) * 8 := by
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq, hkSucc]
              rw [Nat.mod_eq_of_lt (by omega : (k + 1) * 8 < 2 ^ 64)]
              exact Nat.mod_eq_of_lt (by omega)
            have hhiEq : top >>> ((rem <<< (3 : BitVec 64)).toNat % 64) =
                top >>> (BitVec.ofNat 64 ((k + 1) * 8)) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
                BitVec.toNat_ofNat, hshEq, Nat.mod_eq_of_lt (by omega : (k + 1) * 8 < 2 ^ 64)]
            have hstep : topSentinelRemAux top (k + 1) =
                let hi := top >>> (BitVec.ofNat 64 ((k + 1) * 8))
                if hi != 0#64 then (if hi == 1#64 then some (k + 1) else none)
                else topSentinelRemAux top k := rfl
            rw [hkSucc, hstep] at hauxEq
            dsimp only at hauxEq
            by_cases hhi0 : top >>> (BitVec.ofNat 64 ((k + 1) * 8)) = 0#64
            · have hhi0' : top >>> ((rem <<< (3 : BitVec 64)).toNat % 64) = 0#64 := hhiEq.trans hhi0
              have haux' : topSentinelRemAux top 7 = topSentinelRemAux top k := by
                simpa [hhi0] using hauxEq
              have hsub : (rem - 1).toNat = k := by bv_omega
              sym =>
                fsteps_nogrp
                · tactic => bv_omega
                · tactic => exact ⟨by omega, by rwa [hsub], rfl⟩
            · have hhiNe : (top >>> (BitVec.ofNat 64 ((k + 1) * 8)) != 0#64) = true :=
                bne_iff_ne.mpr hhi0
              have hhiNe' : top >>> ((rem <<< (3 : BitVec 64)).toNat % 64) ≠ 0#64 :=
                fun h => hhi0 (hhiEq.symm.trans h)
              by_cases hhi1 : top >>> (BitVec.ofNat 64 ((k + 1) * 8)) = 1#64
              · have hhi1' : top >>> ((rem <<< (3 : BitVec 64)).toNat % 64) = 1#64 :=
                  hhiEq.trans hhi1
                have hres : topSentinelRemAux top 7 = some (k + 1) := by
                  simpa [hhiNe, hhi1] using hauxEq
                rw [hres] at hQ; dsimp only at hQ
                have hremBv : BitVec.ofNat 64 (k + 1) = rem := by
                  rw [← hkSucc]; exact BitVec.eq_of_toNat_eq (by simp)
                rw [hremBv] at hQ
                sym =>
                  fsteps
                  ftactic =>
                    rename_i hmOut
                    exact hmOut
              · have hhiNe1' : top >>> ((rem <<< (3 : BitVec 64)).toNat % 64) ≠ 1#64 :=
                  fun h => hhi1 (hhiEq.symm.trans h)
                have hres : topSentinelRemAux top 7 = none := by
                  rw [hhiNe, beq_false_of_ne hhi1] at hauxEq; simpa using hauxEq
                rw [hres] at hQ; dsimp only at hQ
                sym => fsteps
          · have hrem0 : rem = 0#64 := BitVec.eq_of_toNat_eq (by change rem.toNat = 0; omega)
            subst hrem0
            have haux0 : topSentinelRemAux top 7 = (if top == 1#64 then some 0 else none) :=
              hauxEq
            rw [haux0] at hQ
            by_cases htop1 : top = 1#64
            · subst htop1
              simp only [beq_self_eq_true, ↓reduceIte] at hQ
              sym =>
                fsteps
                ftactic =>
                  rename_i hmOut
                  exact hmOut
            · simp only [beq_false_of_ne htop1, Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps

theorem lk_ro_sized_bytes_len_wp (Γ : Env)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec)
    (hTop : Γ.Has "lk_ro_top_sentinel_rem" lkRoTopSentinelRemSpec) :
    ∀ xs m Q X, lkRoSizedBytesLenSpec xs m Q X →
      Func.wp Γ lk_ro_sized_bytes_len.body xs m Q X := by
  dsimp [lk_ro_sized_bytes_len]
  rintro ⟨o, outPtr, ⟨⟩⟩ m Q X ⟨m_ro, n, old, R, hnat, hm, hOk, hFail⟩
  unfold Func.wp lk_ro_sized_bytes_len_body
  have hmRo : (Eq m_ro ⋆ (cell64 outPtr old ⋆ R)) m := by sep_ac hm
  rcases hnat with ⟨h1, rfl⟩ |
    ⟨hdr, mpAlloc, mpSize, mpD, limbs, hne, hev, htag, hszPos, hall, hdne, hlen, _, hlast,
      _, hmpz, harr, rfl⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTop; dsimp only [vals, Arg.val, lkRoTopSentinelRemSpec]
        refine ⟨old, (Eq m_ro ⋆ R), by sep_ac hm, ?_⟩
        generalize hrem : topSentinelRem? _ = remOpt
        cases remOpt with
        | none =>
          sym =>
            fsteps
            ftactic => exact hFail old m hm
        | some rem =>
          intro m' hm'
          obtain ⟨hremLt, hsh⟩ := topSentinelRem_spec hrem
          have hblenLt : rem < maxArenaLen := by unfold maxArenaLen; omega
          have hsz := sizedBytesLen?_eq_of_shift hblenLt hsh
          sym =>
            fsteps
            ftactic => exact hOk rem m' hsz hblenLt (by sep_ac hm')
  · obtain ⟨hge1, hszLt, hse, _⟩ := mpz_size_pos_props hszPos
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_ro_mpz_valid_roNat hValid hne hev htag hszPos hall hdne hlen hlast
          hmpz harr hmRo ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_load_ro32 (roMpz_size hmpz) hmRo ?_
            have hnToNat : (mpSize.signExtend 64).toNat = limbs.length := by
              rw [hse, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans mpSize.isLt (by decide))]; omega
            by_cases htooBig : 33554432 < limbs.length
            · have hult : (33554432#64 : BitVec 64).ult (mpSize.signExtend 64) = true := by
                unfold BitVec.ult; simp [hnToNat, htooBig]
              sym =>
                fsteps
                ftactic => exact hFail old m hm
            · have hult : (33554432#64 : BitVec 64).ult (mpSize.signExtend 64) = false := by
                unfold BitVec.ult; simp [hnToNat, htooBig]
              have hiTop : limbs.length - 1 < limbs.length := by omega
              let top := limbs[limbs.length - 1]'hiTop
              have htopCell : RoCell64 m_ro (mpD + (mpSize.signExtend 64 - 1#64) * 8#64) top := by
                have hmul : (mpSize.signExtend 64 - 1#64) * 8#64 =
                    BitVec.ofNat 64 ((limbs.length - 1) * 8) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul,
                    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnToNat]; simp; omega),
                    hnToNat, BitVec.toNat_ofNat]
                  rfl
                rw [hmul]; exact roArray64_cell64 harr hiTop
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_load_ro64 (roMpz_d hmpz) hmRo ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_load_ro64 htopCell hmRo ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hTop
                          dsimp only [vals, Arg.val, lkRoTopSentinelRemSpec]
                          refine ⟨old, (Eq m_ro ⋆ R), by sep_ac hm, ?_⟩
                          generalize hrem : topSentinelRem? top = remOpt
                          cases remOpt with
                          | none =>
                            dsimp only
                            sym =>
                              fsteps
                              ftactic => exact hFail old m hm
                          | some rem =>
                            dsimp only
                            intro m1 hm1
                            obtain ⟨hremLt, hshTop⟩ := topSentinelRem_spec hrem
                            let blenNat := (limbs.length - 1) * 8 + rem
                            have hblenEq :
                                ((mpSize.signExtend 64 - 1#64) <<< (3 : BitVec 64)) +
                                    BitVec.ofNat 64 rem =
                                  BitVec.ofNat 64 blenNat := by
                              apply BitVec.eq_of_toNat_eq
                              have hsub :
                                  (mpSize.signExtend 64 - 1#64).toNat = limbs.length - 1 := by
                                rw [BitVec.toNat_sub_of_le
                                    (by rw [BitVec.le_def, hnToNat]; simp; omega),
                                  hnToNat]; rfl
                              rw [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                                hsub, show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                                BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : (limbs.length - 1) * 8 < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
                            by_cases hltArena : blenNat < maxArenaLen
                            · have hultA :
                                  (((mpSize.signExtend 64 - 1#64) <<< (3 : BitVec 64)) +
                                    BitVec.ofNat 64 rem).ult 268435456#64 = true := by
                                rw [hblenEq]
                                unfold BitVec.ult
                                dsimp only [maxArenaLen] at hltArena
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                simpa using hltArena
                              have hneL : limbs ≠ [] := by
                                intro h; rw [h] at hlen; simp at hlen; omega
                              have hgetL : limbs.getLast hneL = top := List.getLast_eq_getElem hneL
                              have hdecomp : limbs = limbs.dropLast ++ [top] := by
                                rw [← hgetL]; exact (list_dropLast_append_getLast limbs hneL).symm
                              have hdlL : limbs.dropLast.length = limbs.length - 1 :=
                                List.length_dropLast
                              have hshAll : limbsVal limbs >>> (8 * blenNat) = 1 := by
                                have h8 : 8 * blenNat = 64 * limbs.dropLast.length + 8 * rem := by
                                  omega
                                rw [hdecomp, h8, Nat.shiftRight_add, limbsVal_shiftRight_prefix,
                                  hshTop]
                              have hsz := sizedBytesLen?_eq_of_shift hltArena hshAll
                              sym =>
                                fsteps
                                ftactic =>
                                  refine hOk blenNat _ hsz hltArena ?_
                                  rw [← hblenEq]; framecalc
                            · have hultA :
                                  (((mpSize.signExtend 64 - 1#64) <<< (3 : BitVec 64)) +
                                    BitVec.ofNat 64 rem).ult 268435456#64 = false := by
                                rw [hblenEq]
                                unfold BitVec.ult
                                dsimp only [maxArenaLen] at hltArena
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                simp [hltArena]
                              sym => fsteps

private theorem list_write_word_byte (dstBs : List UInt8) (pref : List UInt8) (w : BitVec 64)
    (b : Nat) (_hb : b < 8) (_hlen : pref.length + b < dstBs.length) :
    (pref ++ wordLeBytes w b ++ dstBs.drop (pref.length + b)).take (pref.length + b) ++
      [UInt8.ofNat (((w >>> (BitVec.ofNat 64 (b * 8))) &&& 255#64).toNat)] ++
      (pref ++ wordLeBytes w b ++ dstBs.drop (pref.length + b)).drop (pref.length + b + 1) =
    pref ++ wordLeBytes w (b + 1) ++ dstBs.drop (pref.length + (b + 1)) := by
  have h1 : (pref ++ wordLeBytes w b).length = pref.length + b := by
    rw [List.length_append, wordLeBytes_length]
  rw [List.take_append_of_le_length (by rw [h1]; exact Nat.le_refl _),
    List.take_of_length_le (by rw [h1]; exact Nat.le_refl _),
    List.drop_append, List.drop_eq_nil_of_le (by rw [h1]; omega), List.nil_append, h1,
    show pref.length + b + 1 - (pref.length + b) = 1 by omega,
    List.drop_drop, wordLeBytes_succ]
  simp only [List.append_assoc, Nat.add_assoc]

private theorem word_byte_eq (word : BitVec 64) (b : BitVec 64) (hb : b.toNat < 8) :
    UInt8.ofNat (((word >>> ((b <<< (3 : Nat)).toNat % 64)) &&& 255#64).setWidth 8).toNat =
      UInt8.ofNat (((word >>> BitVec.ofNat 64 (b.toNat * 8)) &&& 255#64).toNat) := by
  have hshMod : (b <<< (3 : Nat)).toNat % 64 = b.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b.toNat * 8 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  congr 1
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_and, BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, hshMod]
  have hbof : (BitVec.ofNat 64 (b.toNat * 8)).toNat = b.toNat * 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat * 8 < 2 ^ 64)]
  rw [hbof]
  have hlt256 : (word.toNat >>> (b.toNat * 8)) &&& (255#64 : BitVec 64).toNat < 256 := by
    rw [show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt hlt256

theorem lk_ro_sized_bytes_copy_wp (Γ : Env)
    (hLen : Γ.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec) :
    ∀ xs m Q X, lkRoSizedBytesCopySpec xs m Q X →
      Func.wp Γ lk_ro_sized_bytes_copy.body xs m Q X := by
  dsimp [lk_ro_sized_bytes_copy]
  rintro ⟨o, dstPtr, cap, outPtr, ⟨⟩⟩ m Q X ⟨m_ro, n, dstBs, old, R, hnat, hdstL, hm, hOk, hFail⟩
  unfold Func.wp lk_ro_sized_bytes_copy_body
  have hfitDst : dstBs.length ≤ 2 ^ 64 := hdstL ▸ Nat.le_of_lt cap.isLt
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkRoSizedBytesLenSpec]
      refine ⟨m_ro, n, old, (Eq (dstBs.At dstPtr) ⋆ R), hnat, by sep_ac hm, ?_, ?_⟩
      · intro blen m1 hsz hblenLt hm1
        have hblen64 : blen < 2 ^ 64 := by unfold maxArenaLen at hblenLt; omega
        have hblenBv : (BitVec.ofNat 64 blen).toNat = blen := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblen64]
        by_cases hgtCap : cap.toNat < blen
        · have hultCap : cap.ult (BitVec.ofNat 64 blen) = true := by
            unfold BitVec.ult; rw [hblenBv]; simpa using hgtCap
          sym =>
            fsteps
            ftactic => exact hFail (BitVec.ofNat 64 blen) m1 (by sep_ac hm1)
        · have hultCap : cap.ult (BitVec.ofNat 64 blen) = false := by
            unfold BitVec.ult; rw [hblenBv]; simp [hgtCap]
          have hblenLeCap : blen ≤ cap.toNat := by omega
          rcases hnat with ⟨h1, rfl⟩ |
            ⟨hdr, mpAlloc, mpSize, mpD, limbs, hne, hev, htag, hszPos, hall, hdne, hlenL, _,
              hlast, _, hmpz, harr, rfl⟩
          · obtain ⟨_, hsh⟩ := nat_shiftRight_eq_one_of_sizedBytesLen? hsz
            have hblen8 : blen < 8 := by
              by_cases h8 : blen < 8
              · exact h8
              · have hlt := roNat_scalar_lt (m_ro := m_ro)
                  (show RoNat m_ro o (o >>> (1 : BitVec 64)).toNat from .inl ⟨h1, rfl⟩) h1
                have hpow : 2 ^ 63 < 2 ^ (8 * blen) :=
                  Nat.pow_lt_pow_right (by decide) (by omega)
                rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)] at hsh
                cases hsh
            let v := o >>> (1 : BitVec 64)
            sym =>
              fsteps_nogrp
              ftactic =>
                let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
                  i.toNat ≤ blen ∧
                  (wordLeBytes v i.toNat ++ dstBs.drop i.toNat).length = cap.toNat ∧
                  (Eq m_ro ⋆ Eq ((wordLeBytes v i.toNat ++ dstBs.drop i.toNat).At dstPtr) ⋆
                    cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) m'
                refine wp_loop_inv Inv (fun (i, ()) _ => blen - i.toNat)
                  (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
                · refine hJ (0#64, ()) m1 ⟨Nat.zero_le _,
                    by simp [wordLeBytes_zero, hdstL],
                    by simpa [wordLeBytes_zero] using (by sep_ac hm1 :
                      (Eq m_ro ⋆ Eq (dstBs.At dstPtr) ⋆
                        cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) m1)⟩
                · rcases hInv with ⟨hiLe, hcurL, hm'⟩
                  by_cases hiLt : i.toNat < blen
                  · have hultI : i.ult (BitVec.ofNat 64 blen) = true := by
                      unfold BitVec.ult; rw [hblenBv]; simpa using hiLt
                    have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          refine ⟨by omega, ?_, ?_⟩
                          · rw [hnext, List.length_append, wordLeBytes_length, List.length_drop,
                              hdstL]; omega
                          · refine sep_eq_target_m2 (by framecalc) ?_
                            fold_pk
                            rw [toBytes_1_bv8, word_byte_eq (o >>> (1 : Nat)) i (by omega), hnext]
                            have hvEq : o >>> (1 : Nat) = v := rfl
                            rw [hvEq]
                            simpa using list_write_word_byte dstBs [] v i.toNat (by omega)
                              (by simp [hdstL]; omega)
                  · have hultI : i.ult (BitVec.ofNat 64 blen) = false := by
                      unfold BitVec.ult; rw [hblenBv]; simp [hiLt]
                    have hiEq : i.toNat = blen := by omega
                    rw [hiEq] at hm'
                    have hEnc : encodeBytesU8 (wordLeBytes v blen) = v.toNat :=
                      encodeBytesU8_wordLeBytes hblen8 hsh
                    sym =>
                      fsteps
                      ftactic =>
                        refine hOk (wordLeBytes v blen) (dstBs.drop blen) _
                          (by rw [wordLeBytes_length, List.length_drop, hdstL]; omega)
                          (by rw [wordLeBytes_length]; exact hblenLt) hEnc ?_
                        rw [wordLeBytes_length]
                        refine sep_eq_target_m2 (by framecalc) ?_
                        fold_pk; rfl
          · have hneL : limbs ≠ [] := by
              obtain ⟨hge1, _, _, _⟩ := mpz_size_pos_props hszPos
              intro h; rw [h] at hlenL; simp at hlenL; omega
            obtain ⟨hq, hremSh⟩ := sizedBytesLen?_limbs_decomp hneL hlast hsz
            have hfwNat : ((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)).toNat = blen / 8 := by
              rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hblenBv,
                show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftRight_eq_div_pow]
            have hremNat : ((BitVec.ofNat 64 blen) &&& 7#64).toNat = blen % 8 := by
              rw [BitVec.toNat_and, hblenBv, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_load_ro64 (roMpz_d hmpz)
                  (by sep_ac hm1 : (Eq m_ro ⋆
                    (cell64 outPtr (BitVec.ofNat 64 blen) ⋆ (Eq (dstBs.At dstPtr) ⋆ R))) m1) ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let InvW : Tup Val [i64] → Mem 64 → Prop := fun (w, ()) m' =>
                      w.toNat ≤ blen / 8 ∧
                      (wordsLeBytes (limbs.take w.toNat) ++ dstBs.drop (8 * w.toNat)).length =
                        cap.toNat ∧
                      (Eq m_ro ⋆
                        Eq ((wordsLeBytes (limbs.take w.toNat) ++
                          dstBs.drop (8 * w.toNat)).At dstPtr) ⋆
                        cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) m'
                    refine wp_loop_inv InvW (fun (w, ()) _ => blen / 8 - w.toNat)
                      (fun Jw hJw => ?_) (fun Jw (w, ()) mW hInvW ihW => ?_)
                    · refine hJw (0#64, ()) m1 ⟨Nat.zero_le _,
                        by simp [wordsLeBytes_nil, hdstL],
                        by simpa [wordsLeBytes_nil] using (by sep_ac hm1 :
                          (Eq m_ro ⋆ Eq (dstBs.At dstPtr) ⋆
                            cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) m1)⟩
                    · rcases hInvW with ⟨hwLe, hcurLW, hmW⟩
                      by_cases hwLt : w.toNat < blen / 8
                      · have hultW : w.ult ((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)) = true := by
                          unfold BitVec.ult; rw [hfwNat]; simpa using hwLt
                        have hwLtL : w.toNat < limbs.length := by omega
                        let word := limbs[w.toNat]'hwLtL
                        have hwordCell : RoCell64 m_ro (mpD + w * 8#64) word := by
                          have hmul : w * 8#64 = BitVec.ofNat 64 (w.toNat * 8) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; rfl
                          rw [hmul]; exact roArray64_cell64 harr hwLtL
                        have hbaseNat : (w <<< (3 : BitVec 64)).toNat = 8 * w.toNat := by
                          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                            show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq]
                          rw [Nat.mod_eq_of_lt (by omega : w.toNat * 8 < 2 ^ 64)]; omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_load_ro64 hwordCell
                              (by sep_ac hmW : (Eq m_ro ⋆
                                (Eq ((wordsLeBytes (limbs.take w.toNat) ++
                                  dstBs.drop (8 * w.toNat)).At dstPtr) ⋆
                                cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R)) mW) ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let pref := wordsLeBytes (limbs.take w.toNat)
                                have hprefL : pref.length = 8 * w.toNat := by
                                  rw [wordsLeBytes_length, List.length_take_of_le (by omega)]
                                let InvB : Tup Val [i64] → Mem 64 → Prop := fun (b, ()) mB =>
                                  b.toNat ≤ 8 ∧
                                  (pref ++ wordLeBytes word b.toNat ++
                                    dstBs.drop (8 * w.toNat + b.toNat)).length = cap.toNat ∧
                                  (Eq m_ro ⋆
                                    Eq ((pref ++ wordLeBytes word b.toNat ++
                                      dstBs.drop (8 * w.toNat + b.toNat)).At dstPtr) ⋆
                                    cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) mB
                                refine wp_loop_inv InvB (fun (b, ()) _ => 8 - b.toNat)
                                  (fun Jb hJb => ?_) (fun Jb (b, ()) mB hInvB ihB => ?_)
                                · refine hJb (0#64, ()) mW ⟨Nat.zero_le _,
                                    by simpa [pref, wordLeBytes_zero] using hcurLW,
                                    by simpa [pref, wordLeBytes_zero] using hmW⟩
                                · rcases hInvB with ⟨hbLe, hcurLB, hmB⟩
                                  by_cases hbLt : b.toNat < 8
                                  · have hultB : b.ult 8#64 = true := by
                                      unfold BitVec.ult; simpa using hbLt
                                    have hnextB : (b + 1).toNat = b.toNat + 1 := by bv_omega
                                    have hidxNat : ((w <<< (3 : BitVec 64)) + b).toNat =
                                        8 * w.toNat + b.toNat := by
                                      rw [BitVec.toNat_add, hbaseNat,
                                        Nat.mod_eq_of_lt (by omega)]
                                    sym =>
                                      fsteps
                                      · tactic => bv_omega
                                      · tactic =>
                                          refine ⟨by omega, ?_, ?_⟩
                                          · rw [hnextB, List.length_append, List.length_append,
                                              hprefL, wordLeBytes_length, List.length_drop,
                                              hdstL]; omega
                                          · refine sep_eq_target_m2 (by framecalc) ?_
                                            fold_pk
                                            rw [toBytes_1_bv8,
                                              show ((w <<< 3) + b).toNat =
                                                8 * w.toNat + b.toNat from
                                                hidxNat,
                                              hnextB, word_byte_eq word b hbLt, ← hprefL]
                                            exact list_write_word_byte dstBs pref word b.toNat
                                              hbLt (by omega)
                                  · have hultB : b.ult 8#64 = false := by
                                      unfold BitVec.ult; simp [hbLt]
                                    have hbEq : b.toNat = 8 := by omega
                                    rw [hbEq] at hmB hcurLB
                                    have htakeSucc :
                                        wordsLeBytes (limbs.take (w.toNat + 1)) =
                                          pref ++ wordLeBytes word 8 := by
                                      rw [List.take_succ_eq_append_getElem hwLtL,
                                        wordsLeBytes_append]
                                      simp [pref, word, wordsLeBytes_cons, wordsLeBytes_nil]
                                    have hnextW : (w + 1).toNat = w.toNat + 1 := by bv_omega
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => bv_omega
                                      · tactic =>
                                          refine ⟨by omega, ?_, ?_⟩
                                          · rw [hnextW, htakeSucc,
                                              show 8 * (w.toNat + 1) = 8 * w.toNat + 8 by omega]
                                            exact hcurLB
                                          · rw [hnextW, htakeSucc,
                                              show 8 * (w.toNat + 1) = 8 * w.toNat + 8 by omega]
                                            exact hmB
                      · have hultW :
                            w.ult ((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)) = false := by
                          unfold BitVec.ult; rw [hfwNat]; simp [hwLt]
                        have hwEq : w.toNat = blen / 8 := by omega
                        rw [hwEq] at hmW hcurLW
                        have htakeDl : limbs.take (blen / 8) = limbs.dropLast := by
                          rw [hq, List.dropLast_eq_take]
                        rw [htakeDl] at hmW hcurLW
                        let pref := wordsLeBytes limbs.dropLast
                        have hprefL : pref.length = 8 * (blen / 8) := by
                          rw [wordsLeBytes_length, List.length_dropLast, hq]
                        let tail := limbs.getLast hneL
                        have hdecomp : limbs = limbs.dropLast ++ [tail] :=
                          (list_dropLast_append_getLast limbs hneL).symm
                        have hEncAll :
                            encodeBytesU8 (pref ++ wordLeBytes tail (blen % 8)) =
                              limbsVal limbs := by
                          rw [hdecomp]
                          exact encodeBytesU8_limbs (Nat.mod_lt _ (by decide)) hremSh
                        have hcopLAll : (pref ++ wordLeBytes tail (blen % 8)).length = blen := by
                          rw [List.length_append, hprefL, wordLeBytes_length]; omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group
                              (fun _ mEnd =>
                                (Eq m_ro ⋆
                                  Eq ((pref ++ wordLeBytes tail (blen % 8) ++
                                    dstBs.drop blen).At dstPtr) ⋆
                                  cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) mEnd)
                              (fun _ _ mEnd hmEnd => ?_) (fun Jend hJend => ?_)
                            · sym =>
                                fsteps
                                ftactic =>
                                  refine hOk (pref ++ wordLeBytes tail (blen % 8))
                                    (dstBs.drop blen) _
                                    (by rw [hcopLAll, List.length_drop, hdstL]; omega)
                                    (by rw [hcopLAll]; exact hblenLt) hEncAll ?_
                                  rw [hcopLAll]
                                  refine sep_eq_target_m2 (by framecalc) ?_
                                  fold_pk; rfl
                            · by_cases hremPos : 0 < blen % 8
                              · have hultR :
                                    (0#64 : BitVec 64).ult ((BitVec.ofNat 64 blen) &&& 7#64) =
                                      true := by
                                  unfold BitVec.ult; rw [hremNat]; simpa using hremPos
                                have htailIdx : blen / 8 < limbs.length := by
                                  have hpos := List.length_pos_iff.mpr hneL; omega
                                have htailEq : limbs[blen / 8]'htailIdx = tail := by
                                  dsimp only [tail]; rw [List.getLast_eq_getElem]; congr 1
                                have htailCell : RoCell64 m_ro
                                    (mpD + ((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)) * 8#64)
                                    tail := by
                                  have hmul : ((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)) * 8#64 =
                                      BitVec.ofNat 64 ((blen / 8) * 8) := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_mul, hfwNat, BitVec.toNat_ofNat]; rfl
                                  rw [hmul, ← htailEq]; exact roArray64_cell64 harr htailIdx
                                have hbaseTail :
                                    (((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)) <<<
                                      (3 : BitVec 64)).toNat = 8 * (blen / 8) := by
                                  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hfwNat,
                                    show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                                    Nat.mod_eq_of_lt (by omega : (blen / 8) * 8 < 2 ^ 64)]; omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_load_ro64 htailCell
                                      (by sep_ac hmW : (Eq m_ro ⋆
                                        (Eq ((wordsLeBytes limbs.dropLast ++
                                          dstBs.drop (8 * (blen / 8))).At dstPtr) ⋆
                                        cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R)) mW) ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        let InvR : Tup Val [i64] → Mem 64 → Prop :=
                                          fun (b, ()) mR =>
                                          b.toNat ≤ blen % 8 ∧
                                          (pref ++ wordLeBytes tail b.toNat ++
                                            dstBs.drop (8 * (blen / 8) + b.toNat)).length =
                                              cap.toNat ∧
                                          (Eq m_ro ⋆
                                            Eq ((pref ++ wordLeBytes tail b.toNat ++
                                              dstBs.drop (8 * (blen / 8) + b.toNat)).At dstPtr) ⋆
                                            cell64 outPtr (BitVec.ofNat 64 blen) ⋆ R) mR
                                        refine wp_loop_inv InvR
                                          (fun (b, ()) _ => blen % 8 - b.toNat)
                                          (fun Jr hJr => ?_) (fun Jr (b, ()) mR hInvR ihR => ?_)
                                        · refine hJr (0#64, ()) mW ⟨Nat.zero_le _,
                                            by simpa [pref, wordLeBytes_zero] using hcurLW,
                                            by simpa [pref, wordLeBytes_zero] using hmW⟩
                                        · rcases hInvR with ⟨hbLe, hcurLR, hmR⟩
                                          by_cases hbLt : b.toNat < blen % 8
                                          · have hultB :
                                                b.ult ((BitVec.ofNat 64 blen) &&& 7#64) = true := by
                                              unfold BitVec.ult; rw [hremNat]; simpa using hbLt
                                            have hnextB : (b + 1).toNat = b.toNat + 1 := by bv_omega
                                            have hidxNat :
                                                ((((BitVec.ofNat 64 blen) >>> (3 : BitVec 64)) <<<
                                                  (3 : BitVec 64)) + b).toNat =
                                                8 * (blen / 8) + b.toNat := by
                                              rw [BitVec.toNat_add, hbaseTail,
                                                Nat.mod_eq_of_lt (by omega)]
                                            sym =>
                                              fsteps
                                              · tactic => bv_omega
                                              · tactic =>
                                                  refine ⟨by omega, ?_, ?_⟩
                                                  · rw [hnextB, List.length_append,
                                                      List.length_append, hprefL,
                                                      wordLeBytes_length, List.length_drop,
                                                      hdstL]; omega
                                                  · refine sep_eq_target_m2 (by framecalc) ?_
                                                    fold_pk
                                                    rw [toBytes_1_bv8,
                                                      show ((((BitVec.ofNat 64 blen) >>> 3) <<< 3) +
                                                        b).toNat = 8 * (blen / 8) + b.toNat from
                                                          hidxNat,
                                                      hnextB, word_byte_eq tail b (by omega),
                                                      ← hprefL]
                                                    exact list_write_word_byte dstBs pref tail
                                                      b.toNat (by omega) (by omega)
                                          · have hultB :
                                                b.ult ((BitVec.ofNat 64 blen) &&& 7#64) =
                                                  false := by
                                              unfold BitVec.ult; rw [hremNat]; simp [hbLt]
                                            have hbEq : b.toNat = blen % 8 := by omega
                                            rw [hbEq,
                                              show 8 * (blen / 8) + blen % 8 = blen by omega]
                                              at hmR
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact hmR
                              · have hultR :
                                    (0#64 : BitVec 64).ult ((BitVec.ofNat 64 blen) &&& 7#64) =
                                      false := by
                                  unfold BitVec.ult; rw [hremNat]; simp [hremPos]
                                have hrem0 : blen % 8 = 0 := by omega
                                have hblenDiv : 8 * (blen / 8) = blen := by omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    simpa [pref, hrem0, wordLeBytes_zero, hblenDiv] using hmW
      · intro v' m1 hm1
        sym =>
          fsteps
          ftactic => exact hFail v' m1 (by sep_ac hm1)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
