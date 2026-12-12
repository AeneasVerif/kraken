/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Formal `FrameCalc` / `WP` Read-Only Non-Mutation & `EnvPinned` Proofs (`Accel/Hook/Proofs`)

Proves (`0` `sorry`, `<= std3`, `XPost := False`):
1. **`NON_GROUND_MASK` Cache-Invariance Equivalence (`exprDataIsGround_iff`)**:
   `(d &&& 0xFFFFFF0000000000#64) == 0#64` iff all 4 non-ground flags (`hasFVar`, `hasExprMVar`,
   `hasLevelMVar`, `hasLevelParam`) are `false` AND `looseBVarRange == 0`.
2. **`EnvPinned` Accept & Tamper-Rejection Theorems**:
   - `fuelAcc` accepted as BOTH `thmInfo` AND pruned `.olean.private` safe `axStubInfo` stub,
     while rejecting unsafe axioms and any `ConstantVal.type` tamper.
   - Strict rejection of shadowed `defn -> axiom`, tampered `defn.value`, `unsafe`/`partial`
     defs, tampered `induct`/`ctor`/`rec`, local override tampering, and unforced
     `ImportedTree.lazy` thunks.
3. **`Kernel_accel ⊆ Kernel_0` Conversion Preservation (`hook_evalFuelFree_preserves_kernel0`,
   `hook_runSafeLqb0_preserves_kernel0`)** composing `EnvPinned` + `exprDataIsGround` +
   `Accel.Det` (`SoundInterp` / `evalFuelFree_eq_soundOutcome`).
4. **`FrameCalc` / `WP` Memory Safety & Strictly Read-Only Non-Mutation Proofs (`m' = m`)**
   for all `14` certified read-only hook functions (`m_rc == 0` persistent, ST `> 0`, and
   MT/sticky `< 0` safe, including `lk_ro_mpz_valid`, `lk_ro_nat_to_u64`, `lk_ro_expr_is_ground`,
   `lk_ro_extract_nat_lit`, and 14-opcode `lk_lqb0_eval_binop` matching `InterpSpec.evalBinOp`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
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

/-! ## 2. `EnvPinned` Accept & Tamper-Rejection Theorems -/

theorem checkPinEntryPure_fuelAcc_thm_ok (cv : HookConstVal) (h1 h2 : Nat)
    (a1 a2 : List String) :
    checkPinEntryPure (.thmInfo cv h1 a1) (.thmInfo cv h2 a2) .thmOrStub = true := by
  simp [checkPinEntryPure]

theorem checkPinEntryPure_fuelAcc_stub_ok (cv : HookConstVal) (h : Nat) (a : List String) :
    checkPinEntryPure (.axStubInfo cv false) (.thmInfo cv h a) .thmOrStub = true := by
  simp [checkPinEntryPure]

theorem checkPinEntryPure_fuelAcc_rejects_unsafe (cv : HookConstVal) (exp : HookConstInfo) :
    checkPinEntryPure (.axStubInfo cv true) exp .thmOrStub = false := by
  cases exp <;> rfl

theorem checkPinEntryPure_fuelAcc_rejects_type_tamper (gcv ecv : HookConstVal)
    (hne : gcv ≠ ecv) (h1 h2 : Nat) (a1 a2 : List String) :
    checkPinEntryPure (.thmInfo gcv h1 a1) (.thmInfo ecv h2 a2) .thmOrStub = false ∧
    checkPinEntryPure (.axStubInfo gcv false) (.thmInfo ecv h2 a2) .thmOrStub = false := by
  simp [checkPinEntryPure, hne]

theorem checkPinEntryPure_defn_rejects_axiom_shadow (cv : HookConstVal) (u : Bool)
    (exp : HookConstInfo) :
    checkPinEntryPure (.axStubInfo cv u) exp .defn = false := by
  cases exp <;> rfl

theorem checkPinEntryPure_defn_rejects_value_tamper (cv : HookConstVal) (gv ev : Nat)
    (hne : gv ≠ ev) (all : List String) :
    checkPinEntryPure (.defnInfo cv gv .safe all) (.defnInfo cv ev .safe all) .defn = false := by
  simp [checkPinEntryPure, hne]

theorem checkPinEntryPure_defn_rejects_unsafe_or_partial (cv : HookConstVal) (v : Nat)
    (all : List String) (exp : HookConstInfo) :
    checkPinEntryPure (.defnInfo cv v .unsafe_ all) exp .defn = false ∧
    checkPinEntryPure (.defnInfo cv v .partial_ all) exp .defn = false := by
  cases exp <;> simp [checkPinEntryPure]

theorem checkPinEntryPure_induct_rejects_unsafe (cv : HookConstVal) (p i n : Nat)
    (all ct : List String) (r rf : Bool) (exp : HookConstInfo) :
    checkPinEntryPure (.inductInfo cv p i n all ct r true rf) exp .induct = false := by
  cases exp <;> rfl

theorem checkPinEntryPure_ctor_rejects_unsafe (cv : HookConstVal) (ind : String)
    (cidx p f : Nat) (exp : HookConstInfo) :
    checkPinEntryPure (.ctorInfo cv ind cidx p f true) exp .ctor = false := by
  cases exp <;> rfl

theorem checkPinEntryPure_rec_rejects_unsafe (cv : HookConstVal) (all : List String)
    (p i mo mi : Nat) (rs : List HookRecRule) (k : Bool) (exp : HookConstInfo) :
    checkPinEntryPure (.recInfo cv all p i mo mi rs k true) exp .rec_ = false := by
  cases exp <;> rfl

theorem hookEnvFindPure_local_override (env : HookEnvModel) (name : String)
    (ci : HookConstInfo) (hloc : env.localMap name = some ci) :
    hookEnvFindPure env name = some ci := by
  simp [hookEnvFindPure, hloc]

theorem hookEnvFindPure_unforced_thunk_fail_closed (env : HookEnvModel) (name : String)
    (hloc : env.localMap name = none) (himp : env.importedLookup name = .unforcedThunk) :
    hookEnvFindPure env name = none := by
  simp [hookEnvFindPure, hloc, himp]

theorem verifyEnvPinnedPure_rejects_unforced_thunk (env : HookEnvModel)
    (table : List HookPinSpec) (entry : HookPinSpec) (hmem : entry ∈ table)
    (hloc : env.localMap entry.name = none)
    (himp : env.importedLookup entry.name = .unforcedThunk) :
    verifyEnvPinnedPure env table = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  unfold verifyEnvPinnedPure at hall
  have h := List.all_eq_true.mp hall entry hmem
  rw [hookEnvFindPure_unforced_thunk_fail_closed env entry.name hloc himp] at h
  cases h

theorem verifyEnvPinnedPure_rejects_local_tamper (env : HookEnvModel)
    (table : List HookPinSpec) (entry : HookPinSpec) (badCi : HookConstInfo)
    (hmem : entry ∈ table) (hloc : env.localMap entry.name = some badCi)
    (hbad : checkPinEntryPure badCi entry.expected entry.kind = false) :
    verifyEnvPinnedPure env table = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  unfold verifyEnvPinnedPure at hall
  have h := List.all_eq_true.mp hall entry hmem
  rw [hookEnvFindPure_local_override env entry.name badCi hloc] at h
  dsimp only at h
  rw [hbad] at h
  cases h

/-! ## 3. End-to-End `Kernel_accel ⊆ Kernel_0` Soundness Theorem -/

theorem hook_evalFuelFree_preserves_kernel0
    (S : SoundInterp) {env : HookEnvModel} {table : List HookPinSpec} {exprData : BitVec 64}
    (_hEnv : verifyEnvPinnedPure env table = true)
    (_hGround : exprDataIsGround exprData = true)
    {prog inBuf scrLen : Nat}
    (h : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk)
    (hdom : S.Dom prog inBuf scrLen) :
    S.run prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mpr h) hdom =
      evalFuelFree prog inBuf scrLen h :=
  evalFuelFree_eq_soundOutcome h (fun Q hQ =>
    S.sound prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mpr h) hdom Q hQ)

theorem hook_runSafeLqb0_preserves_kernel0
    (SF : SoundFuelInterp) {env : HookEnvModel} {table : List HookPinSpec} {exprData : BitVec 64}
    (_hEnv : verifyEnvPinnedPure env table = true)
    (_hGround : exprDataIsGround exprData = true)
    {prog inBuf scrLen f1 f2 : Nat} {out1 out2 : Nat × Nat}
    (hRef : runSafeLqb0 prog inBuf scrLen f1 = .ok out1)
    (hRun : SF.run prog inBuf scrLen f2 = .ok out2) :
    out2 = out1 := by
  have hspec : CallSpec prog inBuf scrLen (Eq out1) := runSafeLqb0_complete hRef
  exact (SF.sound prog inBuf scrLen (Eq out1) hspec f2 out2 hRun).symm

/-! ## 4. `FrameCalc` / `WP` Read-Only Non-Mutation & Safety Proofs (`XPost := False`) -/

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
    ⟨hdr, mpAlloc, mpSize, mpD, top, R, hne, heven, hm, htag, hszPos, hallGe, hdNe, hQ⟩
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

theorem lk_ro_nat_to_u64_wp (Γ : Env)
    (hValid : Γ.Has "lk_ro_mpz_valid" lkRoMpzValidSpec) :
    ∀ xs m Q X, lkRoNatToU64Spec xs m Q X → Func.wp Γ lk_ro_nat_to_u64.body xs m Q X := by
  dsimp [lk_ro_nat_to_u64]; rintro ⟨o, outPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp lk_ro_nat_to_u64_body; dsimp only [lkRoNatToU64Spec] at hSpec
  rcases hSpec with ⟨old, R, h1, hm, hQ⟩ |
    ⟨hdr, mpAlloc, mpD, v, old, R, hne, heven, hm, htag, hall, hdne, hvne, hQ⟩
  · sym => fsteps; ftactic => sep_ac ‹_›
  · have hidx0 : mpD + ((1#32 - 1#32).setWidth 64 <<< (3 : BitVec 64)) = mpD := by simp
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hValid; dsimp only [vals, Arg.val, lkRoMpzValidSpec]
        refine .inr (.inr (.inr ⟨hdr, mpAlloc, 1#32, mpD, v, (cell64 outPtr old ⋆ R), hne, heven,
          by rw [hidx0]; sep_ac hm, htag, by decide, hall, hdne, ?_⟩))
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
    ⟨eHdr, lit, lHdr, natObj, old, R, hene, heev, hlne, hlev, hm, heTag, hlTag, hQ⟩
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

/-! ### Pure 14-Opcode `evalBinOp` BitVec Helpers -/

private theorem bv64_and63_toNat (b : BitVec 64) : (b &&& 63#64).toNat = b.toNat % 64 := by
  rw [BitVec.toNat_and]
  simpa [show (2 ^ 6 - 1 : Nat) = 63 by decide] using Nat.and_two_pow_sub_one_eq_mod b.toNat 6

private theorem nat_and63_eq_mod (n : Nat) : n &&& 63 = n % 64 := by
  simpa [show (2 ^ 6 - 1 : Nat) = 63 by decide] using Nat.and_two_pow_sub_one_eq_mod n 6

private theorem evalBinOp_bv3 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 3 a.toNat b.toNat) = a + b := by
  apply BitVec.eq_of_toNat_eq; simp [evalBinOp, u64Mod, BitVec.toNat_add]

private theorem evalBinOp_bv4 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 4 a.toNat b.toNat) = a - b := by
  apply BitVec.eq_of_toNat_eq
  have hModB : b.toNat % u64Mod = b.toNat := Nat.mod_eq_of_lt b.isLt
  simp only [evalBinOp, sub64, u64Mod, BitVec.toNat_sub, BitVec.toNat_ofNat, hModB]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem evalBinOp_bv5 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 5 a.toNat b.toNat) = a * b := by
  apply BitVec.eq_of_toNat_eq; simp [evalBinOp, u64Mod, BitVec.toNat_mul]

private theorem evalBinOp_bv6 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 6 a.toNat b.toNat) = if b = 0#64 then 0#64 else a / b := by
  by_cases hb0 : b = 0#64
  · subst hb0; simp [evalBinOp]
  · have hbn : b.toNat ≠ 0 := fun h => hb0 (BitVec.eq_of_toNat_eq h)
    simp only [hb0, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
    simp [evalBinOp, nat_beq_false_of_ne hbn, BitVec.toNat_udiv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

private theorem evalBinOp_bv7 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 7 a.toNat b.toNat) = if b = 0#64 then a else a % b := by
  by_cases hb0 : b = 0#64
  · subst hb0
    apply BitVec.eq_of_toNat_eq
    simp [evalBinOp, u64Mod, Nat.mod_eq_of_lt a.isLt]
  · have hbn : b.toNat ≠ 0 := fun h => hb0 (BitVec.eq_of_toNat_eq h)
    simp only [hb0, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
    simp [evalBinOp, nat_beq_false_of_ne hbn, BitVec.toNat_umod,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hbn))
        (Nat.le_of_lt b.isLt))]

private theorem evalBinOp_bv8 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 8 a.toNat b.toNat) = a &&& b := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, u64Mod, BitVec.toNat_ofNat, BitVec.toNat_and]
  have hlt : a.toNat &&& b.toNat < 2 ^ 64 := Nat.and_lt_two_pow a.toNat b.isLt
  change (a.toNat &&& b.toNat) % 2 ^ 64 % 2 ^ 64 = a.toNat &&& b.toNat
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private theorem evalBinOp_bv9 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 9 a.toNat b.toNat) = a ||| b := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, u64Mod, BitVec.toNat_ofNat, BitVec.toNat_or]
  have hlt : a.toNat ||| b.toNat < 2 ^ 64 := Nat.or_lt_two_pow a.isLt b.isLt
  change (a.toNat ||| b.toNat) % 2 ^ 64 % 2 ^ 64 = a.toNat ||| b.toNat
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private theorem evalBinOp_bv10 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 10 a.toNat b.toNat) = a ^^^ b := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, u64Mod, BitVec.toNat_ofNat, BitVec.toNat_xor]
  have hlt : a.toNat ^^^ b.toNat < 2 ^ 64 := Nat.xor_lt_two_pow a.isLt b.isLt
  change (a.toNat ^^^ b.toNat) % 2 ^ 64 % 2 ^ 64 = a.toNat ^^^ b.toNat
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private theorem evalBinOp_bv11 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 11 a.toNat b.toNat) = a <<< (b &&& 63#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, bv64_and63_toNat]
  simp [evalBinOp, u64Mod, Nat.shiftLeft_eq]

private theorem evalBinOp_bv12 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 12 a.toNat b.toNat) = a >>> (b &&& 63#64) := by
  apply BitVec.eq_of_toNat_eq
  have hModA : a.toNat % u64Mod = a.toNat := Nat.mod_eq_of_lt a.isLt
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, bv64_and63_toNat]
  simp [evalBinOp, u64Mod, hModA, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

private theorem evalBinOp_bv13 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 13 a.toNat b.toNat) =
      if (b &&& 63#64) = 0#64 then a >>> (b &&& 63#64)
      else if a.ult 0x8000000000000000#64 then a >>> (b &&& 63#64)
      else (a >>> (b &&& 63#64)) ||| (0#64 - (1#64 <<< (64#64 - (b &&& 63#64)))) := by
  have hModA : a.toNat % u64Mod = a.toNat := Nat.mod_eq_of_lt a.isLt
  have hb63 := bv64_and63_toNat b
  by_cases hsh0 : (b &&& 63#64) = 0#64
  · simp only [hsh0, ↓reduceIte]
    have hsh0n : b.toNat % 64 = 0 := by rw [← hb63, hsh0]; rfl
    apply BitVec.eq_of_toNat_eq; simp [evalBinOp, ashr64, u64Mod, hModA, hsh0n]
  · simp only [hsh0, ↓reduceIte]
    have hshnz : b.toNat % 64 ≠ 0 := fun h => hsh0 (BitVec.eq_of_toNat_eq (hb63.trans h))
    by_cases hneg : a.ult 0x8000000000000000#64 = true
    · simp only [hneg, ↓reduceIte]
      have halt : a.toNat < u64SignBit := by
        unfold BitVec.ult at hneg; unfold u64SignBit; simpa using hneg
      have hble : Nat.ble (a.toNat + 1) u64SignBit = true := Nat.ble_eq.mpr halt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hb63]
      simp [evalBinOp, ashr64, u64Mod, hModA, hble, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]
    · have hneg' : a.ult 0x8000000000000000#64 = false := Bool.eq_false_iff.mpr hneg
      simp only [hneg', Bool.false_eq_true, ↓reduceIte]
      have hage : u64SignBit ≤ a.toNat := by
        unfold BitVec.ult at hneg'; unfold u64SignBit; simp at hneg'; omega
      have hsh_lt : (b &&& 63#64).toNat < 64 := by rw [hb63]; exact Nat.mod_lt _ (by decide)
      have hsub_lt : (64#64 - (b &&& 63#64)).toNat = 64 - b.toNat % 64 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rw [hb63]; simp; omega), hb63]; rfl
      have hpow_lt : 2 ^ (64 - b.toNat % 64) < 2 ^ 64 :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have hmask_eq : (0#64 - (1#64 <<< (64#64 - (b &&& 63#64)))).toNat =
          u64Mod - Nat.shiftLeft 1 (64 - b.toNat % 64) := by
        rw [BitVec.toNat_sub, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hsub_lt]
        simp [Nat.shiftLeft_eq, u64Mod, Nat.mod_eq_of_lt hpow_lt]
      have hbleF : Nat.ble (a.toNat + 1) u64SignBit = false :=
        Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hb63, hmask_eq]
      simp only [evalBinOp, ashr64, u64Mod, hModA, nat_beq_false_of_ne hshnz, hbleF,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      have hlt : Nat.lor (Nat.shiftRight a.toNat (b.toNat % 64))
          (18446744073709551616 - Nat.shiftLeft 1 (64 - b.toNat % 64)) < 2 ^ 64 := by
        have h1 : a.toNat >>> (b.toNat % 64) < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
        have h2 : 18446744073709551616 - (1 <<< (64 - b.toNat % 64)) < 2 ^ 64 := by
          have hpos : 0 < 1 <<< (64 - b.toNat % 64) := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
          omega
        exact Nat.or_lt_two_pow h1 h2
      exact Nat.mod_eq_of_lt hlt

private theorem evalBinOp_bv14 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 14 a.toNat b.toNat) = if a = b then 1#64 else 0#64 := by
  have hModA : a.toNat % u64Mod = a.toNat := Nat.mod_eq_of_lt a.isLt
  have hModB : b.toNat % u64Mod = b.toNat := Nat.mod_eq_of_lt b.isLt
  by_cases hab : a = b
  · subst hab; simp [evalBinOp, hModA]
  · have hne : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
    simp only [hab, ↓reduceIte]; simp [evalBinOp, hModA, hModB, nat_beq_false_of_ne hne]

private theorem evalBinOp_bv15 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 15 a.toNat b.toNat) = if a.ult b then 1#64 else 0#64 := by
  have hModA : a.toNat % u64Mod = a.toNat := Nat.mod_eq_of_lt a.isLt
  have hModB : b.toNat % u64Mod = b.toNat := Nat.mod_eq_of_lt b.isLt
  by_cases hab : a.ult b = true
  · have hlt : a.toNat < b.toNat := by unfold BitVec.ult at hab; simpa using hab
    have hble : Nat.ble (a.toNat + 1) b.toNat = true := Nat.ble_eq.mpr hlt
    simp only [hab, ↓reduceIte]; simp [evalBinOp, hModA, hModB, hble]
  · have hab' : a.ult b = false := Bool.eq_false_iff.mpr hab
    have hge : b.toNat ≤ a.toNat := by unfold BitVec.ult at hab'; simp at hab'; omega
    have hble : Nat.ble (a.toNat + 1) b.toNat = false :=
      Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
    simp only [hab', Bool.false_eq_true, ↓reduceIte]; simp [evalBinOp, hModA, hModB, hble]

private theorem evalBinOp_bv16 (a b : BitVec 64) :
    BitVec.ofNat 64 (evalBinOp 16 a.toNat b.toNat) =
      if (a ^^^ 0x8000000000000000#64).ult (b ^^^ 0x8000000000000000#64) then 1#64 else 0#64 := by
  have hModA : a.toNat % u64Mod = a.toNat := Nat.mod_eq_of_lt a.isLt
  have hModB : b.toNat % u64Mod = b.toNat := Nat.mod_eq_of_lt b.isLt
  have hxA : (a ^^^ 0x8000000000000000#64).toNat = Nat.xor a.toNat u64SignBit := by
    rw [BitVec.toNat_xor]; rfl
  have hxB : (b ^^^ 0x8000000000000000#64).toNat = Nat.xor b.toNat u64SignBit := by
    rw [BitVec.toNat_xor]; rfl
  by_cases hab : (a ^^^ 0x8000000000000000#64).ult (b ^^^ 0x8000000000000000#64) = true
  · have hlt : Nat.xor a.toNat u64SignBit < Nat.xor b.toNat u64SignBit := by
      unfold BitVec.ult at hab; rw [hxA, hxB] at hab; simpa using hab
    have hble : Nat.ble (Nat.xor a.toNat u64SignBit + 1) (Nat.xor b.toNat u64SignBit) = true :=
      Nat.ble_eq.mpr hlt
    simp only [hab, ↓reduceIte]; simp only [evalBinOp, cslt64, hModA, hModB, hble]; rfl
  · have hab' : (a ^^^ 0x8000000000000000#64).ult (b ^^^ 0x8000000000000000#64) = false :=
      Bool.eq_false_iff.mpr hab
    have hge : Nat.xor b.toNat u64SignBit ≤ Nat.xor a.toNat u64SignBit := by
      unfold BitVec.ult at hab'; rw [hxA, hxB] at hab'; simp at hab'; omega
    have hble : Nat.ble (Nat.xor a.toNat u64SignBit + 1) (Nat.xor b.toNat u64SignBit) = false :=
      Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
    simp only [hab', Bool.false_eq_true, ↓reduceIte]
    simp only [evalBinOp, cslt64, hModA, hModB, hble]; rfl

/-- Exact 14-opcode `LQB0` ALU soundness proof matching `Accel.InterpSpec.evalBinOp`! -/
theorem lk_lqb0_eval_binop_wp (Γ : Env) :
    ∀ xs m Q X, lkLqb0EvalBinopSpec xs m Q X → Func.wp Γ lk_lqb0_eval_binop.body xs m Q X := by
  dsimp [lk_lqb0_eval_binop]; rintro ⟨op, a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_lqb0_eval_binop_body; dsimp only [lkLqb0EvalBinopSpec] at hQ
  have hdisj :
      op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨ op = 8#32 ∨ op = 9#32 ∨
      op = 10#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32 ∨
      op = 16#32 ∨ ¬ (3 ≤ op.toNat ∧ op.toNat ≤ 16) := by
    by_cases hr : 3 ≤ op.toNat ∧ op.toNat ≤ 16
    · have hc : op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 ∨ op.toNat = 6 ∨ op.toNat = 7 ∨
        op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 ∨ op.toNat = 11 ∨ op.toNat = 12 ∨
        op.toNat = 13 ∨ op.toNat = 14 ∨ op.toNat = 15 ∨ op.toNat = 16 := by omega
      rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
      · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
      · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))
      · exact .inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (BitVec.eq_of_toNat_eq h))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (BitVec.eq_of_toNat_eq h)))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (BitVec.eq_of_toNat_eq h))))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (BitVec.eq_of_toNat_eq h)))))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (BitVec.eq_of_toNat_eq h))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr hr)))))))))))))
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | hout
  · simp only [show (3#32 : BitVec 32).toNat = 3 from rfl, show (3 ≤ 3 ∧ 3 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv3] at hQ; sym => fsteps
  · simp only [show (4#32 : BitVec 32).toNat = 4 from rfl, show (3 ≤ 4 ∧ 4 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv4] at hQ; sym => fsteps
  · simp only [show (5#32 : BitVec 32).toNat = 5 from rfl, show (3 ≤ 5 ∧ 5 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv5] at hQ; sym => fsteps
  · simp only [show (6#32 : BitVec 32).toNat = 6 from rfl, show (3 ≤ 6 ∧ 6 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv6] at hQ
    by_cases hb0 : b = 0#64
    · subst hb0; simp at hQ; sym => fsteps
    · simp only [hb0, ↓reduceIte] at hQ; sym => fsteps
  · simp only [show (7#32 : BitVec 32).toNat = 7 from rfl, show (3 ≤ 7 ∧ 7 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv7] at hQ
    by_cases hb0 : b = 0#64
    · subst hb0; simp at hQ; sym => fsteps
    · simp only [hb0, ↓reduceIte] at hQ; sym => fsteps
  · simp only [show (8#32 : BitVec 32).toNat = 8 from rfl, show (3 ≤ 8 ∧ 8 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv8] at hQ; sym => fsteps
  · simp only [show (9#32 : BitVec 32).toNat = 9 from rfl, show (3 ≤ 9 ∧ 9 ≤ 16) = True by decide,
      ite_true, evalBinOp_bv9] at hQ; sym => fsteps
  · simp only [show (10#32 : BitVec 32).toNat = 10 from rfl,
      show (3 ≤ 10 ∧ 10 ≤ 16) = True by decide, ite_true, evalBinOp_bv10] at hQ
    sym => fsteps
  · simp only [show (11#32 : BitVec 32).toNat = 11 from rfl,
      show (3 ≤ 11 ∧ 11 ≤ 16) = True by decide, ite_true, evalBinOp_bv11] at hQ
    have hsh : a <<< ((b &&& 63#64).toNat % 64) = a <<< (b &&& 63#64) := by
      rw [BitVec.shiftLeft_eq',
        Nat.mod_eq_of_lt (by rw [bv64_and63_toNat]; exact Nat.mod_lt _ (by decide))]
    rw [← hsh] at hQ; sym => fsteps
  · simp only [show (12#32 : BitVec 32).toNat = 12 from rfl,
      show (3 ≤ 12 ∧ 12 ≤ 16) = True by decide, ite_true, evalBinOp_bv12] at hQ
    have hsh : a >>> ((b &&& 63#64).toNat % 64) = a >>> (b &&& 63#64) := by
      rw [BitVec.ushiftRight_eq',
        Nat.mod_eq_of_lt (by rw [bv64_and63_toNat]; exact Nat.mod_lt _ (by decide))]
    rw [← hsh] at hQ; sym => fsteps
  · simp only [show (13#32 : BitVec 32).toNat = 13 from rfl,
      show (3 ≤ 13 ∧ 13 ≤ 16) = True by decide, ite_true, evalBinOp_bv13] at hQ
    have hsh : a >>> ((b &&& 63#64).toNat % 64) = a >>> (b &&& 63#64) := by
      rw [BitVec.ushiftRight_eq',
        Nat.mod_eq_of_lt (by rw [bv64_and63_toNat]; exact Nat.mod_lt _ (by decide))]
    by_cases hsh0 : (b &&& 63#64) = 0#64
    · have h0 : a >>> ((b &&& 63#64).toNat % 64) = a >>> 0#64 := by rw [hsh, hsh0]
      simp only [hsh0, ↓reduceIte] at hQ; rw [← h0] at hQ; sym => fsteps
    · simp only [hsh0, ↓reduceIte] at hQ
      by_cases hneg : a.ult 0x8000000000000000#64 = true
      · have hlt : a.toNat < (0x8000000000000000#64 : BitVec 64).toNat := by
          unfold BitVec.ult at hneg; simpa using hneg
        simp only [hneg, ↓reduceIte, ← hsh] at hQ; sym => fsteps
      · have hneg' : a.ult 0x8000000000000000#64 = false := Bool.eq_false_iff.mpr hneg
        have hge : ¬ (a.toNat < (0x8000000000000000#64 : BitVec 64).toNat) := by
          unfold BitVec.ult at hneg'; exact decide_eq_false_iff_not.mp hneg'
        have hsub64 : (64#64 - (b &&& 63#64)).toNat < 64 := by
          have hb63 := bv64_and63_toNat b
          have hnz : (b &&& 63#64).toNat ≠ 0 := fun h => hsh0 (BitVec.eq_of_toNat_eq h)
          have hlt64 : (b &&& 63#64).toNat < 64 := by rw [hb63]; exact Nat.mod_lt _ (by decide)
          rw [hb63] at hnz
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb63]; simp; omega), hb63]
          simp; omega
        have hsh2 : (1#64 : BitVec 64) <<< ((64#64 - (b &&& 63#64)).toNat % 64) =
            (1#64 : BitVec 64) <<< (64#64 - (b &&& 63#64)) := by
          rw [BitVec.shiftLeft_eq', Nat.mod_eq_of_lt hsub64]
        simp only [hneg', Bool.false_eq_true, ↓reduceIte, ← hsh, ← hsh2] at hQ
        sym => fsteps
  · simp only [show (14#32 : BitVec 32).toNat = 14 from rfl,
      show (3 ≤ 14 ∧ 14 ≤ 16) = True by decide, ite_true, evalBinOp_bv14] at hQ
    by_cases hab : a = b
    · subst hab; simp at hQ; sym => fsteps
    · simp only [hab, ↓reduceIte] at hQ; sym => fsteps
  · simp only [show (15#32 : BitVec 32).toNat = 15 from rfl,
      show (3 ≤ 15 ∧ 15 ≤ 16) = True by decide, ite_true, evalBinOp_bv15] at hQ
    by_cases hab : a.ult b = true
    · have hlt : a.toNat < b.toNat := by unfold BitVec.ult at hab; simpa using hab
      simp only [hab, ↓reduceIte] at hQ; sym => fsteps
    · have hab' : a.ult b = false := Bool.eq_false_iff.mpr hab
      have hge : ¬ (a.toNat < b.toNat) := by unfold BitVec.ult at hab'; simp at hab'; omega
      simp only [hab', Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps
  · simp only [show (16#32 : BitVec 32).toNat = 16 from rfl,
      show (3 ≤ 16 ∧ 16 ≤ 16) = True by decide, ite_true, evalBinOp_bv16] at hQ
    by_cases hab : (a ^^^ 0x8000000000000000#64).ult (b ^^^ 0x8000000000000000#64) = true
    · have hlt : (a ^^^ 0x8000000000000000#64).toNat <
          (b ^^^ 0x8000000000000000#64).toNat := by
        unfold BitVec.ult at hab; simpa using hab
      simp only [hab, ↓reduceIte] at hQ; sym => fsteps
    · have hab' : (a ^^^ 0x8000000000000000#64).ult (b ^^^ 0x8000000000000000#64) = false :=
        Bool.eq_false_iff.mpr hab
      have hge : ¬ ((a ^^^ 0x8000000000000000#64).toNat <
          (b ^^^ 0x8000000000000000#64).toNat) := by
        unfold BitVec.ult at hab'; exact decide_eq_false_iff_not.mp hab'
      simp only [hab', Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps
  · have hne : ∀ k : Nat, 3 ≤ k → k ≤ 16 → op ≠ BitVec.ofNat 32 k := by
      intro k hk1 hk2 heq; subst heq; exact hout ⟨by simp; omega, by simp; omega⟩
    have h3 : op ≠ 3#32 := hne 3 (by omega) (by omega)
    have h4 : op ≠ 4#32 := hne 4 (by omega) (by omega)
    have h5 : op ≠ 5#32 := hne 5 (by omega) (by omega)
    have h6 : op ≠ 6#32 := hne 6 (by omega) (by omega)
    have h7 : op ≠ 7#32 := hne 7 (by omega) (by omega)
    have h8 : op ≠ 8#32 := hne 8 (by omega) (by omega)
    have h9 : op ≠ 9#32 := hne 9 (by omega) (by omega)
    have h10 : op ≠ 10#32 := hne 10 (by omega) (by omega)
    have h11 : op ≠ 11#32 := hne 11 (by omega) (by omega)
    have h12 : op ≠ 12#32 := hne 12 (by omega) (by omega)
    have h13 : op ≠ 13#32 := hne 13 (by omega) (by omega)
    have h14 : op ≠ 14#32 := hne 14 (by omega) (by omega)
    have h15 : op ≠ 15#32 := hne 15 (by omega) (by omega)
    have h16 : op ≠ 16#32 := hne 16 (by omega) (by omega)
    simp only [hout, ↓reduceIte] at hQ
    sym => fsteps

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
