/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeDecl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Reachability-Preserving `Expr` Constructors for `lk_env_add_quot`
(`SingleFile/UnivLeafQuotSafeExpr`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
providing reach-preserving total-safety WPs and Layer-1 `sfCanonΓL1` lifters (`0` mocks, `0`
`Env.override`) for all 5 `Expr` constructors called by `lkQuotBuild_fns`:
- `lk_expr_mk_bvar`, `lk_expr_mk_sort`, `lk_expr_mk_const`, `lk_expr_mk_app`,
  `lk_expr_mk_forall`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeExpr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsReplaceUpdaters
open Core.ProofsExpr Core.ProofsExprCtors
open Env.Decl Env.Spec
open Kernel FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs
open UnivArenaDriverWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclLeafTotalSafeBase UnivLeafQuotSafeBase UnivLeafQuotSafeCtors UnivLeafQuotSafeDecl
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeExpr leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Pure Bit-Packing, `Expr.Data`, & Region-Split Helpers -/

private theorem lkUnbox_lkBox_small_e {n : Nat} (hsm : n ≤ lkMaxSmallNat) :
    lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  unfold lkMaxSmallNat at hsm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkUnbox lkBox
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h63 : i < 63
  · have hlt1 : 1 + i < 64 := by omega
    simp [hlt1]
  · have hi63 : i = 63 := by omega
    subst hi63
    have hlt63 : n < 2 ^ 63 := by omega
    have hzero : (BitVec.ofNat 64 n).getLsbD 63 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hlt63]
    have h64 : (1#64 : BitVec 64).getLsbD 64 = false := by decide
    simp only [h64, Bool.or_false] at hzero ⊢
    exact hzero.symm

private theorem lkCtorRegion_split9_e {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : off + 9 ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ F) m) :
    ∃ (wd : BitVec 64) (b8 : BitVec 8),
      (cell64 (p + BitVec.ofNat 64 off) wd ⋆
        cell (t := i8) (p + BitVec.ofNat 64 (off + 8)) b8 ⋆
        region (p + BitVec.ofNat 64 (off + 9)) (cap - (off + 9)) ⋆ F) m := by
  obtain ⟨wd, h1⟩ := lkCtorRegion_split8_q (p := p) (off := off) (cap := cap)
    (by omega) hcap hm
  obtain ⟨b8, h2⟩ := region_split_byte_q (m := m) (p := p + BitVec.ofNat 64 (off + 8))
    (n := cap - (off + 8)) (by omega) (by omega) (by framecalc using h1)
  have haddr : p + BitVec.ofNat 64 (off + 8) + 1#64 = p + BitVec.ofNat 64 (off + 9) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [haddr, show cap - (off + 8) - 1 = cap - (off + 9) by omega] at h2
  exact ⟨wd, b8, by framecalc using h2⟩

private theorem lkListLevelHashAcc_eq_e : ∀ (us : List LkLevel) (h : BitVec 64),
    lkLevelListHashAcc h (us.map LkLevel.data) =
      us.foldl (fun acc u => lkMixHash acc (lkLvlDataHash u.data)) h
  | [], _ => rfl
  | _ :: us, _ => lkListLevelHashAcc_eq_e us _

private theorem bv32_or_flags4_e (fl : BitVec 32) (m1 p1 m2 p2 : Bool) :
    ((if p1 then (if m1 then fl ||| 4#32 else fl) ||| 8#32
      else if m1 then fl ||| 4#32 else fl) |||
        (if m2 then 4#32 else 0#32) ||| (if p2 then 8#32 else 0#32)) =
      (fl ||| (if (m1 || m2) then 4#32 else 0#32) ||| (if (p1 || p2) then 8#32 else 0#32)) := by
  cases m1 <;> cases p1 <;> cases m2 <;> cases p2 <;>
    (simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero];
     try (apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_or];
          cases fl.getLsbD i <;> cases (4#32 : BitVec 32).getLsbD i <;>
            cases (8#32 : BitVec 32).getLsbD i <;> rfl))

private theorem lkListLevelFlagsAcc_eq_e : ∀ (us : List LkLevel) (fl : BitVec 32),
    lkLevelListFlagsAcc fl (us.map LkLevel.data) =
      (fl ||| (if us.any (fun u => lkLvlDataHasMVar u.data) then 4#32 else 0#32) |||
        (if us.any (fun u => lkLvlDataHasParam u.data) then 8#32 else 0#32))
  | [], fl => by simp [lkLevelListFlagsAcc]
  | u :: us, fl => by
    simp only [List.map_cons, lkLevelListFlagsAcc, List.any_cons]
    rw [lkListLevelFlagsAcc_eq_e us]
    exact bv32_or_flags4_e fl (lkLvlDataHasMVar u.data) (lkLvlDataHasParam u.data)
      (us.any fun u => lkLvlDataHasMVar u.data) (us.any fun u => lkLvlDataHasParam u.data)

private theorem lkExprConstData_eq_e (nm : LkName) (us : List LkLevel) :
    lkExprMkDataFlags ((lkMixHash 5#64 (lkMixHash nm.hash (lkLevelListHashAcc 7#64
      (us.map LkLevel.data)))).setWidth 32) 0 0 (lkLevelListFlagsAcc 0#32 (us.map LkLevel.data)) =
      (LkExpr.const nm us).data := by
  unfold LkExpr.data lkExprMkData lkListLevelHash
  rw [lkListLevelHashAcc_eq_e, lkListLevelFlagsAcc_eq_e]
  have hfl : (0#32 ||| (if us.any (fun u => lkLvlDataHasMVar u.data) then 4#32 else 0#32) |||
      (if us.any (fun u => lkLvlDataHasParam u.data) then 8#32 else 0#32)) =
      lkExprFlagsWord false false (us.any (fun u => lkLvlDataHasMVar u.data))
        (us.any (fun u => lkLvlDataHasParam u.data)) := by
    unfold lkExprFlagsWord
    cases us.any (fun u => lkLvlDataHasMVar u.data) <;>
      cases us.any (fun u => lkLvlDataHasParam u.data) <;> decide
  rw [hfl]

private theorem lkExprSortData_eq_e (u : LkLevel) :
    let fl1 : BitVec 32 := if lkLvlDataHasMVar u.data then 4#32 else 0#32
    let fl2 : BitVec 32 := if lkLvlDataHasParam u.data then fl1 ||| 8#32 else fl1
    lkExprMkDataFlags ((lkMixHash 11#64 (lkLvlDataHash u.data)).setWidth 32) 0 0 fl2 =
      (LkExpr.sort u).data := by
  dsimp only [LkExpr.data, lkExprMkData, lkExprFlagsWord]
  cases lkLvlDataHasMVar u.data <;> cases lkLvlDataHasParam u.data <;> rfl

private theorem bv64_shift_and1_e (x : BitVec 64) (k : Nat) :
    ((x >>> k &&& 1#64) == 1#64) = x.getLsbD k := by
  have h1 : (x >>> k &&& 1#64) = if x.getLsbD k then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    cases j with
    | zero =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one,
        decide_true, Bool.and_true]
      cases x.getLsbD k <;> simp
    | succ j' =>
      have hj' : (1#64 : BitVec 64).getLsbD (j' + 1) = false := by simp [BitVec.getLsbD_one]
      rw [BitVec.getLsbD_and, hj', Bool.and_false]
      cases x.getLsbD k <;> simp [hj']
  rw [h1]; cases x.getLsbD k <;> decide

private theorem bv64_flags_eq_word_e (d : BitVec 64) :
    ((d >>> (40 : BitVec 64)) &&& 15#64).setWidth 32 =
      lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
  have hf0 : lkDataHasFVar d = d.getLsbD 40 := bv64_shift_and1_e d 40
  have hf1 : lkDataHasExprMVar d = d.getLsbD 41 := bv64_shift_and1_e d 41
  have hf2 : lkDataHasLevelMVar d = d.getLsbD 42 := bv64_shift_and1_e d 42
  have hf3 : lkDataHasLevelParam d = d.getLsbD 43 := bv64_shift_and1_e d 43
  rw [hf0, hf1, hf2, hf3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h4 : i < 4
  · have hlt32 : i < 32 := by omega
    have hlt64 : i < 64 := by omega
    have hk15 : (15#64 : BitVec 64).getLsbD i = true := by
      have : ∀ j : Fin 4, (15#64 : BitVec 64).getLsbD j.val = true := by decide
      exact this ⟨i, h4⟩
    have hL : (((d >>> (40 : BitVec 64)) &&& 15#64).setWidth 32).getLsbD i =
        d.getLsbD (40 + i) := by
      change (((d >>> (40 : Nat)) &&& 15#64).setWidth 32).getLsbD i = d.getLsbD (40 + i)
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        hlt32, decide_true, Bool.true_and, hk15, Bool.and_true]
    rw [hL]
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;>
      (unfold lkExprFlagsWord;
       cases d.getLsbD 40 <;> cases d.getLsbD 41 <;> cases d.getLsbD 42 <;>
         cases d.getLsbD 43 <;> decide)
  · have h15 : (15#64 : BitVec 64).getLsbD i = false := by
      have : ∀ j : Fin 32, 4 ≤ j.val → (15#64 : BitVec 64).getLsbD j.val = false := by decide
      exact this ⟨i, hi⟩ (by dsimp only; omega)
    have hL : (((d >>> (40 : BitVec 64)) &&& 15#64).setWidth 32).getLsbD i = false := by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, h15, Bool.and_false, hi,
        decide_true]
    have hR : (lkExprFlagsWord (d.getLsbD 40) (d.getLsbD 41) (d.getLsbD 42)
        (d.getLsbD 43)).getLsbD i = false := by
      have hall : ∀ (a b c e : Bool) (j : Fin 32), 4 ≤ j.val →
          (lkExprFlagsWord a b c e).getLsbD j.val = false := by decide
      exact hall _ _ _ _ ⟨i, hi⟩ (by dsimp only; omega)
    rw [hL, hR]

private theorem lkDataHas_or_e (a b : BitVec 64) :
    lkDataHasFVar (a ||| b) = (lkDataHasFVar a || lkDataHasFVar b) ∧
    lkDataHasExprMVar (a ||| b) = (lkDataHasExprMVar a || lkDataHasExprMVar b) ∧
    lkDataHasLevelMVar (a ||| b) = (lkDataHasLevelMVar a || lkDataHasLevelMVar b) ∧
    lkDataHasLevelParam (a ||| b) = (lkDataHasLevelParam a || lkDataHasLevelParam b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lkDataHasFVar; change (((a ||| b) >>> (40 : Nat) &&& 1#64) == 1#64) = _
    rw [bv64_shift_and1_e (a ||| b) 40, BitVec.getLsbD_or,
      ← bv64_shift_and1_e a 40, ← bv64_shift_and1_e b 40]
  · unfold lkDataHasExprMVar; change (((a ||| b) >>> (41 : Nat) &&& 1#64) == 1#64) = _
    rw [bv64_shift_and1_e (a ||| b) 41, BitVec.getLsbD_or,
      ← bv64_shift_and1_e a 41, ← bv64_shift_and1_e b 41]
  · unfold lkDataHasLevelMVar; change (((a ||| b) >>> (42 : Nat) &&& 1#64) == 1#64) = _
    rw [bv64_shift_and1_e (a ||| b) 42, BitVec.getLsbD_or,
      ← bv64_shift_and1_e a 42, ← bv64_shift_and1_e b 42]
  · unfold lkDataHasLevelParam; change (((a ||| b) >>> (43 : Nat) &&& 1#64) == 1#64) = _
    rw [bv64_shift_and1_e (a ||| b) 43, BitVec.getLsbD_or,
      ← bv64_shift_and1_e a 43, ← bv64_shift_and1_e b 43]

private theorem lkExprForallData_eq_e (nm : LkName) (ty bd : LkExpr) (bi : LkBinderInfo) :
    lkExprMkDataFlags (lkMixHash32 (lkMixHash32 31#32 (ty.data.setWidth 32)) (bd.data.setWidth 32))
      (Nat.max (lkDataLooseBVarRange ty.data) (lkDataLooseBVarRange bd.data - 1))
      (Nat.max (lkDataApproxDepth ty.data) (lkDataApproxDepth bd.data) + 1)
      (((ty.data ||| bd.data) >>> (40 : BitVec 64) &&& 15#64).setWidth 32) =
      (LkExpr.forallE nm ty bd bi).data := by
  dsimp only [LkExpr.data, lkExprMkData]
  rw [bv64_flags_eq_word_e (ty.data ||| bd.data)]
  have hor := lkDataHas_or_e ty.data bd.data
  rw [hor.1, hor.2.1, hor.2.2.1, hor.2.2.2]
  have h15 : ∀ (a b c d : Bool), (lkExprFlagsWord a b c d &&& 15#32) = lkExprFlagsWord a b c d := by
    decide
  unfold lkExprMkDataFlags; rw [h15]; rfl

private theorem list_realizes_level_forget_e {H : LkHeapMap} :
    ∀ {us : List LkLevel} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty
        (fun u q => LiveLevelIn H q u ∧ u.DepthBounded) us p →
      LkListRealizes H LkPersistMap.empty (fun u q => LiveLevelIn H q u) us p ∧
        ∀ u ∈ us, u.DepthBounded
  | [], _, h => ⟨h, fun _ hm => by cases hm⟩
  | _ :: _, _, ⟨hd, tl, hc, hhd, htl⟩ =>
    let ⟨htlR, htlD⟩ := list_realizes_level_forget_e htl
    ⟨⟨hd, tl, hc, hhd.1, htlR⟩, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm; exact hhd.2; exact htlD x hm⟩

private theorem bi_toU8_eq_and3_e (bi : BitVec 32) :
    (univDecBinderInfo (bi.toNat % 4)).toU8.toNat.toUInt8.toBitVec =
      (bi &&& 3#32).setWidth 8 := by
  have hm : bi.toNat % 4 = 0 ∨ bi.toNat % 4 = 1 ∨ bi.toNat % 4 = 2 ∨ bi.toNat % 4 = 3 := by omega
  have hand : (bi &&& 3#32).toNat = bi.toNat % 4 := by
    rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hand]
  rcases hm with h | h | h | h <;> rw [h] <;> decide

/-! ## 2. Real-C0 Reach-Preserving WPs for All 5 `Expr` Constructors -/

theorem lk_expr_mk_bvar_reach_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ReachSpec (fun a b =>
        ∃ n, a = .nat n ∧ b = .expr (.bvar n)) xs m Q X →
      Func.wp Γ lk_expr_mk_bvar.body xs m Q X := by
  dsimp [lk_expr_mk_bvar]
  rintro ⟨rt, idx, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨nVal, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  unfold Func.wp lk_expr_mk_bvar_body
  by_cases hsc : isTaggedScalar idx = false
  · have hand0 : (idx &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq idx).mp hsc
    sym => fsteps_nogrp; ftactic => exact lkDecReach_1_wp hDec hm hoom
  · have hscT : isTaggedScalar idx = true := by cases h : isTaggedScalar idx <;> simp_all
    have handNe : (idx &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne idx).mp hscT
    have hnEq : (idx >>> (1 : BitVec 64)).toNat = nVal := by
      rcases hd1.2 with (⟨hsm, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, hns, _⟩
      · have h := congrArg BitVec.toNat (lkUnbox_lkBox_small_e hsm)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hsm; omega)] at h
        exact h
      · obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
        have hns := (w.objWf idx o (Or.inl ho)).2.1; rw [hscT] at hns; cases hns
      · rw [hscT] at hns; cases hns
    by_cases hge : lkExprMaxBvr ≤ nVal
    · have hule : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = true := by
        unfold BitVec.ule; rw [hnEq]; unfold lkExprMaxBvr at hge; simp [hge]
      sym => fsteps; tactic =>
        exact hoom (H, raw) (bagSingle idx) m (DecodeModel.PreservesRoots.refl _ _)
          (LkHeapLeOn.refl _ H) hm
    · have hlt : nVal < lkExprMaxBvr := by omega
      have hule : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = false := by
        unfold BitVec.ule; rw [hnEq]; unfold lkExprMaxBvr at hlt
        simp [show ¬ 1048575 ≤ nVal by omega]
      obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
      dsimp only at w hrl hnd hrc hwmem
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
          have hivEq : idx >>> (1 : BitVec 64) = BitVec.ofNat 64 nVal :=
            BitVec.eq_of_toNat_eq (by rw [hnEq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hlt; omega)])
          have hadd1 : ((idx >>> (1 : BitVec 64)) + 1#64).toNat = nVal + 1 := by
            rw [BitVec.toNat_add, hnEq, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hlt; omega)]
          have hdata_eq : lkExprMkDataFlags ((lkMixHash 7#64 (idx >>> (1 : BitVec 64))).setWidth 32)
              ((idx >>> (1 : BitVec 64)) + 1#64).toNat 0 0#32 = (LkExpr.bvar nVal).data := by
            rw [hadd1, hivEq]; rfl
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
            by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
               dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
            fun p m1' hres => ?_⟩
          rcases hres with ⟨rfl, _, hm1⟩ |
            ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
          · sym => fsteps; tactic =>
              have hm1' : (w.mem ⋆ R) m1' := by
                dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
              exact hoom (H, raw) (bagSingle idx) m1' (DecodeModel.PreservesRoots.refl _ _)
                (LkHeapLeOn.refl _ H) (sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1')
          · have hcap24 : 24 ≤ cap := hal_le
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 16) (cap := cap)
              (by omega) (by omega)
              (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
            simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64,
              sep_emp] at hm2
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
                fun m2' hm3 => ?_⟩
              rw [add_off_q p 0 8#64 (by decide)] at hm3
              apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
              refine ⟨wd, _, by rw [add_u8_q p 8 16#64 (by decide)]; framecalc using hm3,
                fun m3' hm4 => ?_⟩
              rw [add_u8_q p 8 16#64 (by decide)] at hm4
              have hbag : bagAdd (bagOfPtrList [idx]) rest = bagAdd (bagSingle idx) rest := by
                funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
              have hscLen : (scalarToBytes i64 (LkExpr.bvar nVal).data).length = 8 :=
                scalarToBytes_length i64 _
              have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [idx]) (objs := [idx])
                (sc := scalarToBytes i64 (LkExpr.bvar nVal).data) (tag := 0) (cap := cap) w
                (hbag ▸ hrl) hnd (hbag ▸ hrc) (by decide) (by simp [lkMaxCtorNumObjs])
                (by rw [hscLen]; decide) hp_ne hp_ns hp_al
                (by rw [List.length_singleton, hscLen]; exact hal_le)
                hnone (fun _ _ _ => rfl)
                (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
                (by
                  simp only [List.length_singleton, hscLen, array64, sep_emp,
                    bytes_scalarToBytes_i64_q]
                  rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
                    show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                    show 8 + 1 * 8 + 8 = 24 by decide, ← hdata_eq]
                  framecalc using hm4)
              have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
                ⟨hp_ne, idx, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2, hlt⟩ hres.2.2.2
              clear hok hoom; sym => fsteps

theorem lk_expr_mk_sort_reach_wp (Γ : Env)
    (hLH : Γ.Has "lk_level_hash" lkLevelHashSpec)
    (hLM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec)
    (hLP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ReachSpec (fun a b =>
        ∃ u, a = .level u ∧ b = .expr (.sort u)) xs m Q X →
      Func.wp Γ lk_expr_mk_sort.body xs m Q X := by
  dsimp [lk_expr_mk_sort]
  rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨uM, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hAtU := lkDecodeInv_levelDataAt hm hd1.2.1
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  let fl1 : BitVec 32 := if lkLvlDataHasMVar uM.data then 4#32 else 0#32
  let fl2 : BitVec 32 := if lkLvlDataHasParam uM.data then fl1 ||| 8#32 else fl1
  unfold Func.wp lk_expr_mk_sort_body
  apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLevelHashSpec]
  refine lkLevelDataSpec_of_at hAtU ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m0 => v = fl1 ∧ m = m0) ?_ ?_
    · rintro _J1 vfl1 _ ⟨rfl, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m0 => v = fl2 ∧ m = m0) ?_ ?_
      · rintro _J2 vfl2 _ ⟨rfl, rfl⟩
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
        have hdata_eq : lkExprMkDataFlags ((lkMixHash 11#64
          (lkLvlDataHash uM.data)).setWidth 32) 0 0 fl2 = (LkExpr.sort uM).data :=
          lkExprSortData_eq_e uM
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
          by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
             dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
          fun p m1' hres => ?_⟩
        rcases hres with ⟨rfl, _, hm1⟩ |
          ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            refine lkDecReach_1_wp hDec ?_ hoom
            have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
            exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
        · have hcap24 : 24 ≤ cap := hal_le
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 16) (cap := cap)
            (by omega) (by omega)
            (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
          simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64,
            sep_emp] at hm2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
              fun m2' hm3 => ?_⟩
            rw [add_off_q p 0 8#64 (by decide)] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, _, by rw [add_u8_q p 8 16#64 (by decide)]; framecalc using hm3,
              fun m3' hm4 => ?_⟩
            rw [add_u8_q p 8 16#64 (by decide)] at hm4
            have hbag : bagAdd (bagOfPtrList [u]) rest = bagAdd (bagSingle u) rest := by
              funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
            have hscLen : (scalarToBytes i64 (LkExpr.sort uM).data).length = 8 :=
              scalarToBytes_length i64 _
            have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [u]) (objs := [u])
              (sc := scalarToBytes i64 (LkExpr.sort uM).data) (tag := 3) (cap := cap) w
              (hbag ▸ hrl) hnd (hbag ▸ hrc) (by decide) (by simp [lkMaxCtorNumObjs])
              (by rw [hscLen]; decide) hp_ne hp_ns hp_al
              (by rw [List.length_singleton, hscLen]; exact hal_le)
              hnone (fun _ _ _ => rfl)
              (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
              (by
                simp only [List.length_singleton, hscLen, array64, sep_emp,
                  bytes_scalarToBytes_i64_q]
                rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
                  show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                  show 8 + 1 * 8 + 8 = 24 by decide, ← hdata_eq]
                framecalc using hm4)
            have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
              ⟨hp_ne, u, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2.1, hd1.2.2⟩ hres.2.2.2
            clear hok hoom; sym => fsteps
      · intro _J2 _hJ2
        apply wp_call_of_spec; apply hLP; dsimp only [vals, Arg.val, lkLevelHasParamSpec]
        refine lkLevelDataSpec_of_at hAtU ?_
        cases hlp : lkLvlDataHasParam uM.data <;>
          (sym => fsteps; tactic => exact ⟨by dsimp only [fl2]; simp [hlp], rfl⟩)
    · intro _J1 _hJ1
      apply wp_call_of_spec; apply hLM; dsimp only [vals, Arg.val, lkLevelHasMVarSpec]
      refine lkLevelDataSpec_of_at hAtU ?_
      cases hlm : lkLvlDataHasMVar uM.data <;>
        (sym => fsteps; tactic => exact ⟨by dsimp only [fl1]; simp [hlm], rfl⟩)

theorem lk_expr_mk_const_reach_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec)
    (hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ReachSpec (fun a b c =>
        ∃ nm ls, a = .name nm ∧ b = .levelList ls ∧ c = .expr (.const nm ls)) xs m Q X →
      Func.wp Γ lk_expr_mk_const.body xs m Q X := by
  dsimp [lk_expr_mk_const]
  rintro ⟨rt, nmP, usP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨nm, us, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  have hLLAt := lkDecodeInv_levelListMemAt hm hd2.2
  obtain ⟨_, hUsDb⟩ := list_realizes_level_forget_e hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_const_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hLLH; dsimp only [vals, Arg.val, lkListLevelHashSpec]
  refine ⟨us.map LkLevel.data, hLLAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLLF; dsimp only [vals, Arg.val, lkListLevelFlagsSpec]
    refine ⟨us.map LkLevel.data, hLLAt, ?_⟩
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    have hdata_eq := lkExprConstData_eq_e nm us
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m1' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine lkDecReach_2_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · have hcap32 : 32 ≤ cap := hal_le
      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 24) (cap := cap)
        (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
      simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64, sep_emp,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
          fun m2' hm3 => ?_⟩
        rw [add_off_q p 0 8#64 (by decide)] at hm3
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm3,
          fun m3' hm4 => ?_⟩
        rw [add_off_q p 1 16#64 (by decide)] at hm4
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, _, by rw [add_u8_q p 16 24#64 (by decide)]; framecalc using hm4,
          fun m4' hm5 => ?_⟩
        rw [add_u8_q p 16 24#64 (by decide)] at hm5
        have hbag : bagAdd (bagOfPtrList [nmP, usP]) rest =
            bagAdd (bagSingle nmP) (bagAdd (bagSingle usP) rest) := by
          funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
        have hscLen : (scalarToBytes i64 (LkExpr.const nm us).data).length = 8 :=
          scalarToBytes_length i64 _
        have hres := lkDecodeInv_alloc_ctor (m' := m4') (consumed := [nmP, usP])
          (objs := [nmP, usP]) (sc := scalarToBytes i64 (LkExpr.const nm us).data)
          (tag := 4) (cap := cap) w (hbag ▸ hrl) hnd (hbag ▸ hrc) (by decide)
          (by simp [lkMaxCtorNumObjs]) (by rw [hscLen]; decide) hp_ne hp_ns hp_al
          (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
          hnone (fun _ _ _ => rfl)
          (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact lkDecodeDen_liveAt hd1.2
            · exact lkDecodeDen_liveAt hd2.2)
          (by
            simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
              bytes_scalarToBytes_i64_q, BitVec.add_assoc,
              show (8#64 : BitVec 64) + 8 = 16#64 by decide]
            rw [show (0 : Nat) + 1 + 1 = 2 from rfl,
              show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
              show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
              show 8 + 2 * 8 + 8 = 32 by decide, ← hdata_eq]
            framecalc using hm5)
        have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
          ⟨hp_ne, nmP, usP, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2,
            (list_realizes_level_forget_e (lkDecodeDenNz_mono hres.2.1 hd2).2).1, hUsDb⟩
          hres.2.2.2
        clear hok hoom; sym => fsteps

theorem lk_expr_mk_app_reach_wp (Γ : Env)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hAppD : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ReachSpec (fun a b c =>
        ∃ f e, a = .expr f ∧ b = .expr e ∧ c = .expr (.app f e)) xs m Q X →
      Func.wp Γ lk_expr_mk_app.body xs m Q X := by
  dsimp [lk_expr_mk_app]
  rintro ⟨rt, fP, aP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨fM, aM, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  obtain ⟨fHdr, Ff, hmF⟩ := lkDecodeInv_exprObjDataAt hm hd1.2
  obtain ⟨aHdr, Fa, hmA⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_app_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨fHdr, fM.data, Ff, hmF, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨aHdr, aM.data, Fa, hmA, ?_⟩
  apply wp_call_of_spec; apply hAppD; dsimp only [vals, Arg.val, lkExprMkAppDataSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecReach_2_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap32 : 32 ≤ cap := hal_le
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 24) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
    simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64, sep_emp,
      BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
        fun m2' hm3 => ?_⟩
      rw [add_off_q p 0 8#64 (by decide)] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm3,
        fun m3' hm4 => ?_⟩
      rw [add_off_q p 1 16#64 (by decide)] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, _, by rw [add_u8_q p 16 24#64 (by decide)]; framecalc using hm4,
        fun m4' hm5 => ?_⟩
      rw [add_u8_q p 16 24#64 (by decide)] at hm5
      have hbag : bagAdd (bagOfPtrList [fP, aP]) rest =
          bagAdd (bagSingle fP) (bagAdd (bagSingle aP) rest) := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hscLen : (scalarToBytes i64 (LkExpr.app fM aM).data).length = 8 :=
        scalarToBytes_length i64 _
      have hres := lkDecodeInv_alloc_ctor (m' := m4') (consumed := [fP, aP]) (objs := [fP, aP])
        (sc := scalarToBytes i64 (LkExpr.app fM aM).data) (tag := 5) (cap := cap) w
        (hbag ▸ hrl) hnd (hbag ▸ hrc) (by decide) (by simp [lkMaxCtorNumObjs])
        (by rw [hscLen]; decide) hp_ne hp_ns hp_al
        (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
        hnone (fun _ _ _ => rfl)
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact lkDecodeDen_liveAt hd1.2
          · exact lkDecodeDen_liveAt hd2.2)
        (by
          simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
            bytes_scalarToBytes_i64_q, BitVec.add_assoc,
            show (8#64 : BitVec 64) + 8 = 16#64 by decide]
          rw [show (0 : Nat) + 1 + 1 = 2 from rfl,
            show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
            show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
            show 8 + 2 * 8 + 8 = 32 by decide]
          dsimp only [LkExpr.data]; framecalc using hm5)
      have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
        ⟨hp_ne, fP, aP, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2,
          (lkDecodeDenNz_mono hres.2.1 hd2).2⟩ hres.2.2.2
      clear hok hoom; sym => fsteps

theorem lk_expr_mk_forall_reach_wp (Γ : Env)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkCtor3U32ReachSpec (fun a b c bi0 out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.forallE nm ty bd (univDecBinderInfo (bi0.toNat % 4)))) xs m Q X →
      Func.wp Γ lk_expr_mk_forall.body xs m Q X := by
  dsimp [lk_expr_mk_forall]
  rintro ⟨rt, nmP, tyP, bdP, bi, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨nm, tyM, bdM, rfl, rfl, rfl, rfl⟩,
      hd1, hd2, hd3, hm, hoom, hok⟩
  obtain ⟨tHdr, Ft, hmT⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨bHdr, Fb, hmB⟩ := lkDecodeInv_exprObjDataAt hm hd3.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  let td := tyM.data; let bd := bdM.data
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbb_tn : bbBv.toNat = lkDataLooseBVarRange bd - 1 := by
    dsimp only [bbBv, lkDataLooseBVarRange]
    change (if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64
      else 0#64).toNat = (bd >>> (44 : BitVec 64)).toNat - 1
    by_cases hp : 0 < (bd >>> (44 : BitVec 64)).toNat
    · rw [ite_eq_left hp, BitVec.toNat_sub_of_le (by
        show (1#64 : BitVec 64).toNat ≤ (bd >>> (44 : BitVec 64)).toNat
        have : (1#64 : BitVec 64).toNat = 1 := rfl; omega)]
      rfl
    · rw [ite_eq_right hp]; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    rw [← hbb_tn]; dsimp only [bvrBv, lkDataLooseBVarRange]
    change (if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64)
      else bbBv).toNat = Nat.max (td >>> (44 : BitVec 64)).toNat bbBv.toNat
    by_cases hlt : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
    · rw [ite_eq_left hlt]; simp only [Nat.max_def]; split <;> omega
    · rw [ite_eq_right hlt]; simp only [Nat.max_def]; split <;> omega
  have htdd_tn : tdd.toNat = lkDataApproxDepth td := by
    dsimp only [tdd, lkDataApproxDepth]
    have hlt : ((td >>> (32 : BitVec 64)) &&& 255#64).toNat < 256 := by
      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; rfl
  have hbdd_tn : bdd.toNat = lkDataApproxDepth bd := by
    dsimp only [bdd, lkDataApproxDepth]
    have hlt : ((bd >>> (32 : BitVec 64)) &&& 255#64).toNat < 256 := by
      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 : lkDataApproxDepth td < 256 := by
      dsimp only [lkDataApproxDepth]
      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hlt2 : lkDataApproxDepth bd < 256 := by
      dsimp only [lkDataApproxDepth]
      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hmd : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv]; by_cases hlt : bdd.toNat < tdd.toNat
      · rw [ite_eq_left hlt, htdd_tn]; rw [htdd_tn, hbdd_tn] at hlt
        simp only [Nat.max_def]; split <;> omega
      · rw [ite_eq_right hlt, hbdd_tn]; rw [htdd_tn, hbdd_tn] at hlt
        simp only [Nat.max_def]; split <;> omega
    rw [BitVec.toNat_add, hmd, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  let outE : LkExpr := .forallE nm tyM bdM (univDecBinderInfo (bi.toNat % 4))
  unfold Func.wp lk_expr_mk_forall_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
        · rintro _J1 vbb _ ⟨rfl, rfl⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
          · rintro _J2 vbvr _ ⟨rfl, rfl⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
              · rintro _J3 vmd _ ⟨rfl, rfl⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
                  apply wp_call_of_spec; apply hAlloc
                  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                  rw [ite_eq_right
                    (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
                    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
                       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
                    fun p m1' hres => ?_⟩
                  rcases hres with ⟨rfl, _, hm1⟩ |
                    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
                  · sym => fsteps_nogrp; ftactic =>
                      refine lkDecReach_3_wp hDec ?_ hoom
                      have hm1' : (w.mem ⋆ R) m1' := by
                        dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
                      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
                  · have hcap48 : 48 ≤ cap := hal_le
                    obtain ⟨wd, b8, hm2⟩ := lkCtorRegion_split9_e (p := p) (off := 32) (cap := cap)
                      (by omega) (by omega)
                      (by framecalc using hm1 : (region (p + 32#64) (cap - 32) ⋆ _) m1')
                    simp only [show (3 : BitVec 32).toNat = 3 from rfl, List.replicate, array64,
                      sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                      show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
                        fun m2' hm3 => ?_⟩
                      rw [add_off_q p 0 8#64 (by decide)] at hm3
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm3,
                        fun m3' hm4 => ?_⟩
                      rw [add_off_q p 1 16#64 (by decide)] at hm4
                      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                      refine ⟨1#64, _, by rw [add_off_q p 2 24#64 (by decide)]; framecalc using hm4,
                        fun m4' hm5 => ?_⟩
                      rw [add_off_q p 2 24#64 (by decide)] at hm5
                      apply wp_call_of_spec; apply hSetU64
                      dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                      refine ⟨wd, _, by rw [add_u8_q p 24 32#64 (by decide)]; framecalc using hm5,
                        fun m5' hm6 => ?_⟩
                      rw [add_u8_q p 24 32#64 (by decide)] at hm6
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSetU8
                        dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                        refine ⟨b8, _, by rw [add_u8_q p 32 40#64 (by decide)]; framecalc using hm6,
                          fun m6' hm7 => ?_⟩
                        rw [add_u8_q p 32 40#64 (by decide)] at hm7
                        have hdata_eq :
                            lkExprMkDataFlags
                              (lkMixHash32 (lkMixHash32 31#32 (td.setWidth 32)) (bd.setWidth 32))
                              bvrBv.toNat (mdBv + 1#32).toNat
                              (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth 32) =
                            outE.data := by
                          rw [hbvr_tn, hdp_tn]
                          exact lkExprForallData_eq_e nm tyM bdM _
                        let biByte := (univDecBinderInfo (bi.toNat % 4)).toU8.toNat.toUInt8
                        have hbiCell : cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) =
                            bytes (p + 40#64) [biByte] := by
                          rw [univ_bytes_singleton_eq_cell]; congr 1
                          exact (bi_toU8_eq_and3_e bi).symm
                        have hbag : bagAdd (bagOfPtrList [nmP, tyP, bdP]) rest =
                            bagAdd (bagSingle nmP) (bagAdd (bagSingle tyP)
                              (bagAdd (bagSingle bdP) rest)) := by
                          funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
                        have hsl8 : (scalarToBytes i64 outE.data).length = 8 :=
                          scalarToBytes_length i64 _
                        have hscLen : (scalarToBytes i64 outE.data ++ [biByte]).length = 9 := by
                          rw [List.length_append, hsl8]; rfl
                        have hres := lkDecodeInv_alloc_ctor (m' := m6')
                          (consumed := [nmP, tyP, bdP]) (objs := [nmP, tyP, bdP])
                          (sc := scalarToBytes i64 outE.data ++ [biByte]) (tag := 7) (cap := cap) w
                          (hbag ▸ hrl) hnd (hbag ▸ hrc) (by decide) (by simp [lkMaxCtorNumObjs])
                          (by rw [hscLen]; decide) hp_ne hp_ns hp_al
                          (by rw [List.length_cons, List.length_cons, List.length_singleton,
                            hscLen]; exact hal_le)
                          hnone (fun _ _ _ => rfl)
                          (fun c hc => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            rcases hc with rfl | rfl | rfl
                            · exact lkDecodeDen_liveAt hd1.2
                            · exact lkDecodeDen_liveAt hd2.2
                            · exact lkDecodeDen_liveAt hd3.2)
                          (by
                            simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
                              BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                              show (16#64 : BitVec 64) + 8 = 24#64 by decide]
                            rw [show (0 : Nat) + 1 + 1 + 1 = 3 from rfl,
                              show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide,
                              show BitVec.ofNat 64 (8 + 3 * 8 + 9) = 41#64 by decide,
                              show 8 + 3 * 8 + 9 = 41 by decide]
                            rw [univ_bytes_split_at (p + 32#64) _ 8 (by rw [hscLen]; decide)
                              (by rw [hscLen]; decide),
                              List.take_left' hsl8, List.drop_left' hsl8,
                              bytes_scalarToBytes_i64_q, BitVec.add_assoc,
                              show (32#64 : BitVec 64) + 8#64 = 40#64 by decide, ← hbiCell,
                              ← hdata_eq]
                            framecalc using hm7)
                        have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
                          ⟨hp_ne, nmP, tyP, bdP, hres.2.2.1,
                            (lkDecodeDenNz_mono hres.2.1 hd1).2,
                            (lkDecodeDenNz_mono hres.2.1 hd2).2,
                            (lkDecodeDenNz_mono hres.2.1 hd3).2⟩ hres.2.2.2
                        clear hok hoom; sym => fsteps
              · intro _J3 _hJ3; by_cases hcmp3 : bdd.toNat < tdd.toNat
                · have hgt : bdd.ult tdd = true := by
                    change decide _ = true; exact decide_eq_true hcmp3
                  have hbv : tdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hcmp3]
                  sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                · have hgt : bdd.ult tdd = false := by
                    change decide _ = false; exact decide_eq_false hcmp3
                  have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hcmp3]
                  sym => fsteps; tactic => exact ⟨hbv, rfl⟩
          · intro _J2 _hJ2; by_cases hcmp2 : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
            · have hgt : bbBv.ult (td >>> (44 : BitVec 64)) = true := by
                change decide _ = true; exact decide_eq_true hcmp2
              have hbv : td >>> (44 : BitVec 64) = bvrBv := by
                dsimp only [bvrBv]; rw [ite_eq_left hcmp2]
              sym => fsteps; tactic => exact ⟨hbv, rfl⟩
            · have hgt : bbBv.ult (td >>> (44 : BitVec 64)) = false := by
                change decide _ = false; exact decide_eq_false hcmp2
              have hbv : bbBv = bvrBv := by dsimp only [bvrBv]; rw [ite_eq_right hcmp2]
              sym => fsteps; tactic => exact ⟨hbv, rfl⟩
        · intro _J1 _hJ1; by_cases hcmp1 : 0 < (bd >>> (44 : BitVec 64)).toNat
          · have hgt : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
              change decide _ = true; exact decide_eq_true hcmp1
            have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
              dsimp only [bbBv]; rw [ite_eq_left hcmp1]
            sym => fsteps; tactic => exact ⟨hbv, rfl⟩
          · have hgt : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
              change decide _ = false; exact decide_eq_false hcmp1
            have hbv : 0#64 = bbBv := by dsimp only [bbBv]; rw [ite_eq_right hcmp1]
            sym => fsteps; tactic => exact ⟨hbv, rfl⟩

/-! ## 3. Layer-1 `sfCanonΓL1` Lifters for All 5 `Expr` Constructors -/

theorem sfCanonΓL1_has_mix_hash32_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mix_hash32" lkMixHash32Spec :=
  sfCanonΓL1_has_db_extra_q ro hnd 25 (by decide) lk_mix_hash32 rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_level_hash_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_hash" lkLevelHashSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 36 (by decide) lk_level_hash rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_level_has_mvar_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_has_mvar" lkLevelHasMVarSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 37 (by decide) lk_level_has_mvar rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_level_has_param_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_has_param" lkLevelHasParamSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 38 (by decide) lk_level_has_param rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_list_level_hash_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_level_hash" lkListLevelHashSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 39 (by decide) lk_list_level_hash rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_list_level_flags_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_level_flags" lkListLevelFlagsSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 40 (by decide) lk_list_level_flags rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_expr_mk_data_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_data" lkExprMkDataSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 41 (by decide) lk_expr_mk_data rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_expr_mk_app_data_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app_data" lkExprMkAppDataSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 42 (by decide) lk_expr_mk_app_data rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_expr_mk_bvar_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_bvar"
      (lkCtor1ReachSpec (fun a b => ∃ n, a = .nat n ∧ b = .expr (.bvar n))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_mix_hash") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_expr_mk_bvar] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_data" || f.name == "lk_expr_mk_bvar") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_expr_mk_data] ++ [lk_expr_mk_bvar]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_expr_mk_data]) (f := lk_expr_mk_bvar)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_expr_mk_bvar_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_bvar_reach_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_mix_hash ro hnd) (sfCanonΓL1_has_expr_mk_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_ctor_set ro hnd)
      (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_mk_sort_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_sort"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .expr (.sort u))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_mix_hash") rfl
  have hL : List.Sublist [lk_level_hash, lk_level_has_mvar, lk_level_has_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_hash" || f.name == "lk_level_has_mvar" ||
      f.name == "lk_level_has_param") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_expr_mk_sort] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_data" || f.name == "lk_expr_mk_sort") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_hash, lk_level_has_mvar, lk_level_has_param, lk_expr_mk_data] ++
      [lk_expr_mk_sort]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN hL hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_hash, lk_level_has_mvar, lk_level_has_param, lk_expr_mk_data])
    (f := lk_expr_mk_sort) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_expr_mk_sort_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_sort_reach_wp _ (sfCanonΓL1_has_level_hash_q ro hnd)
      (sfCanonΓL1_has_level_has_mvar_q ro hnd) (sfCanonΓL1_has_level_has_param_q ro hnd)
      (sfCanonΓL1_has_mix_hash ro hnd) (sfCanonΓL1_has_expr_mk_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_mk_const_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_const"
      (lkCtor2ReachSpec (fun a b c =>
        ∃ nm ls, a = .name nm ∧ b = .levelList ls ∧ c = .expr (.const nm ls))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash, lk_name_hash] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_mix_hash" || f.name == "lk_name_hash") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_list_level_hash, lk_list_level_flags,
      lk_expr_mk_const] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_data" || f.name == "lk_list_level_hash" ||
      f.name == "lk_list_level_flags" || f.name == "lk_expr_mk_const") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_name_hash, lk_expr_mk_data, lk_list_level_hash, lk_list_level_flags] ++
      [lk_expr_mk_const]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_name_hash, lk_expr_mk_data, lk_list_level_hash, lk_list_level_flags])
    (f := lk_expr_mk_const) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_expr_mk_const_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_const_reach_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_list_level_hash_q ro hnd) (sfCanonΓL1_has_list_level_flags_q ro hnd)
      (sfCanonΓL1_has_mix_hash ro hnd) (sfCanonΓL1_has_expr_mk_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_mk_app_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app"
      (lkCtor2ReachSpec (fun a b c =>
        ∃ f e, a = .expr f ∧ b = .expr e ∧ c = .expr (.app f e))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set" ||
      f.name == "lk_ctor_set_uint64" || f.name == "lk_expr_data") rfl
  have hE : List.Sublist [lk_expr_mk_app_data, lk_expr_mk_app] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_app_data" || f.name == "lk_expr_mk_app") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_expr_data, lk_expr_mk_app_data] ++ [lk_expr_mk_app]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      hE (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_expr_data, lk_expr_mk_app_data]) (f := lk_expr_mk_app)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_expr_mk_app_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_app_reach_wp _ (sfCanonΓL1_has_expr_data ro hnd)
      (sfCanonΓL1_has_expr_mk_app_data_q ro hnd) (sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (sfCanonΓL1_has_dec_reach ro hnd) (sfCanonΓL1_has_ctor_set ro hnd)
      (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_expr_mk_forall_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_forall"
      (lkCtor3U32ReachSpec (fun a b c bi0 out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.forallE nm ty bd (univDecBinderInfo (bi0.toNat % 4))))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8,
      lk_ctor_set_uint64, lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set" ||
      f.name == "lk_ctor_set_uint8" || f.name == "lk_ctor_set_uint64" ||
      f.name == "lk_expr_data") rfl
  have hN : List.Sublist [lk_mix_hash32] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_mix_hash32") rfl
  have hE : List.Sublist [lk_expr_mk_data, lk_expr_mk_forall] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_mk_data" || f.name == "lk_expr_mk_forall") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8,
      lk_ctor_set_uint64, lk_expr_data, lk_mix_hash32, lk_expr_mk_data] ++
      [lk_expr_mk_forall]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8,
      lk_ctor_set_uint64, lk_expr_data, lk_mix_hash32, lk_expr_mk_data])
    (f := lk_expr_mk_forall) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_expr_mk_forall_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_mk_forall_reach_wp _ (sfCanonΓL1_has_expr_data ro hnd)
      (sfCanonΓL1_has_mix_hash32_q ro hnd) (sfCanonΓL1_has_expr_mk_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd)
      (sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs)

end

#assert_std3 lk_expr_mk_bvar_reach_wp
#assert_std3 lk_expr_mk_sort_reach_wp
#assert_std3 lk_expr_mk_const_reach_wp
#assert_std3 lk_expr_mk_app_reach_wp
#assert_std3 lk_expr_mk_forall_reach_wp
#assert_std3 sfCanonΓL1_has_mix_hash32_q
#assert_std3 sfCanonΓL1_has_level_hash_q
#assert_std3 sfCanonΓL1_has_level_has_mvar_q
#assert_std3 sfCanonΓL1_has_level_has_param_q
#assert_std3 sfCanonΓL1_has_list_level_hash_q
#assert_std3 sfCanonΓL1_has_list_level_flags_q
#assert_std3 sfCanonΓL1_has_expr_mk_data_q
#assert_std3 sfCanonΓL1_has_expr_mk_app_data_q
#assert_std3 sfCanonΓL1_has_expr_mk_bvar_reach
#assert_std3 sfCanonΓL1_has_expr_mk_sort_reach
#assert_std3 sfCanonΓL1_has_expr_mk_const_reach
#assert_std3 sfCanonΓL1_has_expr_mk_app_reach
#assert_std3 sfCanonΓL1_has_expr_mk_forall_reach

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeExpr
