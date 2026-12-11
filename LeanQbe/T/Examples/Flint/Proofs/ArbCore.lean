/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.ArbAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT / Arb `arb` Core & Predicates (`23` Fns) (`Proofs/ArbCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for all `23` core, conversion, scaling, predicate, comparison, and integer-extraction functions of
`Flint/Src/Arb.lean`:
`arb_is_finite`, `arb_zero`, `arb_one`, `arb_indeterminate`, `arb_set`, `arb_set_si`,
`arb_set_fmpz`, `arb_set_fmpq`, `arb_set_round`, `arb_neg`, `arb_abs`, `arb_add_error_mag`,
`arb_contains_zero`, `arb_is_zero`, `arb_is_nonzero`, `arb_is_positive`, `arb_is_negative`,
`arb_mul_2exp_si`, `arb_cmp_prec`, `arb_overlaps`, `arb_gt`, `arb_lt`, `arb_get_unique_fmpz`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Shared Helpers -/

private theorem arbCmpPair_extract {st : PoolState} {x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCmpPair st x y vx vy ⋆ R) m) :
    ArbReads st m x vx ∧ ArbReads st m y vy := by
  unfold ArbCmpPair at hm
  by_cases heq : x = y
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
    have h0 : (ArbAt st y vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    have hr := ArbReads.of_arbAt h0; exact ⟨heq ▸ hr, hr⟩
  · simp only [heq, ↓reduceIte] at hm
    exact ⟨ArbReads.of_arbAt (by framecalc using hm), ArbReads.of_arbAt (by framecalc using hm)⟩

public theorem sep_cell64_disjoint {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 p v2 ⋆ R) m) : False := by
  have hm' : ((cell64 p v1 ⋆ cell64 p v2) ⋆ R) m := by framecalc using h
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm'
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    rw [← h1, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by
    rw [← h2, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  exact eq_empty_iff_forall_not_mem.mp hd12 p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

private theorem arbCmpPair_comm {st : PoolState} {x y : BitVec 64} {vx vy : ArbVal}
    {m : Mem 64} (hm : ArbCmpPair st x y vx vy m) : ArbCmpPair st y x vy vx m := by
  unfold ArbCmpPair at hm ⊢
  by_cases heq : x = y
  · subst heq; simp only [↓reduceIte] at hm ⊢
    exact ⟨hm.1.symm, hm.1 ▸ hm.2⟩
  · have hne' : y ≠ x := fun h => heq h.symm
    simp only [heq, hne', ↓reduceIte] at hm ⊢; framecalc using hm

private theorem arbCmpPair_to_binPre_fresh {st : PoolState} {diff x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot diff ⋆ ArbCmpPair st x y vx vy ⋆ R) m) :
    diff ≠ x ∧ diff ≠ y ∧
    (ArbBinPre st diff x y vx vy ⋆ R) m ∧
    (∀ st' m' P, (ArbBinRest st' diff x y vx vy ⋆ P) m' →
      (ArbCmpPair st' x y vx vy ⋆ P) m') := by
  have hdisj : ∀ p v (P : Mem 64 → Prop), (ArbSlot diff ⋆ ArbAt st p v ⋆ P) m → diff ≠ p := by
    intro p v P h hEq; subst hEq
    have hs := arb_slot_unpack (by framecalc using h : (ArbSlot diff ⋆ _) m)
    obtain ⟨_, _, _, ha⟩ := arb_at_unpack (by framecalc using hs : (ArbAt st diff v ⋆ _) m)
    obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot diff ⋆ _) m)
    obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st diff _ ⋆ _) m)
    exact sep_cell64_disjoint (by framecalc using hv : (cell64 diff _ ⋆ cell64 diff _ ⋆ _) m)
  unfold ArbCmpPair at hm ⊢; unfold ArbBinPre ArbBinRest
  by_cases heq : x = y
  · subst heq; simp only [↓reduceIte] at hm ⊢
    obtain ⟨ma, mb, hu, hd, ⟨rfl, hma⟩, hmb⟩ :=
      sep_iff.mp (by framecalc using hm : ((fun m' => vx = vy ∧ ArbAt st x vx m') ⋆ _) m)
    have h0 : (ArbSlot diff ⋆ ArbAt st x vx ⋆ R) m := by
      have ht : (ArbAt st x vx ⋆ (ArbSlot diff ⋆ R)) m := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
      framecalc using ht
    have hdx : diff ≠ x := hdisj x vx R h0
    simp only [hdx, ↓reduceIte]
    have hpre : ((fun m => True ∧ (ArbSlot diff ⋆ ArbAt st x vx) m) ⋆ R) m := by
      obtain ⟨mc, md, huc, hdc, hmc, hmd⟩ :=
        sep_iff.mp (by framecalc using h0 : ((ArbSlot diff ⋆ ArbAt st x vx) ⋆ R) m)
      exact sep_iff.mpr ⟨mc, md, huc, hdc, ⟨trivial, hmc⟩, hmd⟩
    refine ⟨hdx, hdx, hpre, fun st' m' P hm' => ?_⟩
    obtain ⟨mc, md, huc, hdc, hmc, hmd⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨mc, md, huc, hdc, ⟨trivial, hmc⟩, hmd⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    have hdx : diff ≠ x := hdisj x vx (ArbAt st y vy ⋆ R) (by framecalc using hm)
    have hdy : diff ≠ y := hdisj y vy (ArbAt st x vx ⋆ R) (by framecalc using hm)
    simp only [hdx, hdy, ↓reduceIte]
    exact ⟨hdx, hdy, by framecalc using hm, fun _ _ _ hm' => by framecalc using hm'⟩

private theorem core_wp_let_emin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ p : Tup Val [i64], p.1.toInt = -arfExpBound → wp Γ Q X (k p) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 0, Arg.imm 288230376151711744, ()) } k) m := by
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  exact hk ((0 : BitVec 64) - 288230376151711744, ()) bv64_neg_arfExpBound_toInt

public section

theorem arf_cmp_abs_mag_le_zero_iff {rc : BitVec 64} {q r : Rat}
    (hspec : (rc = BitVec.ofInt 64 (-1) ↔ q.abs < r) ∧
      (rc = 0#64 ↔ q.abs = r) ∧ (rc = 1#64 ↔ r < q.abs)) :
    (rc.toInt ≤ 0 ↔ q.abs ≤ r) ∧ (0 < rc.toInt ↔ r < q.abs) := by
  have hcases : rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64 := by
    by_cases h1 : q.abs < r
    · exact Or.inl (hspec.1.mpr h1)
    · by_cases h2 : q.abs = r
      · exact Or.inr (Or.inl (hspec.2.1.mpr h2))
      · exact Or.inr (Or.inr (hspec.2.2.mpr (by grind)))
  rcases hcases with rfl | rfl | rfl
  · have hlt := hspec.1.mp rfl
    have hi : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    rw [hi]; exact ⟨by simp [Rat.le_of_lt hlt], by simp [show ¬ r < q.abs by grind]⟩
  · have heq := hspec.2.1.mp rfl
    have hi : (0#64 : BitVec 64).toInt = 0 := by decide
    rw [hi]; exact ⟨by simp [heq], by simp [heq, Rat.lt_irrefl]⟩
  · have hgt := hspec.2.2.mp rfl
    have hi : (1#64 : BitVec 64).toInt = 1 := by decide
    rw [hi]; exact ⟨by simp [show ¬ q.abs ≤ r by grind], by simp [hgt]⟩

theorem arf_sgn_gt_lt_iff {q : Rat} :
    ((BitVec.ofInt 64 (arfSgnVal (.finite q))).toInt ≤ 0 ↔ q ≤ 0) ∧
    (0 ≤ (BitVec.ofInt 64 (arfSgnVal (.finite q))).toInt ↔ 0 ≤ q) := by
  unfold arfSgnVal
  by_cases h1 : q < 0
  · simp only [h1, ↓reduceIte]
    have hi : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    rw [hi]; exact ⟨by simp [Rat.le_of_lt h1], by simp [show ¬ 0 ≤ q by grind]⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 0 < q
    · simp only [h2, ↓reduceIte]
      have hi : (BitVec.ofInt 64 1).toInt = 1 := by decide
      rw [hi]; exact ⟨by simp [show ¬ q ≤ 0 by grind], by simp [Rat.le_of_lt h2]⟩
    · simp only [h2, ↓reduceIte]
      have hq0 : q = 0 := by grind
      have hi : (BitVec.ofInt 64 0).toInt = 0 := by decide
      rw [hi, hq0]; simp

theorem arb_ctx_alloc_one_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr scrPtr : BitVec 64} {st : PoolState} {scrCap sz : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hszPos : 0 < sz) (hszMod : sz % 8 = 0) (hszLt : sz < 2 ^ 58)
    (hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFail : ∀ m1, (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m1 → wp Γ Q X (k (0#64, ())) m1)
    (hOk : ∀ m1, scrCap < 2 ^ 58 → 0 < scrPtr.toNat → scrPtr.toNat + scrCap < 2 ^ 64 →
      sz ≤ scrCap → scrPtr ≠ 0#64 →
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz) ⋆
        region scrPtr sz ⋆ R) m1 → wp Γ Q X (k (scrPtr, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, Arg.imm (BitVec.ofNat 64 sz), ()) k) m := by
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack hm
  have halEq : (let req := if (BitVec.ofNat 64 sz).toNat = 0 then 8 else (BitVec.ofNat 64 sz).toNat
      ((req + 7) / 8) * 8) = sz := by
    dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show sz ≠ 0 by omega, ↓reduceIte]; omega
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, BiPool.At poolPtr st ⋆ R, hcap58, hscrPos, hscrFit,
    by framecalc using hmU, fun ret m1 hret => ?_⟩
  dsimp only; rw [halEq] at hret
  rcases hret with ⟨rfl, hm1⟩ | ⟨hretEq, hnz, hle, hm1⟩
  · exact hFail m1 (arbCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm1))
  · rw [hretEq] at hnz ⊢
    obtain ⟨hcap2, hpos2, hfit2⟩ := arb_ctxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
    have hctx := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz)) ⋆ BiPool.At poolPtr st ⋆
        region (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz) ⋆ (region scrPtr sz ⋆ R)) m1)
    exact hOk m1 hcap58 hscrPos hscrFit hle hnz (by framecalc using hctx)

theorem arb_ctx_alloc_two_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr scrPtr : BitVec 64} {st : PoolState} {scrCap sz1 sz2 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hsz1Pos : 0 < sz1) (hsz1Mod : sz1 % 8 = 0) (hsz1Lt : sz1 < 2 ^ 57)
    (hsz2Pos : 0 < sz2) (hsz2Mod : sz2 % 8 = 0) (hsz2Lt : sz2 < 2 ^ 57)
    (hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m)
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hFail : ∀ p1 p2 m2 sCur cCur, (p1 = 0#64 ∨ p2 = 0#64) →
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ R) m2 →
      wp Γ Q X (k p1 p2) m2)
    (hOk : ∀ m2, scrCap < 2 ^ 58 → 0 < scrPtr.toNat → scrPtr.toNat + scrCap < 2 ^ 64 →
      sz1 + sz2 ≤ scrCap → scrPtr ≠ 0#64 → (scrPtr + BitVec.ofNat 64 sz1) ≠ 0#64 →
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 (sz1 + sz2))
          (scrCap - (sz1 + sz2)) ⋆
        region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆ R) m2 →
      wp Γ Q X (k scrPtr (scrPtr + BitVec.ofNat 64 sz1)) m2) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, Arg.imm (BitVec.ofNat 64 sz1), ()) fun p1 =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
          (Arg.var ctx, Arg.imm (BitVec.ofNat 64 sz2), ()) fun p2 => k p1.1 p2.1) m := by
  obtain ⟨hcap58, hscrPos, hscrFit, _⟩ := arbCtxPtrs_unpack hm
  refine arb_ctx_alloc_one_wp hAlloc hsz1Pos hsz1Mod (by omega) hm
    (fun m1 hm1 => by
      refine arb_ctx_alloc_one_wp hAlloc hsz2Pos hsz2Mod (by omega) hm1
        (fun m2 hm2 => by
          obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack hm2
          exact hFail 0#64 0#64 m2 scrPtr (BitVec.ofNat 64 scrCap) (Or.inl rfl)
            (by framecalc using hm2U))
        (fun m2 _ _ _ h2Le _ hm2 => by
          obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack
            (by framecalc using hm2 :
              (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz2) (scrCap - sz2) ⋆
                (region scrPtr sz2 ⋆ R)) m2)
          have hM := region_merge_eq (a := scrPtr) (n1 := sz2) (n2 := scrCap - sz2) (n :=
            scrCap) (by omega) (by omega)
          have hmReg : ((region scrPtr sz2 ⋆ region (scrPtr + BitVec.ofNat 64 sz2) (scrCap - sz2)) ⋆
              (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz2) ⋆
                cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz2)) ⋆ BiPool.At poolPtr st ⋆
                  R)) m2 := by
            framecalc using hm2U
          rw [hM] at hmReg
          exact hFail 0#64 scrPtr m2 (scrPtr + BitVec.ofNat 64 sz2)
            (BitVec.ofNat 64 (scrCap - sz2)) (Or.inl rfl) (by framecalc using hmReg)))
    (fun m1 _ _ _ h1Le hp1Nz hm1 => by
      have hm1R : (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz1) (scrCap - sz1) ⋆
          (region scrPtr sz1 ⋆ R)) m1 := by framecalc using hm1
      refine arb_ctx_alloc_one_wp hAlloc hsz2Pos hsz2Mod (by omega) hm1R
        (fun m2 hm2 => by
          obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack hm2
          have hM := region_merge_eq (a := scrPtr) (n1 := sz1) (n2 := scrCap - sz1) (n :=
            scrCap) (by omega) (by omega)
          have hmReg : ((region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) (scrCap - sz1)) ⋆
              (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz1) ⋆
                cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz1)) ⋆ BiPool.At poolPtr st ⋆
                  R)) m2 := by
            framecalc using hm2U
          rw [hM] at hmReg
          exact hFail scrPtr 0#64 m2 (scrPtr + BitVec.ofNat 64 sz1)
            (BitVec.ofNat 64 (scrCap - sz1)) (Or.inr rfl) (by framecalc using hmReg))
        (fun m2 _ _ _ h2Le hp2Nz hm2 => by
          have hsumLe : sz1 + sz2 ≤ scrCap := by omega
          have hadd : scrPtr + BitVec.ofNat 64 sz1 + BitVec.ofNat 64 sz2 =
              scrPtr + BitVec.ofNat 64 (sz1 + sz2) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sz1 < 2 ^ 64), Nat.mod_eq_of_lt
                (by omega : sz2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : sz1 + sz2 < 2 ^ 64)]
          have hsub : scrCap - sz1 - sz2 = scrCap - (sz1 + sz2) := by omega
          rw [hadd, hsub] at hm2
          exact hOk m2 hcap58 hscrPos hscrFit hsumLe hp1Nz hp2Nz (by framecalc using hm2)))

/-! ## 1. Constructors, Copy, & Setters (`1`–`9`) -/

theorem arb_is_finite_wp (Γ : Env)
    (hArfFin : Γ.Has "arf_is_finite" arfIsFiniteReadsSpec)
    (hMagFin : Γ.Has "mag_is_finite" magIsFiniteSpec) :
    ∀ xs m Q X, arbIsFiniteFullSpec xs m Q X → Func.wp Γ arb_is_finite.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mv, rv, hrel, hrf, ⟨Rm, hmM⟩⟩, hQ⟩
  dsimp only [Func.wp, arb_is_finite, arb_is_finite_body]
  fjoin_vars (inv := fun rc ml => m = ml ∧ rc = if vx.isFinite then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · refine wp_call_spec hArfFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st, mv, hwf, hrf, ?_⟩; dsimp only
    fbranch hafNz haf0
    · obtain ⟨q, rfl⟩ : ∃ q, mv = .finite q := by
        cases mv with
        | finite q => exact ⟨q, rfl⟩ | posInf => exact absurd rfl hafNz
        | negInf => exact absurd rfl hafNz | nan => exact absurd rfl hafNz
      wp_unfold; refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
      refine ⟨rv, Rm, hmM, ?_⟩; dsimp only
      fbranch hmfNz hmf0
      · have hfin : vx.isFinite = true := by
          cases vx with
          | ball _ => rfl
          | indet =>
            rcases hrel with hnf | rfl
            · exact absurd rfl (hnf q)
            · exact absurd rfl hmfNz
        exact hJ 1#64 m ⟨rfl, by simp [hfin]⟩
      · have hnf : vx = .indet := by
          cases vx with
          | indet => rfl | ball b => rw [hrel.2] at hmf0; simp at hmf0
        exact hJ 0#64 m ⟨rfl, by simp [hnf, ArbVal.isFinite]⟩
    · have hnf : vx = .indet := by
        cases vx with
        | indet => rfl
        | ball b => simp [hrel.1] at haf0
      wp_unfold; exact hJ 0#64 m ⟨rfl, by simp [hnf, ArbVal.isFinite]⟩

theorem arb_zero_wp (Γ : Env)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbZeroSpec xs m Q X → Func.wp Γ arb_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_zero, arb_zero_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (x + 24#64) ⋆ R, hwf, by framecalc using hmU, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st x (.finite 0) ⋆ R, by framecalc using hm1, fun m2 hm2 => by
    dsimp only; wp_unfold
    exact hQ m2 (arb_at_pack (v := .ball (RatBall.point 0)) ⟨rfl, rfl⟩
      (by framecalc using hm2 : (ArfAt st x (.finite 0) ⋆ MagAt (x + 24#64) (some 0) ⋆ R) m2))⟩

theorem arb_one_wp (Γ : Env)
    (hArfOne : Γ.Has "arf_one" arfOneSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbOneSpec xs m Q X → Func.wp Γ arb_one.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_one, arb_one_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (x + 24#64) ⋆ R, hwf, by framecalc using hmU, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st x (.finite 1) ⋆ R, by framecalc using hm1, fun m2 hm2 => by
    dsimp only; wp_unfold
    exact hQ m2 (arb_at_pack (v := .ball (RatBall.point 1)) ⟨rfl, rfl⟩
      (by framecalc using hm2 : (ArfAt st x (.finite 1) ⋆ MagAt (x + 24#64) (some 0) ⋆ R) m2))⟩

theorem arb_indeterminate_wp (Γ : Env)
    (hArfNan : Γ.Has "arf_nan" arfNanSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) :
    ∀ xs m Q X, arbIndeterminateSpec xs m Q X → Func.wp Γ arb_indeterminate.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_indeterminate, arb_indeterminate_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfNan ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (x + 24#64) ⋆ R, hwf, by framecalc using hmU, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st x .nan ⋆ R, by framecalc using hm1, fun m2 hm2 => by
    dsimp only; wp_unfold
    exact hQ m2 (arb_at_pack (v := .indet) (Or.inr rfl)
      (by framecalc using hm2 : (ArfAt st x .nan ⋆ MagAt (x + 24#64) none ⋆ R) m2))⟩

theorem arb_set_wp (Γ : Env)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbSetFullSpec xs m Q X → Func.wp Γ arb_set.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set, arb_set_body]
  obtain ⟨mv, rv, hrel, hmSp⟩ := arbUnaryPre_split_arf_mag hm
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆
    R, hwf, by framecalc using hmSp, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  obtain ⟨hrm1, hm1Sp⟩ := magUnaryPre_extract
    (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆ _) m1)
  obtain ⟨xm, xe, hwfM, hvalM, hld0, hld1⟩ := MagReads.load_pair hrm1
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ArfAt st res mv ⋆ ArfUnaryRest st res x mv ⋆
      MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ R, hld0, hld1, hwfM,
    by framecalc using hm1Sp, fun m2 hm2 => by
      dsimp only; wp_unfold; rw [hvalM] at hm2
      cases vx with
      | ball b =>
        obtain ⟨rfl, rfl⟩ := hrel
        have hres := arb_at_pack (v := .ball b) ⟨rfl, rfl⟩ (by framecalc using hm2 :
          (ArfAt st res (.finite b.mid) ⋆ MagAt (res + 24#64) (some b.rad) ⋆ _) m2)
        have hrest := arbUnaryRest_join_arf (vx := .ball b) ⟨rfl, rfl⟩ (by framecalc using hres :
          (ArfUnaryRest st res x (.finite b.mid) ⋆
            MagUnaryRest (res + 24#64) (x + 24#64) (some b.rad) ⋆ _) m2)
        exact hQ m2 (by framecalc using hrest)
      | indet =>
        have hres := arb_at_pack (v := .indet) hrel (by framecalc using hm2 :
          (ArfAt st res mv ⋆ MagAt (res + 24#64) rv ⋆ _) m2)
        have hrest := arbUnaryRest_join_arf (vx := .indet) hrel (by framecalc using hres :
          (ArfUnaryRest st res x mv ⋆ MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ _) m2)
        exact hQ m2 (by framecalc using hrest)⟩

theorem arb_set_si_wp (Γ : Env)
    (hArfSetSi : Γ.Has "arf_set_si" arfSetSiOomSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbSetSiFullSpec xs m Q X → Func.wp Γ arb_set_si.body xs m Q X := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set_si, arb_set_si_body]
  have hmU := arb_slot_unpack (by framecalc using hm : (ArbSlot res ⋆ _) m)
  refine wp_call_spec hArfSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (res + 24#64) ⋆ R, hwf, by framecalc using hmU,
    fun rc st' m1 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hm1; subst h1; dsimp only
    fbranch h0 _h; · exact absurd h0 (by decide)
    wp_unfold; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
    refine ⟨BiPool.At pool st' ⋆ ArfAt st' res (.finite (v.toInt : Rat)) ⋆ R,
      by framecalc using hm1, fun m2 hm2 => by
        dsimp only; wp_unfold
        have hp := arb_at_pack (v := .ball (RatBall.point (v.toInt : Rat))) ⟨rfl, rfl⟩
          (by framecalc using hm2 : (ArfAt st' res (.finite (v.toInt : Rat)) ⋆
            MagAt (res + 24#64) (some 0) ⋆ (BiPool.At pool st' ⋆ R)) m2)
        exact (hQ 1#64 st' m2 (Or.inr rfl) hwf' hExt').1 rfl (by framecalc using hp)⟩
  · intro h0 hm1; subst h0; dsimp only
    fbranch _h hne; rotate_left; · exact absurd rfl hne
    wp_unfold
    exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl
      (by have hs :=
        arb_slot_pack (by framecalc using hm1 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m1)
          framecalc using hs)

theorem arb_set_fmpz_wp (Γ : Env)
    (hArfSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbSetFmpzFullSpec xs m Q X → Func.wp Γ arb_set_fmpz.body xs m Q X := by
  rintro ⟨res, zH, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arb_set_fmpz, arb_set_fmpz_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, MagSlot (res + 24#64) ⋆ R, hwf, hden, by framecalc using hmU, fun m1 _ hm1 => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 (by decide)
  wp_unfold; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st res (.finite (z : Rat)) ⋆ R, by framecalc using hm1, fun m2 hm2 => by
    dsimp only; wp_unfold
    exact hQ m2 (arb_at_pack (v := .ball (RatBall.point (z : Rat))) ⟨rfl, rfl⟩
      (by framecalc using hm2 : (ArfAt st res (.finite (z : Rat)) ⋆ MagAt (res + 24#64) (some 0) ⋆
        R) m2))⟩

theorem arb_set_fmpq_wp (Γ : Env)
    (_hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hArfFmpq : Γ.Has "arf_set_fmpq_err" arfSetFmpqErrOomSpec) :
    ∀ xs m Q X, arbSetFmpqFullSpec xs m Q X → Func.wp Γ arb_set_fmpq.body xs m Q X := by
  rintro ⟨ctx, res, qPtr, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set_fmpq, arb_set_fmpq_body]
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdv, hmQ, hdn, hdd⟩, hmR⟩ :=
    sep_iff.mp (by framecalc using hm : (BigRat.AtRat st qPtr q ⋆ _) m)
  have hldDen : loadVal m i64 (qPtr + 8#64) = some hdv := by
    have h0 : ((cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv) ⋆ _) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmQ, hmR⟩
    exact loadVal_cell64 (by framecalc using h0)
  have hdenNe1 : hdv ≠ 1#64 := fun h => by
    have hz := (BigInt.Denotes.eq_one_iff hdd).mp h
    have hdp := q.den_pos
    have : (q.den : Int) = 0 := hz
    omega
  wp_unfold; refine ⟨hdv, hldDen, ?_⟩
  fbranch hd1 _h; · exact absurd hd1 hdenNe1
  have hmU := arb_slot_unpack (by framecalc using hm : (ArbSlot res ⋆ _) m)
  refine wp_call_spec hArfFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, by framecalc using hmU,
    fun rc st' vr er m' _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hcov hm'; subst h1; dsimp only; wp_unfold
    obtain ⟨vres, hrel, hmP⟩ := arbAt_pack_auto (by framecalc using hm' :
      (ArfAt st' res vr ⋆ MagAt (res + 24#64) er ⋆ _) m')
    exact (hQ 1#64 st' vres m' (Or.inr rfl) hwf' hExt').1 rfl
      (arb_rat_err_covers_ball hcov hrel) (by framecalc using hmP)
  · intro h0 hm'; subst h0; dsimp only; wp_unfold
    have hs := arb_slot_pack (by framecalc using hm' : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m')
    exact (hQ 0#64 st' .indet m' (Or.inl rfl) hwf' hExt').2 rfl (by framecalc using hs)

theorem arb_set_round_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) :
    ∀ xs m Q X, arbSetRoundFullSpec xs m Q X → Func.wp Γ arb_set_round.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set_round, arb_set_round_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · have hvInd : vx = .indet := by
      cases vx with
      | indet => rfl
      | ball _ => simp only [ArbVal.isFinite, ↓reduceIte] at hnf; exact absurd hnf (by decide)
    subst hvInd
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x .indet ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ => trivial) (fun h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with
    | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 16) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hsr := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
        (by framecalc using hsr))
    fun m1 _ _ _ h16Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1Err := sep_mono (P' := MagSlot scrPtr) (fun _ h => region16_to_magSlot h)
    (by framecalc using hm1 : (region scrPtr 16 ⋆ _) m1)
  obtain ⟨⟨mvx, rvx, ⟨rfl, rfl⟩, ⟨xm, xe, _, hwfX, hldx0, hldx1, _⟩, hrmx⟩, hm1Slot⟩ :=
    arbUnaryPre_extract (by framecalc using hm1Err : (ArbUnaryPre st res x (.ball bx) ⋆ _) m1)
  obtain ⟨rman, rexp, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx
  obtain ⟨_, zx, hdx, _, _, _, hqbx⟩ := hwfX
  obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1Slot : (ArbCtxPtrs ctx poolPtr st (scrPtr + 16#64) (scrCap - 16) ⋆ _) m1)
  have hm1S := arb_slot_unpack (by framecalc using hm1U : (ArbSlot res ⋆ _) m1)
  wp_unfold; refine ⟨rman, hldr0, rexp, by rw [BitVec.add_assoc] at hldr1; exact hldr1,
    poolPtr, loadVal_cell64 (by framecalc using hm1S),
    xm, hldx0, xe, hldx1, ?_⟩
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, by framecalc using hm1S, fun ok st' vr er m2 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hcov hm2; subst h1; dsimp only; rw [← hqbx] at hcov
    have hm2r := sep_mono (P' := ArbUnaryRest st' res x (.ball bx))
      (fun _ h => ArbUnaryRest.mono hExt' h)
      (by framecalc using hm2 : (ArbUnaryRest st res x (.ball bx) ⋆ _) m2)
    refine wp_join0 (fun m3 => ∃ vres : ArbVal,
        (∀ r, CReal.inBall r bx → vres.contains r) ∧
        (ArbAt st' res vres ⋆ BiPool.At poolPtr st' ⋆ MagSlot scrPtr ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ cell64 ctx poolPtr ⋆
          cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
          region (scrPtr + 16#64) (scrCap - 16) ⋆ R) m3) ?_ ?_; rotate_left
    · intro J hJ; fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      obtain ⟨hok0, hok1, hm2a⟩ := magSlot_store_pair_kit rman rexp hwfR
        (by framecalc using hm2r : (MagSlot (res + 24#64) ⋆ _) m2)
      rw [hvalR] at hm2a
      wp_unfold; refine ⟨hok0, by rw [BitVec.add_assoc] at hok1; exact hok1, ?_⟩
      refine wp_mag_add_inplace hMagAdd (by framecalc using hm2a) fun radRes m2b hadd hm2b => ?_
      obtain ⟨vres, hrelRes, hm2c⟩ := arbAt_pack_auto (by framecalc using hm2b :
        (ArfAt st' res vr ⋆ MagAt (res + 24#64) radRes ⋆ _) m2b)
      have hcovRes : ∀ r, CReal.inBall r bx → vres.contains r :=
        fun r hr => arb_set_round_ball_sound hcov hadd hrelRes hr
      have hm2d := sep_mono (P' := MagSlot scrPtr) (fun _ h => magAt_to_slot h)
        (by framecalc using hm2c : (MagAt scrPtr er ⋆ _) m2b)
      refine wp_join0 (fun m3 => ∃ vres' : ArbVal,
          (∀ r, CReal.inBall r bx → vres'.contains r) ∧
          (ArbAt st' res vres' ⋆ BiPool.At poolPtr st' ⋆ MagSlot scrPtr ⋆
            ArbUnaryRest st' res x (.ball bx) ⋆ cell64 ctx poolPtr ⋆
            cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
            region (scrPtr + 16#64) (scrCap - 16) ⋆ R) m3)
        (fun _ m3 h => by dsimp only [Blocks.get_here]; exact hJ m3 h) ?_
      intro Js hJs
      refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
      refine ⟨st', vres, hwf', ArbReads.of_arbAt (by framecalc using hm2d), ?_⟩; dsimp only
      fbranch hnf2 _h
      · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
        have hs := sep_mono (P' := ArbSlot res) (fun _ h => arb_at_to_slot h)
          (by framecalc using hm2d : (ArbAt st' res vres ⋆ _) m2b)
        refine ⟨st', _, hwf', by framecalc using hs, fun m3 hm3 => by
          dsimp only; exact hJs m3 ⟨.indet, fun _ _ => trivial, by framecalc using hm3⟩⟩
      · exact hJs m2b ⟨vres, hcovRes, by framecalc using hm2d⟩
    intro _ m3 ⟨vres, hcovRes, hm3⟩; dsimp only [Blocks.get_here]
    have h1 := magSlot_to_region16_sep (by framecalc using hm3 : (MagSlot scrPtr ⋆ _) m3)
    have hM := region_merge_eq (a := scrPtr) (n1 := 16) (n2 := scrCap - 16) (n := scrCap)
      (by omega) (by omega)
    have h2 : ((region scrPtr 16 ⋆ region (scrPtr + 16#64) (scrCap - 16)) ⋆
        (ArbAt st' res vres ⋆ BiPool.At poolPtr st' ⋆ ArbUnaryRest st' res x (.ball bx) ⋆
          cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ R)) m3 := by framecalc using h1
    rw [hM] at h2
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
      (by framecalc using h2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st' ⋆
          region scrPtr scrCap ⋆ (ArbAt st' res vres ⋆ ArbUnaryRest st' res x (.ball bx) ⋆ R)) m3)
    wp_unfold
    exact ⟨hok1, hok2, (hQ 1#64 st' vres _ (Or.inr rfl) hwf' hExt').1 rfl hcovRes
      (fun _ => rfl) (by framecalc using hctxF)⟩
  · intro h0 hm2; subst h0; dsimp only
    have hm2r := sep_mono (P' := ArbUnaryRest st' res x (.ball bx))
      (fun _ h => ArbUnaryRest.mono hExt' h)
      (by framecalc using hm2 : (ArbUnaryRest st res x (.ball bx) ⋆ _) m2)
    refine wp_join0 (fun m3 => m3 = m2) ?_ ?_; rotate_left
    · intro J hJ; fbranch h0' _h; · exact absurd rfl h0'
      wp_unfold; exact hJ m2 rfl
    intro _ m3 rfl; dsimp only [Blocks.get_here]
    have h1 := magSlot_to_region16_sep (by framecalc using hm2r : (MagSlot scrPtr ⋆ _) m3)
    have hM := region_merge_eq (a := scrPtr) (n1 := 16) (n2 := scrCap - 16) (n := scrCap)
      (by omega) (by omega)
    have h2 : ((region scrPtr 16 ⋆ region (scrPtr + 16#64) (scrCap - 16)) ⋆
        (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ BiPool.At poolPtr st' ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ cell64 ctx poolPtr ⋆
          cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ R)) m3 := by framecalc using h1
    rw [hM] at h2
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
      (by framecalc using h2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st' ⋆
          region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆
            ArbUnaryRest st' res x (.ball bx) ⋆ R)) m3)
    have hs := arb_slot_pack (by framecalc using hctxF :
      (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _)
        (storeMem (storeMem m3 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap)))
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st' .indet _ (Or.inl rfl) hwf' hExt').2 rfl
      (by framecalc using hs)⟩

/-! ## 2. Unary `arb_neg`, `arb_abs`, `arb_add_error_mag`, & Predicates (`10`–`18`) -/

theorem arb_neg_wp (Γ : Env)
    (hArfNeg : Γ.Has "arf_neg" arfNegOomSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbNegFullSpec xs m Q X → Func.wp Γ arb_neg.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_neg, arb_neg_body]
  obtain ⟨mv, rv, hrel, hmSp⟩ := arbUnaryPre_split_arf_mag
    (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hArfNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆ R, hwf, by framecalc using hmSp,
    fun rc st' m1 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hm1; subst h1; dsimp only
    fbranch h0 _h; · exact absurd h0 (by decide)
    obtain ⟨hrm1, hm1Sp⟩ := magUnaryPre_extract
      (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆ _) m1)
    obtain ⟨xm, xe, hwfM, hvalM, hld0, hld1⟩ := MagReads.load_pair hrm1
    wp_unfold; refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
    refine ⟨xm, xe, BiPool.At pool st' ⋆ ArfAt st' res mv.neg ⋆ ArfUnaryRest st' res x mv ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ R, hld0, hld1, hwfM,
      by framecalc using hm1Sp, fun m2 hm2 => by
        dsimp only; wp_unfold; rw [hvalM] at hm2
        cases vx with
        | ball b =>
          obtain ⟨rfl, rfl⟩ := hrel
          have hres := arb_at_pack (v := (ArbVal.ball b).neg) ⟨rfl, rfl⟩ (by framecalc using hm2 :
            (ArfAt st' res (ArfVal.finite b.mid).neg ⋆ MagAt (res + 24#64) (some b.rad) ⋆ _) m2)
          have hrest := arbUnaryRest_join_arf (vx := .ball b) ⟨rfl, rfl⟩ (by framecalc using hres :
            (ArfUnaryRest st' res x (.finite b.mid) ⋆
              MagUnaryRest (res + 24#64) (x + 24#64) (some b.rad) ⋆ _) m2)
          exact (hQ 1#64 st' m2 (Or.inr rfl) hwf' hExt').1 rfl (by framecalc using hrest)
        | indet =>
          have hrelNeg : (∀ q, mv.neg ≠ .finite q) ∨ rv = none := by
            rcases hrel with hnf | rfl
            · left; intro q hq; cases mv <;> simp [ArfVal.neg] at hq; exact hnf _ rfl
            · exact Or.inr rfl
          have hres := arb_at_pack (v := .indet) hrelNeg (by framecalc using hm2 :
            (ArfAt st' res mv.neg ⋆ MagAt (res + 24#64) rv ⋆ _) m2)
          have hrest := arbUnaryRest_join_arf (vx := .indet) hrel (by framecalc using hres :
            (ArfUnaryRest st' res x mv ⋆ MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ _) m2)
          exact (hQ 1#64 st' m2 (Or.inr rfl) hwf' hExt').1 rfl
            (by dsimp only [ArbVal.neg]; framecalc using hrest)⟩
  · intro h0 hm1; subst h0; dsimp only
    fbranch _h hne; rotate_left; · exact absurd rfl hne
    obtain ⟨_, hm1Sp⟩ := magUnaryPre_extract
      (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆ _) m1)
    cases vx with
    | ball b =>
      obtain ⟨rfl, rfl⟩ := hrel
      have hrest := arbUnaryRest_join_arf (vx := .ball b) ⟨rfl, rfl⟩ (by framecalc using hm1Sp :
        (ArfUnaryRest st' res x (.finite b.mid) ⋆
          MagUnaryRest (res + 24#64) (x + 24#64) (some b.rad) ⋆ _) m1)
      have hs := arb_slot_pack (by framecalc using hrest : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆
        _) m1)
      wp_unfold; exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (by framecalc using hs)
    | indet =>
      have hrest := arbUnaryRest_join_arf (vx := .indet) hrel (by framecalc using hm1Sp :
        (ArfUnaryRest st' res x mv ⋆ MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ _) m1)
      have hs := arb_slot_pack (by framecalc using hrest : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆
        _) m1)
      wp_unfold; exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (by framecalc using hs)

theorem arb_abs_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hArfAbs : Γ.Has "arf_abs" arfAbsOomSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbAbsFullSpec xs m Q X → Func.wp Γ arb_abs.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_abs, arb_abs_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, BiPool.At pool st ⋆ ArbUnaryRest st res x vx ⋆ R, hwf, by framecalc using hmSlot0,
      fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨mv, rv, ⟨rfl, rfl⟩, hmSp⟩ := arbUnaryPre_split_arf_mag
    (by framecalc using hm : (ArbUnaryPre st res x (.ball bx) ⋆ _) m)
  refine wp_call_spec hArfAbs ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R,
    hwf, by framecalc using hmSp, fun rc st' m1 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hm1; subst h1; dsimp only
    fbranch h0 _h; · exact absurd h0 (by decide)
    obtain ⟨hrm1, hm1Sp⟩ := magUnaryPre_extract
      (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m1)
    obtain ⟨xm, xe, hwfM, hvalM, hld0, hld1⟩ := MagReads.load_pair hrm1
    dsimp only [ArfVal.abs] at hm1Sp
    wp_unfold; refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
    refine ⟨xm, xe, BiPool.At pool st' ⋆ ArfAt st' res (.finite bx.mid.abs) ⋆
        ArfUnaryRest st' res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R,
      hld0, hld1, hwfM, by framecalc using hm1Sp, fun m2 hm2 => by
        dsimp only; wp_unfold; rw [hvalM] at hm2
        let bAbs : RatBall := ⟨bx.mid.abs, bx.rad, bx.rad_nonneg⟩
        have hres := arb_at_pack (v := .ball bAbs) ⟨rfl, rfl⟩ (by framecalc using hm2 :
          (ArfAt st' res (.finite bx.mid.abs) ⋆ MagAt (res + 24#64) (some bx.rad) ⋆ _) m2)
        have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hres :
          (ArfUnaryRest st' res x (.finite bx.mid) ⋆
            MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m2)
        exact (hQ 1#64 st' (.ball bAbs) m2 (Or.inr rfl) hwf' hExt').1 rfl
          (fun r hr => ArbVal.contains_abs hr) (by framecalc using hrest)⟩
  · intro h0 hm1; subst h0; dsimp only
    fbranch _h hne; rotate_left; · exact absurd rfl hne
    obtain ⟨_, hm1Sp⟩ := magUnaryPre_extract
      (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m1)
    have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hm1Sp :
      (ArfUnaryRest st' res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m1)
    have hs := arb_slot_pack (by framecalc using hrest : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆
      _) m1)
    wp_unfold; exact (hQ 0#64 st' .indet m1 (Or.inl rfl) hwf' hExt').2 rfl (by framecalc using hs)

theorem arb_add_error_mag_wp (Γ : Env) (hMagAdd : Γ.Has "mag_add" magAddSpec) :
    ∀ xs m Q X, arbAddErrorMagFullSpec xs m Q X → Func.wp Γ arb_add_error_mag.body xs m Q X := by
  rintro ⟨x, errPtr, ⟨⟩⟩ m Q X ⟨st, vx, ve, R, hwf, hrmE, hm, hQ⟩
  dsimp only [Func.wp, arb_add_error_mag, arb_add_error_mag_body]
  obtain ⟨mv, rv, hrel, hmU⟩ := arb_at_unpack hm
  obtain ⟨xm, xe, hwfX, hvalX, hldx0, hldx1, hslotX⟩ :=
    magAt_load_pair_ops (by framecalc using hmU : (MagAt (x + 24#64) rv ⋆ _) m)
  obtain ⟨em, ee, hwfE, hvalE, hlde0, hlde1⟩ := MagReads.load_pair hrmE
  wp_unfold; refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, em, ee, ArfAt st x mv ⋆ R, hldx0, hldx1, hlde0, hlde1, hwfX, hwfE,
    by framecalc using hslotX, fun rv' m' hle hm' => ?_⟩
  dsimp only; wp_unfold; rw [hvalX, hvalE] at hle
  obtain ⟨vx', hrel', hmP⟩ := arbAt_pack_auto (by framecalc using hm' :
    (ArfAt st x mv ⋆ MagAt (x + 24#64) rv' ⋆ _) m')
  refine hQ vx' m' (fun r0 δ hr0 hδ => ?_) (by framecalc using hmP)
  refine ArbVal.widen_contains_add ?_ ?_ ?_ hr0 hδ
  · intro b e hxb hee; subst hxb; subst hee
    obtain ⟨rfl, rfl⟩ := hrel
    cases vx' with
    | indet => trivial
    | ball b' =>
      obtain ⟨hmEq, hrEq⟩ := hrel'
      have hme := ArfVal.finite.inj hmEq
      subst hrEq
      simp only [magAddOpt, magLe] at hle
      exact ⟨hme.symm, hle⟩
  · intro hInd; subst hInd
    cases vx' with
    | indet => rfl
    | ball b' =>
      obtain ⟨rfl, rfl⟩ := hrel'
      rcases hrel with hnf | rfl
      · exact absurd rfl (hnf b'.mid)
      · cases ve <;> simp [magAddOpt, magLe] at hle
  · intro hN; subst hN
    cases vx' with
    | indet => rfl
    | ball b' =>
      obtain ⟨_, rfl⟩ := hrel'
      cases rv <;> simp [magAddOpt, magLe] at hle

theorem arb_contains_zero_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hCmpAbs : Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec) :
    ∀ xs m Q X, arbContainsZeroFullSpec xs m Q X → Func.wp Γ arb_contains_zero.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hrx, hm, hQ⟩
  dsimp only [Func.wp, arb_contains_zero, arb_contains_zero_body]
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · have hvInd : vx = .indet := by
      cases vx with
      | indet => rfl
      | ball _ => simp only [ArbVal.isFinite, ↓reduceIte] at hnf; exact absurd hnf (by decide)
    subst hvInd; wp_unfold
    exact hQ 1#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd trivial h⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 0#64 ↔ ¬ (ArbVal.ball bx).contains 0))
  · rintro ⟨rfl, h01, h0iff⟩; wp_unfold; exact hQ rc h01 h0iff
  · wp_unfold; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .finite bx.mid, some bx.rad, R, hwf, hrf, hrm, hm, fun cmp hcmp => ?_⟩
    dsimp only
    have hiff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).1
    have hcz := ArbVal.contains_zero_ball_iff bx
    fbranch hle hgt
    · rw [hiff, ← hcz] at hle
      wp_unfold
      exact hJ 1#64 m ⟨rfl, Or.inr rfl, ⟨fun h => absurd h (by decide), fun h => absurd hle h⟩⟩
    · have hnot : ¬ (ArbVal.ball bx).contains 0 := by rw [hcz, ← hiff]; omega
      wp_unfold; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hnot]⟩

theorem arb_is_zero_wp (Γ : Env)
    (hArfZero : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hMagZero : Γ.Has "mag_is_zero" magIsZeroSpec) :
    ∀ xs m Q X, arbIsZeroFullSpec xs m Q X → Func.wp Γ arb_is_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mv, rv, hrel, hrf, ⟨Rm, hmM⟩⟩, hQ⟩
  dsimp only [Func.wp, arb_is_zero, arb_is_zero_body]
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ ∃ b : RatBall, vx = .ball b ∧ b.mid = 0 ∧ b.rad = 0))
  · rintro ⟨rfl, h01, h1iff⟩; wp_unfold; exact hQ rc h01 h1iff
  · refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, mv, hwf, hrf, ?_⟩; dsimp only
    fbranch hazNz haz0
    · have hmv0 : mv = .finite 0 := Classical.byContradiction fun h => by simp [h] at hazNz
      subst hmv0; wp_unfold
      refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
      refine ⟨rv, Rm, hmM, ?_⟩; dsimp only
      fbranch hmzNz hmz0
      · have hrv0 : rv = some 0 := Classical.byContradiction fun h => by simp [h] at hmzNz
        subst hrv0
        have hball : ∃ b : RatBall, vx = .ball b ∧ b.mid = 0 ∧ b.rad = 0 := by
          cases vx with
          | ball b =>
            obtain ⟨h1, h2⟩ := hrel
            exact ⟨b, rfl, (ArfVal.finite.inj h1).symm, (Option.some.inj h2).symm⟩
          | indet =>
            rcases hrel with hnf | h
            · exact absurd rfl (hnf 0)
            · cases h
        exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [hball]⟩
      · have hrvNe : rv ≠ some 0 := fun h => by simp [h] at hmz0
        have hno : ¬ ∃ b : RatBall, vx = .ball b ∧ b.mid = 0 ∧ b.rad = 0 := by
          rintro ⟨b, rfl, _, hr0⟩; exact hrvNe (hrel.2.trans (by rw [hr0]))
        exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hno]⟩
    · have hmvNe : mv ≠ .finite 0 := fun h => by simp [h] at haz0
      have hno : ¬ ∃ b : RatBall, vx = .ball b ∧ b.mid = 0 ∧ b.rad = 0 := by
        rintro ⟨b, rfl, hm0, _⟩; exact hmvNe (hrel.1.trans (by rw [hm0]))
      wp_unfold; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hno]⟩

theorem arb_is_nonzero_wp (Γ : Env)
    (hCz : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec) :
    ∀ xs m Q X, arbIsNonzeroFullSpec xs m Q X → Func.wp Γ arb_is_nonzero.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hrx, hm, hQ⟩
  dsimp only [Func.wp, arb_is_nonzero, arb_is_nonzero_body]
  fjoin_vars (inv := fun r ml => m = ml ∧ (r = 0#64 ∨ r = 1#64) ∧ (r = 1#64 ↔ ¬ vx.contains 0))
  · rintro ⟨rfl, hr01, hr1iff⟩; wp_unfold; exact hQ r hr01 hr1iff
  · refine wp_call_spec hCz ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, R, hwf, hrx, hm, fun rc h01 h0iff => ?_⟩; dsimp only
    fbranch h0 hnz
    · wp_unfold; exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [h0iff.mp h0]⟩
    · wp_unfold; exact hJ 0#64 m ⟨rfl, Or.inl rfl, ⟨fun h => absurd h (by decide),
        fun h => absurd (h0iff.mpr h) hnz⟩⟩

theorem arb_is_positive_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hCmpAbs : Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec) :
    ∀ xs m Q X, arbIsPositiveFullSpec xs m Q X → Func.wp Γ arb_is_positive.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hrx, hm, hQ⟩
  dsimp only [Func.wp, arb_is_positive, arb_is_positive_body]
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · have hvInd : vx = .indet := by
      cases vx with
      | indet => rfl
      | ball _ => simp only [ArbVal.isFinite, ↓reduceIte] at hnf; exact absurd hnf (by decide)
    subst hvInd; wp_unfold
    exact hQ 0#64 (Or.inl rfl) (by simp) (fun h => absurd h (by decide))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, R, hwf, hrf, hm, ?_⟩; dsimp only
  fbranch hsLe hsGt
  · have hmLe : bx.mid ≤ 0 := arf_sgn_gt_lt_iff.1.mp hsLe
    have hno : ¬ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.rad < b.mid := by
      rintro ⟨b, h, hlt⟩; cases h; have := bx.rad_nonneg; grind
    wp_unfold; exact hQ 0#64 (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hno⟩ (fun h => absurd h (by decide))
  have hmPos : 0 < bx.mid := by
    by_cases h : bx.mid ≤ 0
    · exfalso; have := arf_sgn_gt_lt_iff.1.mpr h; omega
    · grind
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.rad < b.mid))
  · rintro ⟨rfl, h01, h1iff⟩; wp_unfold
    refine hQ rc h01 h1iff fun h1 r hr => ?_
    obtain ⟨b, hb, hlt⟩ := h1iff.mp h1; exact ArbVal.isPositive_sound hb hlt hr
  · wp_unfold; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .finite bx.mid, some bx.rad, R, hwf, hrf, hrm, hm, fun cmp hcmp => ?_⟩; dsimp only
    have hgtIff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).2
    fbranch hgt hle
    · have hradLt : bx.rad < bx.mid := (ArbVal.isPositive_ball_iff bx).mp ⟨hmPos, hgtIff.mp hgt⟩
      wp_unfold; exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [hradLt]⟩
    · have hnot : ¬ bx.rad < bx.mid := fun h => by
        have := hgtIff.mpr ((ArbVal.isPositive_ball_iff bx).mpr h).2; omega
      wp_unfold; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hnot]⟩

theorem arb_is_negative_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hCmpAbs : Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec) :
    ∀ xs m Q X, arbIsNegativeFullSpec xs m Q X → Func.wp Γ arb_is_negative.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hrx, hm, hQ⟩
  dsimp only [Func.wp, arb_is_negative, arb_is_negative_body]
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · have hvInd : vx = .indet := by
      cases vx with
      | indet => rfl
      | ball _ => simp only [ArbVal.isFinite, ↓reduceIte] at hnf; exact absurd hnf (by decide)
    subst hvInd; wp_unfold
    exact hQ 0#64 (Or.inl rfl) (by simp) (fun h => absurd h (by decide))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, R, hwf, hrf, hm, ?_⟩; dsimp only
  fbranch hsGe hsLt
  · have hmNn : 0 ≤ bx.mid := arf_sgn_gt_lt_iff.2.mp hsGe
    have hno : ¬ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.mid < -b.rad := by
      rintro ⟨b, h, hlt⟩; cases h; have := bx.rad_nonneg; grind
    wp_unfold; exact hQ 0#64 (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hno⟩ (fun h => absurd h (by decide))
  have hmNeg : bx.mid < 0 := by
    by_cases h : 0 ≤ bx.mid
    · exfalso; have := arf_sgn_gt_lt_iff.2.mpr h; omega
    · grind
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.mid < -b.rad))
  · rintro ⟨rfl, h01, h1iff⟩; wp_unfold
    refine hQ rc h01 h1iff fun h1 r hr => ?_
    obtain ⟨b, hb, hlt⟩ := h1iff.mp h1; exact ArbVal.isNegative_sound hb hlt hr
  · wp_unfold; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .finite bx.mid, some bx.rad, R, hwf, hrf, hrm, hm, fun cmp hcmp => ?_⟩; dsimp only
    have hgtIff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).2
    fbranch hgt hle
    · have hradLt : bx.mid < -bx.rad := (ArbVal.isNegative_ball_iff bx).mp ⟨hmNeg, hgtIff.mp hgt⟩
      wp_unfold; exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [hradLt]⟩
    · have hnot : ¬ bx.mid < -bx.rad := fun h => by
        have := hgtIff.mpr ((ArbVal.isNegative_ball_iff bx).mpr h).2; omega
      wp_unfold; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hnot]⟩

theorem arb_mul_2exp_si_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    (hMagFin : Γ.Has "mag_is_finite" magIsFiniteSpec) :
    ∀ xs m Q X, arbMul2ExpSiFullSpec xs m Q X → Func.wp Γ arb_mul_2exp_si.body xs m Q X := by
  rintro ⟨res, x, e, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_mul_2exp_si, arb_mul_2exp_si_body]
  obtain ⟨hrx, hmSlot0⟩ := arbUnaryPre_extract hm
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · have hvInd : vx = .indet := by
      cases vx with
      | indet => rfl
      | ball _ => simp only [ArbVal.isFinite, ↓reduceIte] at hnf; exact absurd hnf (by decide)
    subst hvInd
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbUnaryRest st res x .indet ⋆ R, hwf, by framecalc using hmSlot0, fun m1 hm1 => by
      dsimp only; wp_unfold
      exact hQ .indet m1 (fun _ _ => trivial) (fun h => by cases h)
        (fun _ _ _ h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hmSp⟩ := arbUnaryPre_split_arf_mag hm
  obtain ⟨⟨xm, xe, xsp, hwfX, hldx0, hldx1, _⟩, hmArfSlot⟩ := arfUnaryPre_extract
    (by framecalc using hmSp : (ArfUnaryPre st res x (.finite bx.mid) ⋆ _) m)
  obtain ⟨_, z, hden, hz0, helo, hehi, hqbx⟩ := hwfX
  refine core_wp_let_emin fun eminP heminI => ?_
  rcases eminP with ⟨emin, ⟨⟩⟩; dsimp only at heminI ⊢
  wp_unfold; refine ⟨xm, hldx0, ?_⟩
  fbranch hm1 hmNe1
  · have hzEq0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    have hmid0 : bx.mid = 0 := by rw [hqbx, hzEq0, dyadicVal_zero_mant]
    refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R,
      hwf, by framecalc using hmArfSlot, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    obtain ⟨hrm1, hm1Mag⟩ := magUnaryPre_extract
      (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m1)
    obtain ⟨mm, me, hwfM, hvalM, hldm0, hldm1⟩ := MagReads.load_pair hrm1
    refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨mm, me, ArfAt st res (.finite 0) ⋆ ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R, hldm0, hldm1, hwfM,
      by framecalc using hm1Mag, fun vz m2 hvz hm2 => ?_⟩
    dsimp only; rw [hvalM] at hvz
    refine wp_join0 (fun m3 => ∃ vres : ArbVal,
        (∀ r, (ArbVal.ball bx).contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) ∧
        (vres.isFinite = true → (ArbVal.ball bx).isFinite = true) ∧
        (∀ bx' br : RatBall, ArbVal.ball bx = .ball bx' → vres = .ball br →
          br.mid = bx'.mid * dyadicVal 1 e.toInt) ∧
        (ArbAt st res vres ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m3) ?_ ?_; rotate_left
    · intro Jret hJret
      wp_unfold; refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
      refine ⟨vz, _, by framecalc using hm2, ?_⟩; dsimp only
      fbranch hmf0 hmfNz
      · have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hm2 :
          (ArfUnaryRest st res x (.finite bx.mid) ⋆
            MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m2)
        have hs := arb_slot_pack (by
          have h1 := sep_mono (P' := ArfSlot res) (fun _ h =>
            arfAt_to_slot h) (by framecalc using hrest : (ArfAt st res _ ⋆ _) m2)
          have h2 := sep_mono (P' := MagSlot (res + 24#64)) (fun _ h =>
            magAt_to_slot h) (by framecalc using h1 : (MagAt (res + 24#64) _ ⋆ _) m2)
          framecalc using h2 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m2)
        refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ArbUnaryRest st res x (.ball bx) ⋆ R, hwf, by framecalc using hs, fun m3 hm3 =>
          by
          dsimp only; exact hJret m3 ⟨.indet, fun _ _ => trivial, (fun h => absurd h (by decide)),
            (fun _ _ _ h => nomatch h), by framecalc using hm3⟩⟩
      · obtain ⟨rz, rfl⟩ : ∃ rz, vz = some rz := by
          cases vz with | none => simp at hmfNz | some q => exact ⟨q, rfl⟩
        obtain ⟨_, _, hwfRz, hvalRz, _, _⟩ := MagReads.load_pair (MagReads.of_magAt
          (by framecalc using hm2 : (MagAt (res + 24#64) (some rz) ⋆ _) m2))
        have hrznn : 0 ≤ rz := magVal_nonneg hwfRz hvalRz
        have hrzGe : bx.rad * dyadicVal 1 e.toInt ≤ rz := by
          simp only [magMul2ExpOpt, magLe] at hvz
          by_cases hr0 : bx.rad = 0
          · rw [hr0, Rat.zero_mul]; exact hrznn
          · simp only [hr0, ↓reduceIte] at hvz; exact hvz
        have hres := arb_at_pack (v := .ball ⟨0, rz, hrznn⟩) ⟨rfl, rfl⟩
          (by framecalc using hm2 : (ArfAt st res (.finite 0) ⋆ MagAt (res + 24#64) (some rz) ⋆
            _) m2)
        have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hres :
          (ArfUnaryRest st res x (.finite bx.mid) ⋆
            MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m2)
        refine hJret m2 ⟨.ball ⟨0, rz, hrznn⟩, fun r hr => ?_, fun _ => rfl,
          (fun bx' br' h1 h2 => by
            have h1' := ArbVal.ball.inj h1; have h2' := ArbVal.ball.inj h2
            rw [← h1', ← h2', hmid0, Rat.zero_mul]),
          by framecalc using hrest⟩
        have hsc := ArbVal.contains_mul_2exp hrznn hrzGe hr
        rwa [hmid0, Rat.zero_mul] at hsc
    · intro _ m3 ⟨vres, hcov, hfin, hmid, hm3⟩; dsimp only [Blocks.get_here]; rw [wp_ret]
      exact hQ vres m3 hcov hfin hmid hm3
  · have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
    refine ⟨xe, hldx1, ?_⟩
    refine wp_join0_same
      (e.toInt > arfExpBound - xe.toInt ∨ e.toInt < -arfExpBound - xe.toInt) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbUnaryRest st res x (.ball bx) ⋆
        R, hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold; exact hQ .indet m1 (fun _ _ => trivial) (fun h => by cases h)
          (fun _ _ _ h => by cases h) (by framecalc using hm1)⟩
    intro Jovf hJovf
    have hmaxSub : ((288230376151711744 : BitVec 64) - xe).toInt = arfExpBound - xe.toInt := by
      rw [bv64_toInt_sub_small
        (by rw [bv64_arfExpBound_toInt]; unfold arfExpBound at helo hehi ⊢; omega)
        (by rw [bv64_arfExpBound_toInt]; unfold arfExpBound at helo hehi ⊢; omega),
        bv64_arfExpBound_toInt]
    have hminSub : (emin - xe).toInt = -arfExpBound - xe.toInt := by
      rw [bv64_toInt_sub_small
        (by rw [heminI]; unfold arfExpBound at helo hehi ⊢; omega)
        (by rw [heminI]; unfold arfExpBound at helo hehi ⊢; omega),
        heminI]
    refine wp_join0_same (e.toInt ≤ arfExpBound - xe.toInt) ?_ ?_; rotate_left
    · intro Jc1 hJc1
      fbranch hePos heNonPos
      · fbranch heGt heLe
        · rw [hmaxSub] at heGt; wp_unfold; exact hJovf (Or.inl heGt)
        · rw [hmaxSub] at heLe; wp_unfold; exact hJc1 heLe
      · wp_unfold; exact hJc1 (by unfold arfExpBound at helo hehi ⊢; omega)
    intro _ hHiBound; dsimp only [Blocks.get_here]
    refine wp_join0_same (-arfExpBound - xe.toInt ≤ e.toInt) ?_ ?_; rotate_left
    · intro Jc2 hJc2
      fbranch heNeg heNonNeg
      · fbranch heLt heGe
        · rw [hminSub] at heLt; wp_unfold; exact hJovf (Or.inr heLt)
        · rw [hminSub] at heGe; wp_unfold; exact hJc2 heGe
      · wp_unfold; exact hJc2 (by unfold arfExpBound at helo hehi ⊢; omega)
    intro _ hLoBound; dsimp only [Blocks.get_here]
    have heHi : xe.toInt + e.toInt ≤ arfExpBound := by omega
    have heLo : -arfExpBound ≤ xe.toInt + e.toInt := by omega
    have haddE : (xe + e).toInt = xe.toInt + e.toInt :=
      bv64_toInt_add_small
        (by unfold arfExpBound at heLo heHi; omega)
        (by unfold arfExpBound at heLo heHi; omega)
    have hwfRes : ArfWord.Wf st xm (xe + e) 0#64 (.finite (bx.mid * dyadicVal 1 e.toInt)) :=
      ⟨rfl, z, hden, fun h => absurd h hzNe, by rw [haddE]; exact heLo, by rw [haddE]; exact heHi,
        by rw [hqbx, haddE, dyadicVal_mul, Int.mul_one]⟩
    obtain ⟨hok0, hok1, hok2, hm1, _⟩ := arfSlot_store_triple hwfRes
      (by framecalc using hmArfSlot : (ArfSlot res ⋆ (ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R)) m)
    wp_unfold; refine ⟨xm, hldx0, hok0, hok1, hok2, ?_⟩
    obtain ⟨hrm1, hm1Mag⟩ := magUnaryPre_extract
      (by framecalc using hm1 : (MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _)
        (storeMem (storeMem (storeMem m i64 res xm) i64 (res + 8#64) (xe + e)) i64
          (res + 16#64) 0#64))
    obtain ⟨mm, me, hwfM, hvalM, hldm0, hldm1⟩ := MagReads.load_pair hrm1
    refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨mm, me, ArfAt st res _ ⋆ ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R, hldm0, hldm1, hwfM,
      by framecalc using hm1Mag, fun vz m2 hvz hm2 => ?_⟩
    dsimp only; rw [hvalM] at hvz
    refine wp_join0 (fun m3 => ∃ vres : ArbVal,
        (∀ r, (ArbVal.ball bx).contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) ∧
        (vres.isFinite = true → (ArbVal.ball bx).isFinite = true) ∧
        (∀ bx' br : RatBall, ArbVal.ball bx = .ball bx' → vres = .ball br →
          br.mid = bx'.mid * dyadicVal 1 e.toInt) ∧
        (ArbAt st res vres ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m3) ?_ ?_; rotate_left
    · intro Jret hJret
      wp_unfold; refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
      refine ⟨vz, _, by framecalc using hm2, ?_⟩; dsimp only
      fbranch hmf0 hmfNz
      · have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hm2 :
          (ArfUnaryRest st res x (.finite bx.mid) ⋆
            MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m2)
        have hs := arb_slot_pack (by
          have h1 := sep_mono (P' := ArfSlot res) (fun _ h =>
            arfAt_to_slot h) (by framecalc using hrest : (ArfAt st res _ ⋆ _) m2)
          have h2 := sep_mono (P' := MagSlot (res + 24#64)) (fun _ h =>
            magAt_to_slot h) (by framecalc using h1 : (MagAt (res + 24#64) _ ⋆ _) m2)
          framecalc using h2 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m2)
        refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ArbUnaryRest st res x (.ball bx) ⋆ R, hwf, by framecalc using hs, fun m3 hm3 =>
          by
          dsimp only; exact hJret m3 ⟨.indet, fun _ _ => trivial, (fun h => absurd h (by decide)),
            (fun _ _ _ h => nomatch h), by framecalc using hm3⟩⟩
      · obtain ⟨rz, rfl⟩ : ∃ rz, vz = some rz := by
          cases vz with | none => simp at hmfNz | some q => exact ⟨q, rfl⟩
        obtain ⟨_, _, hwfRz, hvalRz, _, _⟩ := MagReads.load_pair (MagReads.of_magAt
          (by framecalc using hm2 : (MagAt (res + 24#64) (some rz) ⋆ _) m2))
        have hrznn : 0 ≤ rz := magVal_nonneg hwfRz hvalRz
        have hrzGe : bx.rad * dyadicVal 1 e.toInt ≤ rz := by
          simp only [magMul2ExpOpt, magLe] at hvz
          by_cases hr0 : bx.rad = 0
          · rw [hr0, Rat.zero_mul]; exact hrznn
          · simp only [hr0, ↓reduceIte] at hvz; exact hvz
        have hres := arb_at_pack (v := .ball ⟨bx.mid * dyadicVal 1 e.toInt, rz, hrznn⟩) ⟨rfl, rfl⟩
          (by framecalc using hm2 :
            (ArfAt st res (.finite (bx.mid * dyadicVal 1 e.toInt)) ⋆ MagAt (res + 24#64) (some rz) ⋆
              _) m2)
        have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hres :
          (ArfUnaryRest st res x (.finite bx.mid) ⋆
            MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m2)
        exact hJret m2 ⟨.ball ⟨bx.mid * dyadicVal 1 e.toInt, rz, hrznn⟩,
          fun r hr => ArbVal.contains_mul_2exp hrznn hrzGe hr, fun _ => rfl,
          (fun bx' br' h1 h2 => by
            have h1' := ArbVal.ball.inj h1; have h2' := ArbVal.ball.inj h2
            rw [← h1', ← h2']),
          by framecalc using hrest⟩
    · intro _ m3 ⟨vres, hcov, hfin, hmid, hm3⟩; dsimp only [Blocks.get_here]; rw [wp_ret]
      exact hQ vres m3 hcov hfin hmid hm3

/-! ## 3. Ball Comparisons & Unique Integer Extraction (`19`–`23`) -/

theorem arb_cmp_prec_wp (Γ : Env) (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec) :
    ∀ xs m Q X, arbCmpPrecFullSpec xs m Q X → Func.wp Γ arb_cmp_prec.body xs m Q X := by
  rintro ⟨pool, x, y, ⟨⟩⟩ m Q X ⟨st, vx, vy, R, hwf, hrx, hry, hm, hQ⟩
  dsimp only [Func.wp, arb_cmp_prec, arb_cmp_prec_body]
  obtain ⟨mvx, _, _, ⟨xm, _, _, hwfX, hldx0, _, _⟩, _⟩ := hrx
  obtain ⟨mvy, _, _, ⟨ym, _, _, hwfY, hldy0, _, _⟩, _⟩ := hry
  have hdx : ∃ zx, BigInt.Denotes st xm zx := by
    cases mvx with
    | finite _ => obtain ⟨_, zx, h, _⟩ := hwfX; exact ⟨zx, h⟩
    | posInf => obtain ⟨_, rfl, _⟩ := hwfX; exact ⟨0, BigInt.Denotes.zero st⟩
    | negInf => obtain ⟨_, rfl, _⟩ := hwfX; exact ⟨0, BigInt.Denotes.zero st⟩
    | nan => obtain ⟨_, rfl, _⟩ := hwfX; exact ⟨0, BigInt.Denotes.zero st⟩
  have hdy : ∃ zy, BigInt.Denotes st ym zy := by
    cases mvy with
    | finite _ => obtain ⟨_, zy, h, _⟩ := hwfY; exact ⟨zy, h⟩
    | posInf => obtain ⟨_, rfl, _⟩ := hwfY; exact ⟨0, BigInt.Denotes.zero st⟩
    | negInf => obtain ⟨_, rfl, _⟩ := hwfY; exact ⟨0, BigInt.Denotes.zero st⟩
    | nan => obtain ⟨_, rfl, _⟩ := hwfY; exact ⟨0, BigInt.Denotes.zero st⟩
  obtain ⟨zx, hdx⟩ := hdx; obtain ⟨zy, hdy⟩ := hdy
  wp_unfold; refine ⟨xm, hldx0, ?_⟩; fcall! hBitlen
  refine ⟨ym, hldy0, ?_⟩; fcall! hBitlen
  fjoin_vars (inv := fun p ml => m = ml)
  · rintro rfl
    fbranch hlt hge
    · wp_unfold; exact hQ 64#64 (by decide) (by decide)
    · fjoin_vars (inv := fun r ml => m = ml ∧ 64 ≤ r.toNat ∧ r.toNat ≤ 2048)
      · rintro ⟨rfl, hlo, hhi⟩; wp_unfold; exact hQ r hlo hhi
      · fbranch hgt hle
        · wp_unfold; exact hJ 2048#64 m ⟨rfl, by decide, by decide⟩
        · wp_unfold; exact hJ p m ⟨rfl, hge, hle⟩
  · fbranch _h1 _h2 <;> (wp_unfold; exact hJ _ m rfl)

theorem arb_overlaps_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hCmpPrec : Γ.Has "arb_cmp_prec" arbCmpPrecFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hCz : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec) :
    ∀ xs m Q X, arbOverlapsFullSpec xs m Q X → Func.wp Γ arb_overlaps.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_overlaps, arb_overlaps_body]
  obtain ⟨hrx, hry⟩ := arbCmpPair_extract (by framecalc using hm : (ArbCmpPair st x y vx vy ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch _h1 _h2
  · wp_unfold; exact hQ 1#64 st m (Or.inr rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch _h1 _h2
  · wp_unfold; exact hQ 1#64 st m (Or.inr rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      wp_unfold; exact hQ 1#64 st mF (Or.inr rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) (by framecalc using hmF))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1D := sep_mono (P' := ArbSlot scrPtr) (fun _ h => arb_region40_to_slot h)
    (by framecalc using hm1 : (region scrPtr 40 ⋆ _) m1)
  obtain ⟨hrx1, hry1⟩ :=
    arbCmpPair_extract (by framecalc using hm1D : (ArbCmpPair st x y vx vy ⋆ _) m1)
  obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1D : (ArbCtxPtrs ctx poolPtr st (scrPtr + 40#64) (scrCap - 40) ⋆ _) m1)
  fjoin_vars (inv := fun ov m3 => ∃ st' : PoolState,
      st'.Wf ∧ st.Extends st' ∧ (ov = 0#64 ∨ ov = 1#64) ∧
      (ov = 0#64 → ∀ r, ¬ (vx.contains r ∧ vy.contains r)) ∧
      (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
        ArbCmpPair st' x y vx vy ⋆ R) m3)
  · rintro ⟨st', hwf', hExt', h01, hdisj, hm3⟩
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
        (by framecalc using hm3 :
          (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            (ArbCmpPair st' x y vx vy ⋆ R)) m3)
    wp_unfold; exact ⟨hok1, hok2, hQ ov st' _ h01 hwf' hExt' hdisj (by framecalc using hctxF)⟩
  · wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
    refine wp_call_spec hCmpPrec ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, vy, _, hwf, hrx1, hry1, by framecalc using hm1U, fun prec _ _ => ?_⟩; dsimp only
    obtain ⟨_, _, hm1Bin, hBack⟩ := arbCmpPair_to_binPre_fresh
      (by framecalc using hm1D : (ArbSlot scrPtr ⋆ ArbCmpPair st x y vx vy ⋆ _) m1)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 40#64, st, scrCap - 40, vx, vy, R, hwf, by framecalc using hm1Bin,
      fun rc st' vdiff m2 _ hwf' hExt' => ?_⟩
    constructor
    · intro h1 hsub _ hm2; subst h1; dsimp only
      fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      have hm2P := hBack st' m2 _ (by framecalc using hm2)
      obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack
        (by framecalc using hm2P : (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆
          _) m2)
      wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2U), ?_⟩
      refine wp_call_spec hCz ?_; dsimp only [vals, Arg.val]
      refine ⟨st', vdiff, _, hwf', ArbReads.of_arbAt
        (by framecalc using hm2P), by framecalc using hm2U,
        fun ov h01 h0iff => ?_⟩; dsimp only
      have hm2R := sep_mono (P' := region scrPtr 40) (fun _ h => arbAt_to_region40 h)
        (by framecalc using hm2P : (ArbAt st' scrPtr _ ⋆ _) m2)
      exact hJ ov m2 ⟨st', hwf', hExt', h01, fun h0 =>
        ArbVal.overlaps_false_of_sub_nonzero (fun rx ry hx hy =>
          hsub rx ry hx hy trivial) (h0iff.mp h0),
        by framecalc using hm2R⟩
    · intro h0 hm2; subst h0; dsimp only
      fbranch h0' _h; · exact absurd rfl h0'
      have hm2P := hBack st' m2 _ (by framecalc using hm2)
      have hm2R := sep_mono (P' := region scrPtr 40) (fun _ h => arb_slot_to_region40 h)
        (by framecalc using hm2P : (ArbSlot scrPtr ⋆ _) m2)
      exact hJ 1#64 m2 ⟨st', hwf', hExt', Or.inr rfl, fun h =>
        absurd h (by decide), by framecalc using hm2R⟩

theorem arb_gt_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hCmpPrec : Γ.Has "arb_cmp_prec" arbCmpPrecFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec) :
    ∀ xs m Q X, arbGtFullSpec xs m Q X → Func.wp Γ arb_gt.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_gt, arb_gt_body]
  obtain ⟨hrx, hry⟩ := arbCmpPair_extract (by framecalc using hm : (ArbCmpPair st x y vx vy ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch _h1 _h2
  · wp_unfold; exact hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch _h1 _h2
  · wp_unfold; exact hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      wp_unfold; exact hQ 0#64 st mF (Or.inl rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) (by framecalc using hmF))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1D := sep_mono (P' := ArbSlot scrPtr) (fun _ h => arb_region40_to_slot h)
    (by framecalc using hm1 : (region scrPtr 40 ⋆ _) m1)
  obtain ⟨hrx1, hry1⟩ :=
    arbCmpPair_extract (by framecalc using hm1D : (ArbCmpPair st x y vx vy ⋆ _) m1)
  obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1D : (ArbCtxPtrs ctx poolPtr st (scrPtr + 40#64) (scrCap - 40) ⋆ _) m1)
  fjoin_vars (inv := fun pos m3 => ∃ st' : PoolState,
      st'.Wf ∧ st.Extends st' ∧ (pos = 0#64 ∨ pos = 1#64) ∧
      (pos = 1#64 → ∀ rx ry, vx.contains rx → vy.contains ry → ry < rx) ∧
      (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
        ArbCmpPair st' x y vx vy ⋆ R) m3)
  · rintro ⟨st', hwf', hExt', h01, hgt, hm3⟩
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
        (by framecalc using hm3 :
          (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            (ArbCmpPair st' x y vx vy ⋆ R)) m3)
    wp_unfold; exact ⟨hok1, hok2, hQ pos st' _ h01 hwf' hExt' hgt (by framecalc using hctxF)⟩
  · wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
    refine wp_call_spec hCmpPrec ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, vy, _, hwf, hrx1, hry1, by framecalc using hm1U, fun prec _ _ => ?_⟩; dsimp only
    obtain ⟨_, _, hm1Bin, hBack⟩ := arbCmpPair_to_binPre_fresh
      (by framecalc using hm1D : (ArbSlot scrPtr ⋆ ArbCmpPair st x y vx vy ⋆ _) m1)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 40#64, st, scrCap - 40, vx, vy, R, hwf, by framecalc using hm1Bin,
      fun rc st' vdiff m2 _ hwf' hExt' => ?_⟩
    constructor
    · intro h1 hsub _ hm2; subst h1; dsimp only
      fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      have hm2P := hBack st' m2 _ (by framecalc using hm2)
      obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack
        (by framecalc using hm2P : (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆
          _) m2)
      wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2U), ?_⟩
      refine wp_call_spec hPos ?_; dsimp only [vals, Arg.val]
      refine ⟨st', vdiff, _, hwf', ArbReads.of_arbAt
        (by framecalc using hm2P), by framecalc using hm2U,
        fun pos h01 _ hposSound => ?_⟩; dsimp only
      have hm2R := sep_mono (P' := region scrPtr 40) (fun _ h => arbAt_to_region40 h)
        (by framecalc using hm2P : (ArbAt st' scrPtr _ ⋆ _) m2)
      exact hJ pos m2 ⟨st', hwf', hExt', h01, fun h1 =>
        ArbVal.gt_of_sub_positive (fun rx ry hx hy => hsub rx ry hx hy trivial) (hposSound h1),
        by framecalc using hm2R⟩
    · intro h0 hm2; subst h0; dsimp only
      fbranch h0' _h; · exact absurd rfl h0'
      have hm2P := hBack st' m2 _ (by framecalc using hm2)
      have hm2R := sep_mono (P' := region scrPtr 40) (fun _ h => arb_slot_to_region40 h)
        (by framecalc using hm2P : (ArbSlot scrPtr ⋆ _) m2)
      exact hJ 0#64 m2 ⟨st', hwf', hExt', Or.inl rfl, fun h =>
        absurd h (by decide), by framecalc using hm2R⟩

theorem arb_lt_wp (Γ : Env) (hGt : Γ.Has "arb_gt" arbGtFullSpec) :
    ∀ xs m Q X, arbLtFullSpec xs m Q X → Func.wp Γ arb_lt.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_lt, arb_lt_body]
  have hmC := sep_mono (P' := ArbCmpPair st y x vy vx) (fun _ h => arbCmpPair_comm h)
    (by framecalc using hm : (ArbCmpPair st x y vx vy ⋆ _) m)
  refine wp_call_spec hGt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vy, vx, R, hwf, by framecalc using hmC,
    fun rc st' m' h01 hwf' hExt' hgt hm' => ?_⟩
  dsimp only; wp_unfold
  have hmC' := sep_mono (P' := ArbCmpPair st' x y vx vy) (fun _ h => arbCmpPair_comm h)
    (by framecalc using hm' : (ArbCmpPair st' y x vy vx ⋆ _) m')
  exact hQ rc st' m' h01 hwf' hExt' (fun h1 rx ry hx hy =>
    hgt h1 ry rx hy hx) (by framecalc using hmC')

theorem arb_get_unique_fmpz_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlOomSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hCmpAbs : Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec)
    (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndOomSpec)
    (hBiSub : Γ.Has "bi_sub" biSubOomSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) :
    ∀ xs m Q X, arbGetUniqueFmpzFullSpec xs m Q X →
      Func.wp Γ arb_get_unique_fmpz.body xs m Q X := by
  rintro ⟨ctx, zOut, x, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, oldZ, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_get_unique_fmpz, arb_get_unique_fmpz_body]
  obtain ⟨hokZ, hm1⟩ := store_cell64 1#64 (by framecalc using hm : (cell64 zOut oldZ ⋆ _) m)
  wp_unfold; refine ⟨hokZ, ?_⟩
  have hrx := ArbReads.of_arbAt (by framecalc using hm1 : (ArbAt st x vx ⋆
    _) (storeMem m i64 zOut 1#64))
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · wp_unfold; exact hQ 0#64 1#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) (by framecalc using hm1)
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩ := hrf
  have hrf' : ArfReads st (storeMem m i64 zOut 1#64) x (.finite bx.mid) :=
    ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩
  obtain ⟨rman, rexp, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrm
  have hrFin : rman ≠ magInfMan := fun h => by
    have := (magWord_val_is_inf_iff hwfR).mpr h; rw [hvalR] at this; cases this
  obtain ⟨_, z, hden, _, helo, hehi, hqbx⟩ := hwfX
  refine wp_join0_same (rman = 0#64 ∨ rexp.toInt < 0) ?_ ?_; rotate_left
  · intro Jrad hJrad
    refine ⟨rman, hldr0, ?_⟩; fbranch hrmNz hrm0
    · wp_unfold
      refine ⟨rexp, by rw [BitVec.add_assoc] at hldr1; exact hldr1, ?_⟩; fbranch hreGe hreLt
      · exact hQ 0#64 1#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
          (fun h => absurd h (by decide)) (by framecalc using hm1)
      · exact hJrad (Or.inr hreLt)
    · wp_unfold; exact hJrad (Or.inl hrm0)
  intro _ hradCond; dsimp only [Blocks.get_here]
  have hradHalf : bx.rad < 1 / 2 := magWord_lt_half_of_exp_neg hwfR hrFin hradCond hvalR
  obtain ⟨hcap58, hscrPos, hscrFit, hm1U⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm1 :
      (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) (storeMem m i64 zOut 1#64))
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), xm, hldx0, ?_⟩
  fbranch hxm1 hxmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hxm1
    have hmid0 : bx.mid = 0 := by rw [hqbx, hz0, dyadicVal_zero_mant]
    have h0in : (ArbVal.ball bx).contains (CReal.ofRat (0 : Int)) := by
      rw [Rat.intCast_zero, ← hmid0]; exact CReal.inBall_ofRat.mpr ⟨by have := bx.rad_nonneg; grind,
        by have := bx.rad_nonneg; grind⟩
    exact hQ 1#64 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (fun _ => ⟨0, BigInt.Denotes.zero st, h0in, ArbVal.unique_int_of_rad_lt_half hradHalf h0in⟩)
      (by framecalc using hm1)
  have hzNe : z ≠ 0 := fun h0 => hxmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  refine ⟨xe, hldx1, ?_⟩
  fbranch hxeGe0 hxeLt0
  · refine ⟨xe, hldx1, ?_⟩
    fbranch hshGt hshLe
    · exact hQ 0#64 1#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) (by framecalc using hm1)
    refine ⟨xm, hldx0, ?_⟩
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, _, hwf, hden, by framecalc using hm1U, fun nh st1 m2 hwf1 hExt1 _ hnSpec hm2 =>
      ?_⟩
    dsimp only
    have hm2x := sep_mono (P' := ArbAt st1 x (.ball bx)) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hm2 : (ArbAt st x _ ⋆ _) m2)
    have hctx2 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm2x :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
        region scrPtr scrCap ⋆ (cell64 zOut 1#64 ⋆ ArbAt st1 x (.ball bx) ⋆ R)) m2)
    fbranch hn0 hnNz
    · wp_unfold; exact hQ 0#64 1#64 st1 m2 (Or.inl rfl) hwf1 hExt1 (fun h => absurd h (by decide))
        (by framecalc using hctx2)
    have hdenN := hnSpec.resolve_left hnNz
    obtain ⟨hokN, hm3⟩ := store_cell64 nh (by framecalc using hctx2 : (cell64 zOut 1#64 ⋆ _) m2)
    have hxeN : (xe.toNat : Int) = xe.toInt := by
      have := xe.toInt_eq_toNat_cond; unfold arfExpBound at helo hehi; omega
    have hmidEq : bx.mid = ((z * ((2 ^ xe.toNat : Nat) : Int) : Int) : Rat) := by
      rw [hqbx, dyadicVal_eq_mul_zpow, ← hxeN, Rat.zpow_natCast, Rat.intCast_mul,
        Rat.intCast_natCast, Rat.natCast_pow]; rfl
    have hnin : (ArbVal.ball bx).contains (CReal.ofRat ((z * ((2 ^ xe.toNat : Nat) : Int) : Int) :
      Rat)) := by
      rw [← hmidEq]; exact CReal.inBall_ofRat.mpr ⟨by have := bx.rad_nonneg; grind,
        by have := bx.rad_nonneg; grind⟩
    wp_unfold; refine ⟨hokN, hQ 1#64 nh st1 _ (Or.inr rfl) hwf1 hExt1 (fun _ =>
      ⟨z * ((2 ^ xe.toNat : Nat) : Int), hdenN, hnin,
        ArbVal.unique_int_of_rad_lt_half hradHalf hnin⟩) (by framecalc using hm3)⟩
  · -- `xe < 0`: `sh = -xe > 0`
    have hshN : (0#64 - xe).toNat = (-xe.toInt).toNat := by
      have hi := bv64_toInt_sub_small (a := 0#64) (c := xe)
        (by rw [bv64_zero_toInt]; unfold arfExpBound at helo hehi; omega)
        (by rw [bv64_zero_toInt]; unfold arfExpBound at helo hehi; omega)
      rw [bv64_zero_toInt] at hi; have := (0#64 - xe).toInt_eq_toNat_cond
      unfold arfExpBound at helo hehi; omega
    refine ⟨xe, hldx1, xm, hldx0, ?_⟩; fcall! hBitlen
    fbranch hshBig hshSmall
    · fjoin_vars (inv := fun rc ml => storeMem m i64 zOut 1#64 = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 → (ArbVal.ball bx).contains (CReal.ofRat (0 : Int))))
      · rintro ⟨rfl, h01, h1in⟩; wp_unfold
        exact hQ rc 1#64 st _ h01 hwf (PoolState.Extends.refl st) (fun h1 =>
          ⟨0, BigInt.Denotes.zero st, h1in h1, ArbVal.unique_int_of_rad_lt_half hradHalf (h1in h1)⟩)
          (by framecalc using hm1)
      · wp_unfold; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
        refine ⟨st, .finite bx.mid, some bx.rad, _, hwf, hrf', hrm, by framecalc using hm1U,
          fun cmp hcmp => ?_⟩; dsimp only
        have hiff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).1
        fbranch hle _h
        · wp_unfold; refine hJ 1#64 _ ⟨rfl, Or.inr rfl, fun _ => ?_⟩
          rw [Rat.intCast_zero]; exact (ArbVal.contains_zero_ball_iff bx).mpr (hiff.mp hle)
        · wp_unfold; exact hJ 0#64 _ ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · obtain ⟨_, _, ⟨rfl, rfl⟩, hm1X⟩ :=
        arb_at_unpack (by framecalc using hm1U :
          (ArbAt st x (.ball bx) ⋆ _) (storeMem m i64 zOut 1#64))
      obtain ⟨xm', xe', xsp', hwfX', hm1C⟩ :=
        arfAt_unpack (by framecalc using hm1X :
          (ArfAt st x (.finite bx.mid) ⋆ _) (storeMem m i64 zOut 1#64))
      have hxmEq : xm' = xm :=
        Option.some.inj ((loadVal_cell64 (by framecalc using hm1C)).symm.trans hldx0)
      have hxeEq : xe' = xe :=
        Option.some.inj ((loadVal_cell64 (by framecalc using hm1C)).symm.trans hldx1)
      subst xm'; subst xe'
      have hxsp0 : xsp' = 0#64 := hwfX'.1
      subst hxsp0
      let XCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) 0#64 ⋆
        MagAt (x + 24#64) (some bx.rad)
      have hrepackX : ∀ {st' : PoolState} {P : Mem 64 → Prop} {m' : Mem 64},
          st.Extends st' → (XCells ⋆ P) m' → (ArbAt st' x (.ball bx) ⋆ P) m' :=
        fun {st'} {P} {m'} hExt hm' => by
          have ha := arfAt_pack (ArfWord.Wf.mono hExt hwfX')
            (by dsimp only [XCells] at hm'; framecalc using hm' :
              (cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) 0#64 ⋆ _) m')
          exact arb_at_pack (v := .ball bx) ⟨rfl, rfl⟩ (by framecalc using ha :
            (ArfAt st' x (.finite bx.mid) ⋆ MagAt (x + 24#64) (some bx.rad) ⋆ _) m')
      refine ⟨xm, hldx0, ?_⟩
      refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, XCells ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          cell64 zOut 1#64 ⋆ R,
        hwf, hden, by dsimp only [XCells]; framecalc using hm1C,
        fun nh _ st1 m2 hwf1 hExt1 hnSpec hm2 => ?_⟩
      dsimp only
      fbranch hn0 hnNz
      · have hm2x := hrepackX hExt1 (by framecalc using hm2 : (XCells ⋆ _) m2)
        have hctx2 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm2x :
          (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
            region scrPtr scrCap ⋆ (cell64 zOut 1#64 ⋆ ArbAt st1 x (.ball bx) ⋆ R)) m2)
        wp_unfold; exact hQ 0#64 1#64 st1 m2 (Or.inl rfl) hwf1 hExt1
          (fun h => absurd h (by decide)) (by framecalc using hctx2)
      obtain ⟨zn, hdenN, _⟩ := hnSpec.resolve_left hnNz
      refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zn, XCells ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          cell64 zOut 1#64 ⋆ R,
        hwf1, hdenN, by framecalc using hm2,
        fun nSh st2 m3 hwf2 hExt2 _ hnShSpec hm3 => ?_⟩
      dsimp only
      have hExt12 := PoolState.Extends.trans hExt1 hExt2
      fbranch hnSh0 hnShNz
      · have hm3x := hrepackX hExt12 (by framecalc using hm3 : (XCells ⋆ _) m3)
        have hctx3 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm3x :
          (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
            region scrPtr scrCap ⋆ (cell64 zOut 1#64 ⋆ ArbAt st2 x (.ball bx) ⋆ R)) m3)
        wp_unfold; exact hQ 0#64 1#64 st2 m3 (Or.inl rfl) hwf2 hExt12
          (fun h => absurd h (by decide)) (by framecalc using hctx3)
      have hdenNSh := hnShSpec.resolve_left hnShNz
      have hldx0_3 : loadVal m3 i64 x = some xm :=
        loadVal_cell64 (by dsimp only [XCells] at hm3; framecalc using hm3)
      refine ⟨xm, hldx0_3, ?_⟩
      refine wp_call_spec hBiSub ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, z, zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int),
        XCells ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          cell64 zOut 1#64 ⋆ R,
        hwf2, BigInt.Denotes.mono hExt12 hden, hdenNSh, by framecalc using hm3,
        fun dm st3 m4 hwf3 hExt3 hdmSpec hm4 => ?_⟩
      dsimp only
      have hExt13 := PoolState.Extends.trans hExt12 hExt3
      have hctx4 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm4 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st3 ⋆
          region scrPtr scrCap ⋆ (XCells ⋆ cell64 zOut 1#64 ⋆ R)) m4)
      fbranch hdm0 hdmNz
      · have hm4x := hrepackX hExt13 (by framecalc using hctx4 : (XCells ⋆ _) m4)
        wp_unfold; exact hQ 0#64 1#64 st3 m4 (Or.inl rfl) hwf3 hExt13
          (fun h => absurd h (by decide)) (by framecalc using hm4x)
      have hdenDm := hdmSpec.resolve_left hdmNz
      obtain ⟨_, _, _, hm4U⟩ := arbCtxPtrs_unpack hctx4
      wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hm4U),
        BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hm4U), ?_⟩
      refine arb_ctx_alloc_one_wp hAlloc (sz := 24) (by decide) (by decide) (by decide) hctx4
        (fun mF hmF => by
          fbranch _h hne; rotate_left; · exact absurd rfl hne
          have hmFx := hrepackX hExt13 (by framecalc using hmF : (XCells ⋆ _) mF)
          wp_unfold; exact hQ 0#64 1#64 st3 mF (Or.inl rfl) hwf3 hExt13
            (fun h => absurd h (by decide)) (by framecalc using hmFx))
        fun m5 _ _ _ h24Le hscrNz hm5 => ?_
      fbranch h0 _h; · exact absurd h0 hscrNz
      have hm5D := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
        (by framecalc using hm5 : (region scrPtr 24 ⋆ _) m5)
      have hdiffVal : dyadicVal (z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int)) xe.toInt =
          bx.mid - (zn : Rat) := by
        have h1 := dyadicVal_shift_int zn (0#64 - xe).toNat 0
        rw [dyadicVal_zero_exp,
          show (0 : Int) - ((0#64 - xe).toNat : Int) = xe.toInt by omega,
          dyadicVal_eq_mul_zpow] at h1
        rw [hqbx, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, ← h1, Rat.intCast_sub]
        grind
      refine wp_join0 (fun m6 => ∃ dmV : ArfVal, dmV = .finite (bx.mid - (zn : Rat)) ∧
          (ArfAt st3 scrPtr dmV ⋆ ArbCtxPtrs ctx poolPtr st3 (scrPtr + 24#64) (scrCap - 24) ⋆
            cell64 zOut 1#64 ⋆ ArbAt st3 x (.ball bx) ⋆ R) m6) ?_ ?_; rotate_left
      · intro Jd hJd
        fbranch hdm1 hdmNe1
        · have hdmZ : z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int) = 0 :=
            (BigInt.Denotes.eq_one_iff hdenDm).mp hdm1
          have h0Eq : bx.mid - (zn : Rat) = 0 := by rw [← hdiffVal, hdmZ, dyadicVal_zero_mant]
          refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st3, _, hwf3, by framecalc using hm5D, fun m6 hm6 => by
            dsimp only; wp_unfold
            have hm6x := hrepackX hExt13 (by dsimp only [XCells]; framecalc using hm6 :
              (XCells ⋆ _) m6)
            exact hJd m6 ⟨.finite 0, by rw [h0Eq], by framecalc using hm6x⟩⟩
        · have hdmNe : z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int) ≠ 0 :=
            fun h0 => hdmNe1 ((BigInt.Denotes.eq_one_iff hdenDm).mpr h0)
          have hwfD : ArfWord.Wf st3 dm xe 0#64 (.finite (bx.mid - (zn : Rat))) :=
            ⟨rfl, z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int), hdenDm,
              fun h => absurd h hdmNe, helo, hehi, hdiffVal.symm⟩
          obtain ⟨w0, w1, w2, hm5u⟩ := arfSlot_unpack
            (by framecalc using hm5D : (ArfSlot scrPtr ⋆ _) m5)
          obtain ⟨hok0, hm6a⟩ := store_cell64 dm
            (by framecalc using hm5u : (cell64 scrPtr w0 ⋆ _) m5)
          have hldx1_6 : loadVal (storeMem m5 i64 scrPtr dm) i64 (x + 8#64) = some xe :=
            loadVal_cell64 (by framecalc using hm6a)
          obtain ⟨hok1, hm6b⟩ := store_cell64 xe
            (by framecalc using hm6a : (cell64 (scrPtr + 8#64) w1 ⋆ _) (storeMem m5 i64 scrPtr dm))
          obtain ⟨hok2, hm6c⟩ := store_cell64 0#64
            (by framecalc using hm6b : (cell64 (scrPtr + 16#64) w2 ⋆ _)
              (storeMem (storeMem m5 i64 scrPtr dm) i64 (scrPtr + 8#64) xe))
          have hm6 := arfAt_pack hwfD (by framecalc using hm6c :
            (cell64 scrPtr dm ⋆ cell64 (scrPtr + 8#64) xe ⋆ cell64 (scrPtr + 16#64) 0#64 ⋆ _)
              (storeMem (storeMem (storeMem m5 i64 scrPtr dm) i64 (scrPtr + 8#64) xe)
                i64 (scrPtr + 16#64) 0#64))
          have hm6x := hrepackX hExt13 (by dsimp only [XCells]; framecalc using hm6 :
            (XCells ⋆ _) (storeMem (storeMem (storeMem m5 i64 scrPtr dm) i64 (scrPtr + 8#64) xe)
              i64 (scrPtr + 16#64) 0#64))
          wp_unfold; refine ⟨hok0, xe, hldx1_6, hok1, hok2, ?_⟩
          exact hJd _ ⟨.finite (bx.mid - (zn : Rat)), rfl, by framecalc using hm6x⟩
      intro _ m6 ⟨dmV, hdmEq, hm6⟩; subst hdmEq; dsimp only [Blocks.get_here]
      obtain ⟨_, _, _, hm6U⟩ := arbCtxPtrs_unpack
        (by framecalc using hm6 : (ArbCtxPtrs ctx poolPtr st3 (scrPtr + 24#64) (scrCap - 24) ⋆
          _) m6)
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrm6⟩ :=
        ArbReads.of_arbAt (by framecalc using hm6 : (ArbAt st3 x _ ⋆ _) m6)
      wp_unfold; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, .finite (bx.mid - (zn : Rat)), some bx.rad, _, hwf3,
        ArfReads.of_arfAt (by framecalc using hm6), hrm6, by framecalc using hm6U,
        fun cmp hcmp => ?_⟩; dsimp only
      have hiff := (arf_cmp_abs_mag_le_zero_iff (hcmp (bx.mid - (zn : Rat)) bx.rad rfl rfl)).1
      have hR24 := arfAt_to_region24_sep (by framecalc using hm6 : (ArfAt st3 scrPtr _ ⋆ _) m6)
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 24) hcap58 hscrPos hscrFit h24Le
          (by framecalc using hR24 :
            (ArbCtxPtrs ctx poolPtr st3 (scrPtr + 24#64) (scrCap - 24) ⋆ region scrPtr 24 ⋆
              (cell64 zOut 1#64 ⋆ ArbAt st3 x (.ball bx) ⋆ R)) m6)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      fbranch hle _h
      · obtain ⟨hokZ', hmF⟩ := store_cell64 nh (by framecalc using hctxF :
          (cell64 zOut 1#64 ⋆ _)
            (storeMem (storeMem m6 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
              (BitVec.ofNat 64 scrCap)))
        have hnin : (ArbVal.ball bx).contains (CReal.ofRat (zn : Rat)) := by
          have habs := hiff.mp hle
          exact CReal.inBall_ofRat.mpr (inBall_iff_abs.mpr (by rwa [Rat.abs_sub_comm]))
        refine ⟨hokZ', hQ 1#64 nh st3 _ (Or.inr rfl) hwf3 hExt13 (fun _ =>
          ⟨zn, BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt3) hdenN, hnin,
            ArbVal.unique_int_of_rad_lt_half hradHalf hnin⟩) (by framecalc using hmF)⟩
      · exact hQ 0#64 1#64 st3 _ (Or.inl rfl) hwf3 hExt13
          (fun h => absurd h (by decide)) (by framecalc using hctxF)

end

end LeanQbe.T.Examples.Flint.Proofs
