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

private theorem rat_lt_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b < a :=
  (Rat.not_le).mp h

private theorem rat_not_le_of_lt {a b : Rat} (h : a < b) : ¬ b ≤ a :=
  (Rat.not_le).mpr h

private theorem rat_not_lt_of_lt {a b : Rat} (h : a < b) : ¬ b < a :=
  (Rat.not_lt).mpr (Rat.le_of_lt h)

private theorem rat_lt_of_not_lt_not_eq {a b : Rat} (h1 : ¬ a < b) (h2 : a ≠ b) : b < a :=
  Rat.lt_iff_le_and_ne.mpr ⟨(Rat.not_lt).mp h1, h2.symm⟩

private theorem rat_eq_zero_of_not_lt_not_gt {q : Rat} (h1 : ¬ q < 0) (h2 : ¬ 0 < q) : q = 0 :=
  Rat.le_antisymm ((Rat.not_lt).mp h2) ((Rat.not_lt).mp h1)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_iff_le_and_ne.mpr ⟨Rat.le_trans h1 (Rat.le_of_lt h2), fun h =>
    (Rat.lt_iff_le_and_ne.mp h2).2 (Rat.le_antisymm (Rat.le_of_lt h2) (h ▸ h1))⟩

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_iff_le_and_ne.mpr ⟨Rat.le_trans (Rat.le_of_lt h1) h2, fun h =>
    (Rat.lt_iff_le_and_ne.mp h1).2 (Rat.le_antisymm (Rat.le_of_lt h1) (h ▸ h2))⟩

private theorem rat_inBall_mid {mid rad : Rat} (hr : 0 ≤ rad) :
    mid - rad ≤ mid ∧ mid ≤ mid + rad := by
  constructor
  · have hneg : -rad ≤ 0 := by simpa using Rat.neg_le_neg hr
    have := (Rat.add_le_add_left (c := mid)).mpr hneg
    simpa [Rat.sub_eq_add_neg, Rat.add_zero] using this
  · have := (Rat.add_le_add_left (c := mid)).mpr hr
    simpa [Rat.add_zero] using this

private theorem wp_store2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ctx v1 v2 : BitVec 64} {k : Expr Val Cont rs}
    (h1 : storeOk m i64 (ctx + 8#64))
    (h2 : storeOk (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64))
    (hk : wp Γ Q X k (storeMem (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) v2)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.1)
        (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p2 =>
        .store (t := i64) (Arg.var v2) (Arg.var p2.1) k)) m := by
  fsteps_straight; exact ⟨h1, by fsteps_straight; exact ⟨h2, hk⟩⟩

private theorem wp_load64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hm : (cell64 p v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m :=
  ⟨v, loadVal_cell64 hm, hk⟩

private theorem wp_ctx_loads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ctx s c : BitVec 64} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Expr Val Cont rs}
    (hm : (cell64 (ctx + 8#64) s ⋆ cell64 (ctx + 16#64) c ⋆ R) m)
    (hk : wp Γ Q X (k s c) m) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p1 =>
      .load i64 (Arg.var p1.1) fun v1 =>
      .let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p2 =>
      .load i64 (Arg.var p2.1) fun v2 => k v1 v2) m := by
  fsteps_straight; refine wp_load64 (fperm% hm) ?_
  fsteps_straight; exact wp_load64 (fperm% hm) hk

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
    exact ⟨ArbReads.of_arbAt (fperm% hm), ArbReads.of_arbAt (fperm% hm)⟩

public theorem sep_cell64_disjoint {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 p v2 ⋆ R) m) : False := by
  have hm' : ((cell64 p v1 ⋆ cell64 p v2) ⋆ R) m := fperm% h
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
    simp only [heq, hne', ↓reduceIte] at hm ⊢; exact fperm% hm

private theorem arbCmpPair_to_binPre_fresh {st : PoolState} {diff x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot diff ⋆ ArbCmpPair st x y vx vy ⋆ R) m) :
    diff ≠ x ∧ diff ≠ y ∧
    (ArbBinPre st diff x y vx vy ⋆ R) m ∧
    (∀ st' m' P, (ArbBinRest st' diff x y vx vy ⋆ P) m' →
      (ArbCmpPair st' x y vx vy ⋆ P) m') := by
  have hdisj : ∀ p v (P : Mem 64 → Prop), (ArbSlot diff ⋆ ArbAt st p v ⋆ P) m → diff ≠ p := by
    intro p v P h hEq; subst hEq
    have hs := arb_slot_unpack (fperm% h)
    obtain ⟨_, _, _, ha⟩ := arb_at_unpack (fperm% hs)
    obtain ⟨w0, _, _, hu⟩ := arfSlot_unpack (fperm% ha)
    obtain ⟨w0', _, _, _, hv⟩ := arfAt_unpack (fperm% hu)
    exact sep_cell64_disjoint (fperm% hv : (cell64 diff w0 ⋆ cell64 diff w0' ⋆ _) m)
  unfold ArbCmpPair at hm ⊢; unfold ArbBinPre ArbBinRest
  by_cases heq : x = y
  · subst heq; simp only [↓reduceIte] at hm ⊢
    obtain ⟨ma, mb, hu, hd, ⟨rfl, hma⟩, hmb⟩ :=
      sep_iff.mp (fperm% hm : ((fun m' => vx = vy ∧ ArbAt st x vx m') ⋆ _) m)
    have h0 : (ArbSlot diff ⋆ ArbAt st x vx ⋆ R) m :=
      fperm% (sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩ : (ArbAt st x vx ⋆ (ArbSlot diff ⋆ R)) m)
    have hdx : diff ≠ x := hdisj x vx R h0
    simp only [hdx, ↓reduceIte]
    have hpre : ((fun m => True ∧ (ArbSlot diff ⋆ ArbAt st x vx) m) ⋆ R) m := by
      obtain ⟨mc, md, huc, hdc, hmc, hmd⟩ :=
        sep_iff.mp (fperm% h0 : ((ArbSlot diff ⋆ ArbAt st x vx) ⋆ R) m)
      exact sep_iff.mpr ⟨mc, md, huc, hdc, ⟨trivial, hmc⟩, hmd⟩
    refine ⟨hdx, hdx, hpre, fun st' m' P hm' => ?_⟩
    obtain ⟨mc, md, huc, hdc, hmc, hmd⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨mc, md, huc, hdc, ⟨trivial, hmc⟩, hmd⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    have hdx : diff ≠ x := hdisj x vx (ArbAt st y vy ⋆ R) (fperm% hm)
    have hdy : diff ≠ y := hdisj y vy (ArbAt st x vx ⋆ R) (fperm% hm)
    simp only [hdx, hdy, ↓reduceIte]
    exact ⟨hdx, hdy, fperm% hm, fun _ _ _ hm' => fperm% hm'⟩

private theorem core_wp_let_emin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ p : Tup Val [i64], p.1.toInt = -arfExpBound → wp Γ Q X (k p) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 0, Arg.imm 288230376151711744, ()) } k) m := by
  rw [wp_let_sub_eq]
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
      · exact Or.inr (Or.inr (hspec.2.2.mpr (rat_lt_of_not_lt_not_eq h1 h2)))
  rcases hcases with rfl | rfl | rfl
  · have hlt := hspec.1.mp rfl
    have hi : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    rw [hi]; exact ⟨by simp [Rat.le_of_lt hlt], by simp [rat_not_lt_of_lt hlt]⟩
  · have heq := hspec.2.1.mp rfl
    have hi : (0#64 : BitVec 64).toInt = 0 := by decide
    rw [hi]; exact ⟨by simp [heq], by simp [heq, Rat.lt_irrefl]⟩
  · have hgt := hspec.2.2.mp rfl
    have hi : (1#64 : BitVec 64).toInt = 1 := by decide
    rw [hi]; exact ⟨by simp [rat_not_le_of_lt hgt], by simp [hgt]⟩

theorem arf_sgn_gt_lt_iff {q : Rat} :
    ((BitVec.ofInt 64 (arfSgnVal (.finite q))).toInt ≤ 0 ↔ q ≤ 0) ∧
    (0 ≤ (BitVec.ofInt 64 (arfSgnVal (.finite q))).toInt ↔ 0 ≤ q) := by
  unfold arfSgnVal
  by_cases h1 : q < 0
  · simp only [h1, ↓reduceIte]
    have hi : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    rw [hi]; exact ⟨by simp [Rat.le_of_lt h1], by simp [rat_not_le_of_lt h1]⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 0 < q
    · simp only [h2, ↓reduceIte]
      have hi : (BitVec.ofInt 64 1).toInt = 1 := by decide
      rw [hi]; exact ⟨by simp [rat_not_le_of_lt h2], by simp [Rat.le_of_lt h2]⟩
    · simp only [h2, ↓reduceIte]
      have hq0 : q = 0 := rat_eq_zero_of_not_lt_not_gt h1 h2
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
    fperm% hmU, fun ret m1 hret => ?_⟩
  dsimp only; rw [halEq] at hret
  rcases hret with ⟨rfl, hm1⟩ | ⟨hretEq, hnz, hle, hm1⟩
  · exact hFail m1 (arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm1))
  · rw [hretEq] at hnz ⊢
    obtain ⟨hcap2, hpos2, hfit2⟩ := arb_ctxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
    have hctx := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hm1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz)) ⋆ BiPool.At poolPtr st ⋆
        region (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz) ⋆ (region scrPtr sz ⋆ R)) m1)
    exact hOk m1 hcap58 hscrPos hscrFit hle hnz (fperm% hctx)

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
          exact hFail 0#64 0#64 m2 scrPtr (BitVec.ofNat 64 scrCap) (Or.inl rfl) (fperm% hm2U))
        (fun m2 _ _ _ h2Le _ hm2 => by
          obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack (fperm% hm2)
          have hM := region_merge_eq (a := scrPtr) (n1 := sz2) (n2 := scrCap - sz2) (n := scrCap)
            (by omega) (by omega)
          have hmReg : ((region scrPtr sz2 ⋆ region (scrPtr + BitVec.ofNat 64 sz2) (scrCap - sz2)) ⋆
              (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz2) ⋆
                cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz2)) ⋆ BiPool.At poolPtr st ⋆
                  R)) m2 := fperm% hm2U
          rw [hM] at hmReg
          exact hFail 0#64 scrPtr m2 (scrPtr + BitVec.ofNat 64 sz2)
            (BitVec.ofNat 64 (scrCap - sz2)) (Or.inl rfl) (fperm% hmReg)))
    (fun m1 _ _ _ h1Le hp1Nz hm1 => by
      have hm1R : (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz1) (scrCap - sz1) ⋆
          (region scrPtr sz1 ⋆ R)) m1 := fperm% hm1
      refine arb_ctx_alloc_one_wp hAlloc hsz2Pos hsz2Mod (by omega) hm1R
        (fun m2 hm2 => by
          obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack hm2
          have hM := region_merge_eq (a := scrPtr) (n1 := sz1) (n2 := scrCap - sz1) (n := scrCap)
            (by omega) (by omega)
          have hmReg : ((region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) (scrCap - sz1)) ⋆
              (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz1) ⋆
                cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz1)) ⋆ BiPool.At poolPtr st ⋆
                  R)) m2 := fperm% hm2U
          rw [hM] at hmReg
          exact hFail scrPtr 0#64 m2 (scrPtr + BitVec.ofNat 64 sz1)
            (BitVec.ofNat 64 (scrCap - sz1)) (Or.inr rfl) (fperm% hmReg))
        (fun m2 _ _ _ h2Le hp2Nz hm2 => by
          have hsumLe : sz1 + sz2 ≤ scrCap := by omega
          have hadd : scrPtr + BitVec.ofNat 64 sz1 + BitVec.ofNat 64 sz2 =
              scrPtr + BitVec.ofNat 64 (sz1 + sz2) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sz1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : sz2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : sz1 + sz2 < 2 ^ 64)]
          have hsub : scrCap - sz1 - sz2 = scrCap - (sz1 + sz2) := by omega
          rw [hadd, hsub] at hm2
          exact hOk m2 hcap58 hscrPos hscrFit hsumLe hp1Nz hp2Nz (fperm% hm2)))

/-! ## 1. Constructors, Copy, & Setters (`1`–`9`) -/

theorem arb_is_finite_wp (Γ : Env)
    (hArfFin : Γ.Has "arf_is_finite" arfIsFiniteReadsSpec)
    (hMagFin : Γ.Has "mag_is_finite" magIsFiniteSpec) :
    ∀ xs m Q X, arbIsFiniteFullSpec xs m Q X → Func.wp Γ arb_is_finite.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mv, rv, hrel, hrf, ⟨Rm, hmM⟩⟩, hQ⟩
  dsimp only [Func.wp, arb_is_finite, arb_is_finite_body]
  fjoin_vars (inv := fun rc ml => m = ml ∧ rc = if vx.isFinite then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · refine wp_call_spec hArfFin ?_; dsimp only [vals, Arg.val]
    refine ⟨st, mv, hwf, hrf, ?_⟩; dsimp only
    fbranch hafNz haf0
    · obtain ⟨q, rfl⟩ : ∃ q, mv = .finite q := by
        cases mv with
        | finite q => exact ⟨q, rfl⟩ | posInf => exact absurd rfl hafNz
        | negInf => exact absurd rfl hafNz | nan => exact absurd rfl hafNz
      fsteps_straight; refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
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
      fsteps_straight; exact hJ 0#64 m ⟨rfl, by simp [hnf, ArbVal.isFinite]⟩

theorem arb_zero_wp (Γ : Env)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbZeroSpec xs m Q X → Func.wp Γ arb_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_zero, arb_zero_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (x + 24#64) ⋆ R, hwf, fperm% hmU, fun m1 hm1 => ?_⟩
  fsteps_straight
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st x (.finite 0) ⋆ R, fperm% hm1, fun m2 hm2 => by
    fsteps_straight
    exact hQ m2 (arb_at_pack (v := .ball (RatBall.point 0)) ⟨rfl, rfl⟩ (fperm% hm2))⟩

theorem arb_one_wp (Γ : Env)
    (hArfOne : Γ.Has "arf_one" arfOneSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbOneSpec xs m Q X → Func.wp Γ arb_one.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_one, arb_one_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (x + 24#64) ⋆ R, hwf, fperm% hmU, fun m1 hm1 => ?_⟩
  fsteps_straight
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st x (.finite 1) ⋆ R, fperm% hm1, fun m2 hm2 => by
    fsteps_straight
    exact hQ m2 (arb_at_pack (v := .ball (RatBall.point 1)) ⟨rfl, rfl⟩ (fperm% hm2))⟩

theorem arb_indeterminate_wp (Γ : Env)
    (hArfNan : Γ.Has "arf_nan" arfNanSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) :
    ∀ xs m Q X, arbIndeterminateSpec xs m Q X → Func.wp Γ arb_indeterminate.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_indeterminate, arb_indeterminate_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfNan ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (x + 24#64) ⋆ R, hwf, fperm% hmU, fun m1 hm1 => ?_⟩
  fsteps_straight
  refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st x .nan ⋆ R, fperm% hm1, fun m2 hm2 => by
    fsteps_straight
    exact hQ m2 (arb_at_pack (v := .indet) (Or.inr rfl) (fperm% hm2))⟩

theorem arb_set_wp (Γ : Env)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbSetFullSpec xs m Q X → Func.wp Γ arb_set.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set, arb_set_body]
  obtain ⟨mv, rv, hrel, hmSp⟩ := arbUnaryPre_split_arf_mag hm
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆ R, hwf, fperm% hmSp, fun m1 hm1 => ?_⟩
  fsteps_straight
  obtain ⟨hrm1, hm1Sp⟩ := magUnaryPre_extract (fperm% hm1)
  obtain ⟨xm, xe, hwfM, hvalM, hld0, hld1⟩ := MagReads.load_pair hrm1
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ArfAt st res mv ⋆ ArfUnaryRest st res x mv ⋆
      MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ R, hld0, hld1, hwfM,
    fperm% hm1Sp, fun m2 hm2 => by
      fsteps_straight; rw [hvalM] at hm2
      cases vx with
      | ball b =>
        obtain ⟨rfl, rfl⟩ := hrel
        have hres := arb_at_pack (v := .ball b) ⟨rfl, rfl⟩ (fperm% hm2)
        have hrest := arbUnaryRest_join_arf (vx := .ball b) ⟨rfl, rfl⟩ (fperm% hres)
        exact hQ m2 (fperm% hrest)
      | indet =>
        have hres := arb_at_pack (v := .indet) hrel (fperm% hm2)
        have hrest := arbUnaryRest_join_arf (vx := .indet) hrel (fperm% hres)
        exact hQ m2 (fperm% hrest)⟩

theorem arb_set_si_wp (Γ : Env)
    (hArfSetSi : Γ.Has "arf_set_si" arfSetSiOomSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbSetSiFullSpec xs m Q X → Func.wp Γ arb_set_si.body xs m Q X := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set_si, arb_set_si_body]
  have hmU := arb_slot_unpack (fperm% hm)
  refine wp_call_spec hArfSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨st, MagSlot (res + 24#64) ⋆ R, hwf, fperm% hmU, fun rc st' m1 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hm1; subst h1; fguard
    fsteps_straight; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
    refine ⟨BiPool.At pool st' ⋆ ArfAt st' res (.finite (v.toInt : Rat)) ⋆ R,
      fperm% hm1, fun m2 hm2 => by
        fsteps_straight
        have hp := arb_at_pack (v := .ball (RatBall.point (v.toInt : Rat))) ⟨rfl, rfl⟩
          (fperm% hm2 : (ArfAt st' res (.finite (v.toInt : Rat)) ⋆
            MagAt (res + 24#64) (some 0) ⋆ _) m2)
        exact (hQ 1#64 st' m2 (Or.inr rfl) hwf' hExt').1 rfl (fperm% hp)⟩
  · intro h0 hm1; subst h0; fguard
    fsteps_straight
    exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% (arb_slot_pack (fperm% hm1)))

theorem arb_set_fmpz_wp (Γ : Env)
    (hArfSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, arbSetFmpzFullSpec xs m Q X → Func.wp Γ arb_set_fmpz.body xs m Q X := by
  rintro ⟨res, zH, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arb_set_fmpz, arb_set_fmpz_body]
  have hmU := arb_slot_unpack hm
  refine wp_call_spec hArfSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, MagSlot (res + 24#64) ⋆ R, hwf, hden, fperm% hmU, fun m1 _ hm1 => ?_⟩
  fguard; fsteps_straight
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨ArfAt st res (.finite (z : Rat)) ⋆ R, fperm% hm1, fun m2 hm2 => by
    fsteps_straight
    exact hQ m2 (arb_at_pack (v := .ball (RatBall.point (z : Rat))) ⟨rfl, rfl⟩ (fperm% hm2))⟩

theorem arb_set_fmpq_wp (Γ : Env)
    (_hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hArfFmpq : Γ.Has "arf_set_fmpq_err" arfSetFmpqErrOomSpec) :
    ∀ xs m Q X, arbSetFmpqFullSpec xs m Q X → Func.wp Γ arb_set_fmpq.body xs m Q X := by
  rintro ⟨ctx, res, qPtr, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set_fmpq, arb_set_fmpq_body]
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdv, hmQ, hdn, hdd⟩, hmR⟩ :=
    sep_iff.mp (fperm% hm : (BigRat.AtRat st qPtr q ⋆ _) m)
  have hldDen : loadVal m i64 (qPtr + 8#64) = some hdv := by
    have h0 : ((cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv) ⋆ _) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmQ, hmR⟩
    exact loadVal_cell64 (fperm% h0)
  have hdenNe1 : hdv ≠ 1#64 := fun h => by
    have hz := (BigInt.Denotes.eq_one_iff hdd).mp h
    have hdp := q.den_pos; have : (q.den : Int) = 0 := hz; omega
  fsteps_straight; refine ⟨hdv, hldDen, ?_⟩; fguard
  have hmU := arb_slot_unpack (fperm% hm)
  refine wp_call_spec hArfFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, fperm% hmU,
    fun rc st' vr er m' _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hcov hm'; subst h1; fsteps_straight
    obtain ⟨vres, hrel, hmP⟩ := arbAt_pack_auto (fperm% hm' :
      (ArfAt st' res vr ⋆ MagAt (res + 24#64) er ⋆ _) m')
    exact (hQ 1#64 st' vres m' (Or.inr rfl) hwf' hExt').1 rfl
      (arb_rat_err_covers_ball hcov hrel) (fperm% hmP)
  · intro h0 hm'; subst h0; fsteps_straight
    have hs := arb_slot_pack (fperm% hm' : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m')
    exact (hQ 0#64 st' .indet m' (Or.inl rfl) hwf' hExt').2 rfl (fperm% hs)

theorem arb_set_round_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) :
    ∀ xs m Q X, arbSetRoundFullSpec xs m Q X → Func.wp Γ arb_set_round.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_set_round, arb_set_round_body]
  obtain ⟨hrx, hmSlot0⟩ := arbUnaryPre_extract (fperm% hm)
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
      hwf, fperm% hmSlot0, fun m1 hm1 => by
        fsteps_straight
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ => trivial) (fun h => by cases h) (fperm% hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  refine wp_ctx_loads (fperm% hmU) ?_
  refine arb_ctx_alloc_one_wp hAlloc (sz := 16) (by decide) (by decide) (by decide) (fperm% hm)
    (fun mF hmF => by
      fguard
      have hsr := (arbUnaryPre_extract (fperm% hmF)).2
      fsteps_straight
      exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hsr))
    fun m1 _ _ _ h16Le hscrNz hm1 => ?_
  fguard
  fsep_apply [region16_to_magSlot] at hm1
  obtain ⟨⟨mvx, rvx, ⟨rfl, rfl⟩, ⟨xm, xe, _, hwfX, hldx0, hldx1, _⟩, hrmx⟩, hm1Slot⟩ :=
    arbUnaryPre_extract (fperm% hm1)
  obtain ⟨rman, rexp, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx
  obtain ⟨_, zx, hdx, _, _, _, hqbx⟩ := hwfX
  obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack (fperm% hm1Slot)
  have hm1S := arb_slot_unpack (fperm% hm1U)
  fsteps_straight; refine ⟨rman, hldr0, ?_⟩
  fsteps_straight; refine ⟨rexp, by rw [BitVec.add_assoc] at hldr1; exact hldr1, ?_⟩
  fsteps_straight; refine wp_load64 (fperm% hm1S) ?_
  fsteps_straight; refine ⟨xm, hldx0, ?_⟩; fsteps_straight; refine ⟨xe, hldx1, ?_⟩
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, fperm% hm1S, fun ok st' vr er m2 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hcov hm2; subst h1; dsimp only; rw [← hqbx] at hcov
    fsep_apply [ArbUnaryRest.mono hExt'] at hm2
    refine wp_join0 (fun m3 => ∃ vres : ArbVal,
        (∀ r, CReal.inBall r bx → vres.contains r) ∧
        (ArbAt st' res vres ⋆ BiPool.At poolPtr st' ⋆ MagSlot scrPtr ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ cell64 ctx poolPtr ⋆
          cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
          region (scrPtr + 16#64) (scrCap - 16) ⋆ R) m3) ?_ ?_; rotate_left
    · intro J hJ; fguard
      obtain ⟨hok0, hok1, hm2a⟩ := magSlot_store_pair_kit rman rexp hwfR (fperm% hm2)
      rw [hvalR, BitVec.add_assoc] at hm2a
      fsteps_straight; refine ⟨hok0, ?_⟩
      fsteps_straight; refine ⟨by rw [BitVec.add_assoc] at hok1; exact hok1, ?_⟩
      fsteps_straight; dsimp only [Arg.val]
      refine wp_mag_add_inplace hMagAdd
        (fperm% hm2a : (MagAt (res + 24#64) (some bx.rad) ⋆ MagAt scrPtr er ⋆ _) _)
        fun radRes m2b hadd hm2b => ?_
      obtain ⟨vres, hrelRes, hm2c⟩ := arbAt_pack_auto (fperm% hm2b)
      have hcovRes : ∀ r, CReal.inBall r bx → vres.contains r :=
        fun r hr => arb_set_round_ball_sound hcov hadd hrelRes hr
      fsep_apply [magAt_to_slot] at hm2c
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
      refine ⟨st', vres, hwf', ArbReads.of_arbAt (fperm% hm2c), ?_⟩; dsimp only
      fbranch hnf2 _h
      · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
        fsep_apply [arb_at_to_slot] at hm2c
        refine ⟨st', _, hwf', fperm% hm2c, fun m3 hm3 => by
          dsimp only; exact hJs m3 ⟨.indet, fun _ _ => trivial, fperm% hm3⟩⟩
      · exact hJs m2b ⟨vres, hcovRes, fperm% hm2c⟩
    intro _ m3 ⟨vres, hcovRes, hm3⟩; dsimp only [Blocks.get_here]
    have h1 := magSlot_to_region16_sep (fperm% hm3)
    have hM := region_merge_eq (a := scrPtr) (n1 := 16) (n2 := scrCap - 16) (n := scrCap)
      (by omega) (by omega)
    have h2 : ((region scrPtr 16 ⋆ region (scrPtr + 16#64) (scrCap - 16)) ⋆
        (ArbAt st' res vres ⋆ BiPool.At poolPtr st' ⋆ ArbUnaryRest st' res x (.ball bx) ⋆
          cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ R)) m3 := fperm% h1
    rw [hM] at h2
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (fperm% h2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st' ⋆
        region scrPtr scrCap ⋆ (ArbAt st' res vres ⋆ ArbUnaryRest st' res x (.ball bx) ⋆ R)) m3)
    exact wp_store2 hok1 hok2 (by
      fsteps_straight
      exact (hQ 1#64 st' vres _ (Or.inr rfl) hwf' hExt').1 rfl hcovRes
        (fun _ => rfl) (fperm% hctxF))
  · intro h0 hm2; subst h0; dsimp only
    fsep_apply [ArbUnaryRest.mono hExt'] at hm2
    refine wp_join0 (fun m3 => m3 = m2) ?_ ?_; rotate_left
    · intro J hJ; fguard; fsteps_straight; exact hJ m2 rfl
    intro _ m3 rfl; dsimp only [Blocks.get_here]
    have h1 := magSlot_to_region16_sep (fperm% hm2 : (MagSlot scrPtr ⋆ _) m3)
    have hM := region_merge_eq (a := scrPtr) (n1 := 16) (n2 := scrCap - 16) (n := scrCap)
      (by omega) (by omega)
    have h2 : ((region scrPtr 16 ⋆ region (scrPtr + 16#64) (scrCap - 16)) ⋆
        (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ BiPool.At poolPtr st' ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ cell64 ctx poolPtr ⋆
          cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ R)) m3 := fperm% h1
    rw [hM] at h2
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (fperm% h2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 16#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st' ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆
          ArbUnaryRest st' res x (.ball bx) ⋆ R)) m3)
    have hs := arb_slot_pack (fperm% hctxF)
    exact wp_store2 hok1 hok2 (by
      fsteps_straight; exact (hQ 0#64 st' .indet _ (Or.inl rfl) hwf' hExt').2 rfl (fperm% hs))

/-! ## 2. Unary `arb_neg`, `arb_abs`, `arb_add_error_mag`, & Predicates (`10`–`18`) -/

theorem arb_neg_wp (Γ : Env)
    (hArfNeg : Γ.Has "arf_neg" arfNegOomSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbNegFullSpec xs m Q X → Func.wp Γ arb_neg.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_neg, arb_neg_body]
  obtain ⟨mv, rv, hrel, hmSp⟩ := arbUnaryPre_split_arf_mag (fperm% hm)
  refine wp_call_spec hArfNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, MagUnaryPre (res + 24#64) (x + 24#64) rv ⋆ R, hwf, fperm% hmSp,
    fun rc st' m1 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hm1; subst h1; fguard
    obtain ⟨hrm1, hm1Sp⟩ := magUnaryPre_extract (fperm% hm1)
    obtain ⟨xm, xe, hwfM, hvalM, hld0, hld1⟩ := MagReads.load_pair hrm1
    fsteps_straight; refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
    refine ⟨xm, xe, BiPool.At pool st' ⋆ ArfAt st' res mv.neg ⋆ ArfUnaryRest st' res x mv ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) rv ⋆ R, hld0, hld1, hwfM,
      fperm% hm1Sp, fun m2 hm2 => by
        fsteps_straight; rw [hvalM] at hm2
        cases vx with
        | ball b =>
          obtain ⟨rfl, rfl⟩ := hrel
          have hres := arb_at_pack (v := (ArbVal.ball b).neg) ⟨rfl, rfl⟩
            (fperm% hm2 : (ArfAt st' res (ArfVal.finite b.mid).neg ⋆
              MagAt (res + 24#64) (some b.rad) ⋆ _) m2)
          have hrest := arbUnaryRest_join_arf (vx := .ball b) ⟨rfl, rfl⟩ (fperm% hres)
          exact (hQ 1#64 st' m2 (Or.inr rfl) hwf' hExt').1 rfl (fperm% hrest)
        | indet =>
          have hrelNeg : (∀ q, mv.neg ≠ .finite q) ∨ rv = none := by
            rcases hrel with hnf | rfl
            · left; intro q hq; cases mv <;> simp [ArfVal.neg] at hq; exact hnf _ rfl
            · exact Or.inr rfl
          have hres := arb_at_pack (v := .indet) hrelNeg (fperm% hm2)
          have hrest := arbUnaryRest_join_arf (vx := .indet) hrel (fperm% hres)
          exact (hQ 1#64 st' m2 (Or.inr rfl) hwf' hExt').1 rfl
            (by dsimp only [ArbVal.neg]; exact fperm% hrest)⟩
  · intro h0 hm1; subst h0; fguard
    obtain ⟨_, hm1Sp⟩ := magUnaryPre_extract (fperm% hm1)
    cases vx with
    | ball b =>
      obtain ⟨rfl, rfl⟩ := hrel
      have hrest := arbUnaryRest_join_arf (vx := .ball b) ⟨rfl, rfl⟩ (fperm% hm1Sp)
      have hs := arb_slot_pack (fperm% hrest)
      fsteps_straight; exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% hs)
    | indet =>
      have hrest := arbUnaryRest_join_arf (vx := .indet) hrel (fperm% hm1Sp)
      have hs := arb_slot_pack (fperm% hrest)
      fsteps_straight; exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% hs)

theorem arb_abs_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hArfAbs : Γ.Has "arf_abs" arfAbsOomSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbAbsFullSpec xs m Q X → Func.wp Γ arb_abs.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_abs, arb_abs_body]
  obtain ⟨hrx, hmSlot0⟩ := arbUnaryPre_extract (fperm% hm)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, BiPool.At pool st ⋆ ArbUnaryRest st res x vx ⋆ R, hwf, fperm% hmSlot0,
      fun m1 hm1 => by
        fsteps_straight
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) (fperm% hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨mv, rv, ⟨rfl, rfl⟩, hmSp⟩ := arbUnaryPre_split_arf_mag (fperm% hm)
  refine wp_call_spec hArfAbs ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R,
    hwf, fperm% hmSp, fun rc st' m1 _ hwf' hExt' => ?_⟩
  constructor
  · intro h1 hm1; subst h1; fguard
    obtain ⟨hrm1, hm1Sp⟩ := magUnaryPre_extract (fperm% hm1)
    obtain ⟨xm, xe, hwfM, hvalM, hld0, hld1⟩ := MagReads.load_pair hrm1
    dsimp only [ArfVal.abs] at hm1Sp
    fsteps_straight; refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
    refine ⟨xm, xe, BiPool.At pool st' ⋆ ArfAt st' res (.finite bx.mid.abs) ⋆
        ArfUnaryRest st' res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R,
      hld0, hld1, hwfM, fperm% hm1Sp, fun m2 hm2 => by
        fsteps_straight; rw [hvalM] at hm2
        let bAbs : RatBall := ⟨bx.mid.abs, bx.rad, bx.rad_nonneg⟩
        have hres := arb_at_pack (v := .ball bAbs) ⟨rfl, rfl⟩ (fperm% hm2)
        have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (fperm% hres)
        exact (hQ 1#64 st' (.ball bAbs) m2 (Or.inr rfl) hwf' hExt').1 rfl
          (fun r hr => ArbVal.contains_abs hr) (fperm% hrest)⟩
  · intro h0 hm1; subst h0; fguard
    obtain ⟨_, hm1Sp⟩ := magUnaryPre_extract (fperm% hm1)
    have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (fperm% hm1Sp)
    have hs := arb_slot_pack (fperm% hrest)
    fsteps_straight; exact (hQ 0#64 st' .indet m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% hs)

theorem arb_add_error_mag_wp (Γ : Env) (hMagAdd : Γ.Has "mag_add" magAddSpec) :
    ∀ xs m Q X, arbAddErrorMagFullSpec xs m Q X → Func.wp Γ arb_add_error_mag.body xs m Q X := by
  rintro ⟨x, errPtr, ⟨⟩⟩ m Q X ⟨st, vx, ve, R, hwf, hrmE, hm, hQ⟩
  dsimp only [Func.wp, arb_add_error_mag, arb_add_error_mag_body]
  obtain ⟨mv, rv, hrel, hmU⟩ := arb_at_unpack hm
  obtain ⟨xm, xe, hwfX, hvalX, hldx0, hldx1, hslotX⟩ := magAt_load_pair_ops (fperm% hmU)
  obtain ⟨em, ee, hwfE, hvalE, hlde0, hlde1⟩ := MagReads.load_pair hrmE
  fsteps_straight; refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, em, ee, ArfAt st x mv ⋆ R, hldx0, hldx1, hlde0, hlde1, hwfX, hwfE,
    fperm% hslotX, fun rv' m' hle hm' => ?_⟩
  fsteps_straight; rw [hvalX, hvalE] at hle
  obtain ⟨vx', hrel', hmP⟩ := arbAt_pack_auto (fperm% hm')
  refine hQ vx' m' (fun r0 δ hr0 hδ => ?_) (fperm% hmP)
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
    subst hvInd; fsteps_straight
    exact hQ 1#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd trivial h⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 0#64 ↔ ¬ (ArbVal.ball bx).contains 0))
  · rintro ⟨rfl, h01, h0iff⟩; fsteps_straight; exact hQ rc h01 h0iff
  · fsteps_straight; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .finite bx.mid, some bx.rad, R, hwf, hrf, hrm, hm, fun cmp hcmp => ?_⟩
    dsimp only
    have hiff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).1
    have hcz := ArbVal.contains_zero_ball_iff bx
    fbranch hle hgt
    · rw [hiff, ← hcz] at hle
      fsteps_straight
      exact hJ 1#64 m ⟨rfl, Or.inr rfl, ⟨fun h => absurd h (by decide), fun h => absurd hle h⟩⟩
    · have hnot : ¬ (ArbVal.ball bx).contains 0 := by rw [hcz, ← hiff]; omega
      fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hnot]⟩

theorem arb_is_zero_wp (Γ : Env)
    (hArfZero : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hMagZero : Γ.Has "mag_is_zero" magIsZeroSpec) :
    ∀ xs m Q X, arbIsZeroFullSpec xs m Q X → Func.wp Γ arb_is_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mv, rv, hrel, hrf, ⟨Rm, hmM⟩⟩, hQ⟩
  dsimp only [Func.wp, arb_is_zero, arb_is_zero_body]
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ ∃ b : RatBall, vx = .ball b ∧ b.mid = 0 ∧ b.rad = 0))
  · rintro ⟨rfl, h01, h1iff⟩; fsteps_straight; exact hQ rc h01 h1iff
  · refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, mv, hwf, hrf, ?_⟩; dsimp only
    fbranch hazNz haz0
    · have hmv0 : mv = .finite 0 := Classical.byContradiction fun h => by simp [h] at hazNz
      subst hmv0; fsteps_straight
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
      fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hno]⟩

theorem arb_is_nonzero_wp (Γ : Env)
    (hCz : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec) :
    ∀ xs m Q X, arbIsNonzeroFullSpec xs m Q X → Func.wp Γ arb_is_nonzero.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hrx, hm, hQ⟩
  dsimp only [Func.wp, arb_is_nonzero, arb_is_nonzero_body]
  fjoin_vars (inv := fun r ml => m = ml ∧ (r = 0#64 ∨ r = 1#64) ∧ (r = 1#64 ↔ ¬ vx.contains 0))
  · rintro ⟨rfl, hr01, hr1iff⟩; fsteps_straight; exact hQ r hr01 hr1iff
  · refine wp_call_spec hCz ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, R, hwf, hrx, hm, fun rc h01 h0iff => ?_⟩; dsimp only
    fbranch h0 hnz
    · fsteps_straight; exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [h0iff.mp h0]⟩
    · fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, ⟨fun h => absurd h (by decide),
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
    subst hvInd; fsteps_straight
    exact hQ 0#64 (Or.inl rfl) (by simp) (fun h => absurd h (by decide))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, R, hwf, hrf, hm, ?_⟩; dsimp only
  fbranch hsLe hsGt
  · have hmLe : bx.mid ≤ 0 := arf_sgn_gt_lt_iff.1.mp hsLe
    have hno : ¬ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.rad < b.mid := by
      rintro ⟨b, h, hlt⟩; cases h
      exact rat_not_le_of_lt (rat_lt_of_le_of_lt bx.rad_nonneg hlt) hmLe
    fsteps_straight; exact hQ 0#64 (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hno⟩ (fun h => absurd h (by decide))
  have hmPos : 0 < bx.mid := rat_lt_of_not_le fun h => by
    have := arf_sgn_gt_lt_iff.1.mpr h; omega
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.rad < b.mid))
  · rintro ⟨rfl, h01, h1iff⟩; fsteps_straight
    refine hQ rc h01 h1iff fun h1 r hr => ?_
    obtain ⟨b, hb, hlt⟩ := h1iff.mp h1; exact ArbVal.isPositive_sound hb hlt hr
  · fsteps_straight; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .finite bx.mid, some bx.rad, R, hwf, hrf, hrm, hm, fun cmp hcmp => ?_⟩; dsimp only
    have hgtIff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).2
    fbranch hgt hle
    · have hradLt : bx.rad < bx.mid := (ArbVal.isPositive_ball_iff bx).mp ⟨hmPos, hgtIff.mp hgt⟩
      fsteps_straight; exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [hradLt]⟩
    · have hnot : ¬ bx.rad < bx.mid := fun h => by
        have := hgtIff.mpr ((ArbVal.isPositive_ball_iff bx).mpr h).2; omega
      fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hnot]⟩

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
    subst hvInd; fsteps_straight
    exact hQ 0#64 (Or.inl rfl) (by simp) (fun h => absurd h (by decide))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrf, hrm⟩ := hrx
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, R, hwf, hrf, hm, ?_⟩; dsimp only
  fbranch hsGe hsLt
  · have hmNn : 0 ≤ bx.mid := arf_sgn_gt_lt_iff.2.mp hsGe
    have hno : ¬ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.mid < -b.rad := by
      rintro ⟨b, h, hlt⟩; cases h
      exact rat_not_le_of_lt (rat_lt_of_lt_of_le hlt (by simpa using Rat.neg_le_neg bx.rad_nonneg))
        hmNn
    fsteps_straight; exact hQ 0#64 (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hno⟩ (fun h => absurd h (by decide))
  have hmNeg : bx.mid < 0 := rat_lt_of_not_le fun h => by
    have := arf_sgn_gt_lt_iff.2.mpr h; omega
  fjoin_vars (inv := fun rc ml => m = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔ ∃ b : RatBall, ArbVal.ball bx = .ball b ∧ b.mid < -b.rad))
  · rintro ⟨rfl, h01, h1iff⟩; fsteps_straight
    refine hQ rc h01 h1iff fun h1 r hr => ?_
    obtain ⟨b, hb, hlt⟩ := h1iff.mp h1; exact ArbVal.isNegative_sound hb hlt hr
  · fsteps_straight; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .finite bx.mid, some bx.rad, R, hwf, hrf, hrm, hm, fun cmp hcmp => ?_⟩; dsimp only
    have hgtIff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).2
    fbranch hgt hle
    · have hradLt : bx.mid < -bx.rad := (ArbVal.isNegative_ball_iff bx).mp ⟨hmNeg, hgtIff.mp hgt⟩
      fsteps_straight; exact hJ 1#64 m ⟨rfl, Or.inr rfl, by simp [hradLt]⟩
    · have hnot : ¬ bx.mid < -bx.rad := fun h => by
        have := hgtIff.mpr ((ArbVal.isNegative_ball_iff bx).mpr h).2; omega
      fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hnot]⟩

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
    refine ⟨st, ArbUnaryRest st res x .indet ⋆ R, hwf, fperm% hmSlot0, fun m1 hm1 => by
      fsteps_straight
      exact hQ .indet m1 (fun _ _ => trivial) (fun h => by cases h)
        (fun _ _ _ h => by cases h) (fperm% hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, hmSp⟩ := arbUnaryPre_split_arf_mag hm
  obtain ⟨⟨xm, xe, xsp, hwfX, hldx0, hldx1, _⟩, hmArfSlot⟩ := arfUnaryPre_extract (fperm% hmSp)
  obtain ⟨_, z, hden, hz0, helo, hehi, hqbx⟩ := hwfX
  refine core_wp_let_emin fun eminP heminI => ?_
  rcases eminP with ⟨emin, ⟨⟩⟩; dsimp only at heminI ⊢
  fsteps_straight; refine ⟨xm, hldx0, ?_⟩
  fbranch hm1 hmNe1
  · have hzEq0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    have hmid0 : bx.mid = 0 := by rw [hqbx, hzEq0, dyadicVal_zero_mant]
    refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R,
      hwf, fperm% hmArfSlot, fun m1 hm1 => ?_⟩
    fsteps_straight
    obtain ⟨hrm1, hm1Mag⟩ := magUnaryPre_extract (fperm% hm1)
    obtain ⟨mm, me, hwfM, hvalM, hldm0, hldm1⟩ := MagReads.load_pair hrm1
    refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨mm, me, ArfAt st res (.finite 0) ⋆ ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R, hldm0, hldm1, hwfM,
      fperm% hm1Mag, fun vz m2 hvz hm2 => ?_⟩
    dsimp only; rw [hvalM] at hvz
    refine wp_join0 (fun m3 => ∃ vres : ArbVal,
        (∀ r, (ArbVal.ball bx).contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) ∧
        (vres.isFinite = true → (ArbVal.ball bx).isFinite = true) ∧
        (∀ bx' br : RatBall, ArbVal.ball bx = .ball bx' → vres = .ball br →
          br.mid = bx'.mid * dyadicVal 1 e.toInt) ∧
        (ArbAt st res vres ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m3) ?_ ?_; rotate_left
    · intro Jret hJret
      fsteps_straight; refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
      refine ⟨vz, _, fperm% hm2, ?_⟩; dsimp only
      fbranch hmf0 hmfNz
      · have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (fperm% hm2)
        fsep_apply [arfAt_to_slot, magAt_to_slot] at hrest
        have hs := arb_slot_pack (fperm% hrest)
        refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ArbUnaryRest st res x (.ball bx) ⋆ R, hwf, fperm% hs, fun m3 hm3 => by
          dsimp only; exact hJret m3 ⟨.indet, fun _ _ => trivial, (fun h => absurd h (by decide)),
            (fun _ _ _ h => nomatch h), fperm% hm3⟩⟩
      · obtain ⟨rz, rfl⟩ : ∃ rz, vz = some rz := by
          cases vz with | none => simp at hmfNz | some q => exact ⟨q, rfl⟩
        obtain ⟨_, _, hwfRz, hvalRz, _, _⟩ := MagReads.load_pair (MagReads.of_magAt (fperm% hm2))
        have hrznn : 0 ≤ rz := magVal_nonneg hwfRz hvalRz
        have hrzGe : bx.rad * dyadicVal 1 e.toInt ≤ rz := by
          simp only [magMul2ExpOpt, magLe] at hvz
          by_cases hr0 : bx.rad = 0
          · rw [hr0, Rat.zero_mul]; exact hrznn
          · simp only [hr0, ↓reduceIte] at hvz; exact hvz
        have hres := arb_at_pack (v := .ball ⟨0, rz, hrznn⟩) ⟨rfl, rfl⟩ (fperm% hm2)
        have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (fperm% hres)
        refine hJret m2 ⟨.ball ⟨0, rz, hrznn⟩, fun r hr => ?_, fun _ => rfl,
          (fun bx' br' h1 h2 => by
            have h1' := ArbVal.ball.inj h1; have h2' := ArbVal.ball.inj h2
            rw [← h1', ← h2', hmid0, Rat.zero_mul]), fperm% hrest⟩
        have hsc := ArbVal.contains_mul_2exp hrznn hrzGe hr
        rwa [hmid0, Rat.zero_mul] at hsc
    · intro _ m3 ⟨vres, hcov, hfin, hmid, hm3⟩; dsimp only [Blocks.get_here]; rw [wp_ret]
      exact hQ vres m3 hcov hfin hmid hm3
  · have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
    fsteps_straight; refine ⟨xe, hldx1, ?_⟩
    refine wp_join0_same
      (e.toInt > arfExpBound - xe.toInt ∨ e.toInt < -arfExpBound - xe.toInt) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbUnaryRest st res x (.ball bx) ⋆ R, hwf, fperm% hmSlot0, fun m1 hm1 => by
        fsteps_straight; exact hQ .indet m1 (fun _ _ => trivial) (fun h => by cases h)
          (fun _ _ _ h => by cases h) (fperm% hm1)⟩
    intro Jovf hJovf
    have hmaxSub : ((288230376151711744 : BitVec 64) - xe).toInt = arfExpBound - xe.toInt := by
      rw [bv64_toInt_sub_small
        (by rw [bv64_arfExpBound_toInt]; unfold arfExpBound at helo hehi ⊢; omega)
        (by rw [bv64_arfExpBound_toInt]; unfold arfExpBound at helo hehi ⊢; omega),
        bv64_arfExpBound_toInt]
    have hminSub : (emin - xe).toInt = -arfExpBound - xe.toInt := by
      rw [bv64_toInt_sub_small
        (by rw [heminI]; unfold arfExpBound at helo hehi ⊢; omega)
        (by rw [heminI]; unfold arfExpBound at helo hehi ⊢; omega), heminI]
    refine wp_join0_same (e.toInt ≤ arfExpBound - xe.toInt) ?_ ?_; rotate_left
    · intro Jc1 hJc1
      fbranch hePos heNonPos
      · fbranch heGt heLe
        · rw [hmaxSub] at heGt; fsteps_straight; exact hJovf (Or.inl heGt)
        · rw [hmaxSub] at heLe; fsteps_straight; exact hJc1 heLe
      · fsteps_straight; exact hJc1 (by unfold arfExpBound at helo hehi ⊢; omega)
    intro _ hHiBound; dsimp only [Blocks.get_here]
    refine wp_join0_same (-arfExpBound - xe.toInt ≤ e.toInt) ?_ ?_; rotate_left
    · intro Jc2 hJc2
      fbranch heNeg heNonNeg
      · fbranch heLt heGe
        · rw [hminSub] at heLt; fsteps_straight; exact hJovf (Or.inr heLt)
        · rw [hminSub] at heGe; fsteps_straight; exact hJc2 heGe
      · fsteps_straight; exact hJc2 (by unfold arfExpBound at helo hehi ⊢; omega)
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
      (fperm% hmArfSlot : (ArfSlot res ⋆ (ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryPre (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R)) m)
    fsteps_straight; refine ⟨xm, hldx0, hok0, ?_⟩
    fsteps_straight; refine ⟨hok1, ?_⟩; fsteps_straight; refine ⟨hok2, ?_⟩; fsteps_straight
    obtain ⟨hrm1, hm1Mag⟩ := magUnaryPre_extract (fperm% hm1)
    obtain ⟨mm, me, hwfM, hvalM, hldm0, hldm1⟩ := MagReads.load_pair hrm1
    refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨mm, me, ArfAt st res _ ⋆ ArfUnaryRest st res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R, hldm0, hldm1, hwfM,
      fperm% hm1Mag, fun vz m2 hvz hm2 => ?_⟩
    dsimp only; rw [hvalM] at hvz
    refine wp_join0 (fun m3 => ∃ vres : ArbVal,
        (∀ r, (ArbVal.ball bx).contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) ∧
        (vres.isFinite = true → (ArbVal.ball bx).isFinite = true) ∧
        (∀ bx' br : RatBall, ArbVal.ball bx = .ball bx' → vres = .ball br →
          br.mid = bx'.mid * dyadicVal 1 e.toInt) ∧
        (ArbAt st res vres ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m3) ?_ ?_; rotate_left
    · intro Jret hJret
      fsteps_straight; refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
      refine ⟨vz, _, fperm% hm2, ?_⟩; dsimp only
      fbranch hmf0 hmfNz
      · have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (fperm% hm2)
        fsep_apply [arfAt_to_slot, magAt_to_slot] at hrest
        have hs := arb_slot_pack (fperm% hrest)
        refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ArbUnaryRest st res x (.ball bx) ⋆ R, hwf, fperm% hs, fun m3 hm3 => by
          dsimp only; exact hJret m3 ⟨.indet, fun _ _ => trivial, (fun h => absurd h (by decide)),
            (fun _ _ _ h => nomatch h), fperm% hm3⟩⟩
      · obtain ⟨rz, rfl⟩ : ∃ rz, vz = some rz := by
          cases vz with | none => simp at hmfNz | some q => exact ⟨q, rfl⟩
        obtain ⟨_, _, hwfRz, hvalRz, _, _⟩ := MagReads.load_pair (MagReads.of_magAt (fperm% hm2))
        have hrznn : 0 ≤ rz := magVal_nonneg hwfRz hvalRz
        have hrzGe : bx.rad * dyadicVal 1 e.toInt ≤ rz := by
          simp only [magMul2ExpOpt, magLe] at hvz
          by_cases hr0 : bx.rad = 0
          · rw [hr0, Rat.zero_mul]; exact hrznn
          · simp only [hr0, ↓reduceIte] at hvz; exact hvz
        have hres := arb_at_pack (v := .ball ⟨bx.mid * dyadicVal 1 e.toInt, rz, hrznn⟩)
          ⟨rfl, rfl⟩ (fperm% hm2)
        have hrest := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (fperm% hres)
        exact hJret m2 ⟨.ball ⟨bx.mid * dyadicVal 1 e.toInt, rz, hrznn⟩,
          fun r hr => ArbVal.contains_mul_2exp hrznn hrzGe hr, fun _ => rfl,
          (fun bx' br' h1 h2 => by
            have h1' := ArbVal.ball.inj h1; have h2' := ArbVal.ball.inj h2
            rw [← h1', ← h2']), fperm% hrest⟩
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
  fsteps_straight; refine ⟨xm, hldx0, ?_⟩; fcall! hBitlen
  fsteps_straight; refine ⟨ym, hldy0, ?_⟩; fcall! hBitlen
  fjoin_vars (inv := fun p ml => m = ml)
  · rintro rfl
    fbranch hlt hge
    · fsteps_straight; exact hQ 64#64 (by decide) (by decide)
    · fjoin_vars (inv := fun r ml => m = ml ∧ 64 ≤ r.toNat ∧ r.toNat ≤ 2048)
      · rintro ⟨rfl, hlo, hhi⟩; fsteps_straight; exact hQ r hlo hhi
      · fbranch hgt hle
        · fsteps_straight; exact hJ 2048#64 m ⟨rfl, by decide, by decide⟩
        · fsteps_straight; exact hJ p m ⟨rfl, hge, hle⟩
  · fbranch _h1 _h2 <;> (fsteps_straight; exact hJ _ m rfl)

theorem arb_overlaps_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hCmpPrec : Γ.Has "arb_cmp_prec" arbCmpPrecFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hCz : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec) :
    ∀ xs m Q X, arbOverlapsFullSpec xs m Q X → Func.wp Γ arb_overlaps.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_overlaps, arb_overlaps_body]
  obtain ⟨hrx, hry⟩ := arbCmpPair_extract (fperm% hm)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch _h1 _h2
  · fsteps_straight; exact hQ 1#64 st m (Or.inr rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch _h1 _h2
  · fsteps_straight; exact hQ 1#64 st m (Or.inr rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  refine wp_ctx_loads (fperm% hmU) ?_
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide) (fperm% hm)
    (fun mF hmF => by
      fguard
      fsteps_straight; exact hQ 1#64 st mF (Or.inr rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) (fperm% hmF))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fguard
  fsep_apply [arb_region40_to_slot] at hm1
  obtain ⟨hrx1, hry1⟩ := arbCmpPair_extract (fperm% hm1)
  obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack (fperm% hm1)
  fjoin_vars (inv := fun ov m3 => ∃ st' : PoolState,
      st'.Wf ∧ st.Extends st' ∧ (ov = 0#64 ∨ ov = 1#64) ∧
      (ov = 0#64 → ∀ r, ¬ (vx.contains r ∧ vy.contains r)) ∧
      (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
        ArbCmpPair st' x y vx vy ⋆ R) m3)
  · rintro ⟨st', hwf', hExt', h01, hdisj, hm3⟩
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
        (fperm% hm3 :
          (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            (ArbCmpPair st' x y vx vy ⋆ R)) m3)
    exact wp_store2 hok1 hok2 (by
      fsteps_straight; exact hQ ov st' _ h01 hwf' hExt' hdisj (fperm% hctxF))
  · fsteps_straight; refine wp_load64 (fperm% hm1U) ?_
    refine wp_call_spec hCmpPrec ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, vy, _, hwf, hrx1, hry1, fperm% hm1U, fun prec _ _ => ?_⟩; dsimp only
    obtain ⟨_, _, hm1Bin, hBack⟩ := arbCmpPair_to_binPre_fresh (fperm% hm1)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 40#64, st, scrCap - 40, vx, vy, R, hwf, fperm% hm1Bin,
      fun rc st' vdiff m2 _ hwf' hExt' => ?_⟩
    constructor
    · intro h1 hsub _ hm2; subst h1; fguard
      have hm2P := hBack st' m2 _ (fperm% hm2)
      obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack (fperm% hm2P)
      fsteps_straight; refine wp_load64 (fperm% hm2U) ?_
      refine wp_call_spec hCz ?_; dsimp only [vals, Arg.val]
      refine ⟨st', vdiff, _, hwf', ArbReads.of_arbAt (fperm% hm2P), fperm% hm2U,
        fun ov h01 h0iff => ?_⟩; dsimp only
      fsep_apply [arbAt_to_region40] at hm2P
      exact hJ ov m2 ⟨st', hwf', hExt', h01, fun h0 =>
        ArbVal.overlaps_false_of_sub_nonzero (fun rx ry hx hy =>
          hsub rx ry hx hy trivial) (h0iff.mp h0), fperm% hm2P⟩
    · intro h0 hm2; subst h0; fguard
      have hm2P := hBack st' m2 _ (fperm% hm2)
      fsep_apply [arb_slot_to_region40] at hm2P
      exact hJ 1#64 m2 ⟨st', hwf', hExt', Or.inr rfl, fun h =>
        absurd h (by decide), fperm% hm2P⟩

theorem arb_gt_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hCmpPrec : Γ.Has "arb_cmp_prec" arbCmpPrecFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec) :
    ∀ xs m Q X, arbGtFullSpec xs m Q X → Func.wp Γ arb_gt.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_gt, arb_gt_body]
  obtain ⟨hrx, hry⟩ := arbCmpPair_extract (fperm% hm)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch _h1 _h2
  · fsteps_straight; exact hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch _h1 _h2
  · fsteps_straight; exact hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st) (fun h =>
      absurd h (by decide)) hm
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  refine wp_ctx_loads (fperm% hmU) ?_
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide) (fperm% hm)
    (fun mF hmF => by
      fguard
      fsteps_straight; exact hQ 0#64 st mF (Or.inl rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) (fperm% hmF))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fguard
  fsep_apply [arb_region40_to_slot] at hm1
  obtain ⟨hrx1, hry1⟩ := arbCmpPair_extract (fperm% hm1)
  obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack (fperm% hm1)
  fjoin_vars (inv := fun pos m3 => ∃ st' : PoolState,
      st'.Wf ∧ st.Extends st' ∧ (pos = 0#64 ∨ pos = 1#64) ∧
      (pos = 1#64 → ∀ rx ry, vx.contains rx → vy.contains ry → ry < rx) ∧
      (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
        ArbCmpPair st' x y vx vy ⋆ R) m3)
  · rintro ⟨st', hwf', hExt', h01, hgt, hm3⟩
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
        (fperm% hm3 :
          (ArbCtxPtrs ctx poolPtr st' (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            (ArbCmpPair st' x y vx vy ⋆ R)) m3)
    exact wp_store2 hok1 hok2 (by
      fsteps_straight; exact hQ pos st' _ h01 hwf' hExt' hgt (fperm% hctxF))
  · fsteps_straight; refine wp_load64 (fperm% hm1U) ?_
    refine wp_call_spec hCmpPrec ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, vy, _, hwf, hrx1, hry1, fperm% hm1U, fun prec _ _ => ?_⟩; dsimp only
    obtain ⟨_, _, hm1Bin, hBack⟩ := arbCmpPair_to_binPre_fresh (fperm% hm1)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 40#64, st, scrCap - 40, vx, vy, R, hwf, fperm% hm1Bin,
      fun rc st' vdiff m2 _ hwf' hExt' => ?_⟩
    constructor
    · intro h1 hsub _ hm2; subst h1; fguard
      have hm2P := hBack st' m2 _ (fperm% hm2)
      obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack (fperm% hm2P)
      fsteps_straight; refine wp_load64 (fperm% hm2U) ?_
      refine wp_call_spec hPos ?_; dsimp only [vals, Arg.val]
      refine ⟨st', vdiff, _, hwf', ArbReads.of_arbAt (fperm% hm2P), fperm% hm2U,
        fun pos h01 _ hposSound => ?_⟩; dsimp only
      fsep_apply [arbAt_to_region40] at hm2P
      exact hJ pos m2 ⟨st', hwf', hExt', h01, fun h1 =>
        ArbVal.gt_of_sub_positive (fun rx ry hx hy => hsub rx ry hx hy trivial) (hposSound h1),
        fperm% hm2P⟩
    · intro h0 hm2; subst h0; fguard
      have hm2P := hBack st' m2 _ (fperm% hm2)
      fsep_apply [arb_slot_to_region40] at hm2P
      exact hJ 0#64 m2 ⟨st', hwf', hExt', Or.inl rfl, fun h =>
        absurd h (by decide), fperm% hm2P⟩

theorem arb_lt_wp (Γ : Env) (hGt : Γ.Has "arb_gt" arbGtFullSpec) :
    ∀ xs m Q X, arbLtFullSpec xs m Q X → Func.wp Γ arb_lt.body xs m Q X := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_lt, arb_lt_body]
  fsep_apply [arbCmpPair_comm] at hm
  refine wp_call_spec hGt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, vy, vx, R, hwf, fperm% hm,
    fun rc st' m' h01 hwf' hExt' hgt hm' => ?_⟩
  fsteps_straight
  fsep_apply [arbCmpPair_comm] at hm'
  exact hQ rc st' m' h01 hwf' hExt' (fun h1 rx ry hx hy => hgt h1 ry rx hy hx) (fperm% hm')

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
  obtain ⟨hokZ, hm1⟩ := store_cell64 1#64 (fperm% hm : (cell64 zOut oldZ ⋆ _) m)
  fsteps_straight; refine ⟨hokZ, ?_⟩
  have hrx := ArbReads.of_arbAt (fperm% hm1)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · fsteps_straight; exact hQ 0#64 1#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) (fperm% hm1)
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
    fsteps_straight; refine ⟨rman, hldr0, ?_⟩; fbranch hrmNz hrm0
    · fsteps_straight
      refine ⟨rexp, by rw [BitVec.add_assoc] at hldr1; exact hldr1, ?_⟩; fbranch hreGe hreLt
      · fsteps_straight; exact hQ 0#64 1#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
          (fun h => absurd h (by decide)) (fperm% hm1)
      · fsteps_straight; exact hJrad (Or.inr hreLt)
    · fsteps_straight; exact hJrad (Or.inl hrm0)
  intro _ hradCond; dsimp only [Blocks.get_here]
  have hradHalf : bx.rad < 1 / 2 := magWord_lt_half_of_exp_neg hwfR hrFin hradCond hvalR
  obtain ⟨hcap58, hscrPos, hscrFit, hm1U⟩ := arbCtxPtrs_unpack (fperm% hm1)
  fsteps_straight; refine wp_load64 (fperm% hm1U) ?_
  fsteps_straight; refine ⟨xm, hldx0, ?_⟩
  fbranch hxm1 hxmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hxm1
    have hmid0 : bx.mid = 0 := by rw [hqbx, hz0, dyadicVal_zero_mant]
    have h0in : (ArbVal.ball bx).contains (CReal.ofRat (0 : Int)) := by
      rw [Rat.intCast_zero, ← hmid0]; exact CReal.inBall_ofRat.mpr (rat_inBall_mid bx.rad_nonneg)
    fsteps_straight
    exact hQ 1#64 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (fun _ => ⟨0, BigInt.Denotes.zero st, h0in, ArbVal.unique_int_of_rad_lt_half hradHalf h0in⟩)
      (fperm% hm1)
  have hzNe : z ≠ 0 := fun h0 => hxmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  fsteps_straight; refine ⟨xe, hldx1, ?_⟩
  fbranch hxeGe0 hxeLt0
  · fsteps_straight; refine ⟨xe, hldx1, ?_⟩
    fbranch hshGt hshLe
    · fsteps_straight; exact hQ 0#64 1#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)
        (fun h => absurd h (by decide)) (fperm% hm1)
    fsteps_straight; refine ⟨xm, hldx0, ?_⟩
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, _, hwf, hden, fperm% hm1U, fun nh st1 m2 hwf1 hExt1 _ hnSpec hm2 => ?_⟩
    dsimp only
    fsep_apply [ArbAt.mono hExt1] at hm2
    have hctx2 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
        region scrPtr scrCap ⋆ (cell64 zOut 1#64 ⋆ ArbAt st1 x (.ball bx) ⋆ R)) m2)
    fbranch hn0 hnNz
    · fsteps_straight; exact hQ 0#64 1#64 st1 m2 (Or.inl rfl) hwf1 hExt1
        (fun h => absurd h (by decide)) (fperm% hctx2)
    have hdenN := hnSpec.resolve_left hnNz
    obtain ⟨hokN, hm3⟩ := store_cell64 nh (fperm% hctx2 : (cell64 zOut 1#64 ⋆ _) m2)
    have hxeN : (xe.toNat : Int) = xe.toInt := by
      have := xe.toInt_eq_toNat_cond; unfold arfExpBound at helo hehi; omega
    have hmidEq : bx.mid = ((z * ((2 ^ xe.toNat : Nat) : Int) : Int) : Rat) := by
      rw [hqbx, dyadicVal_eq_mul_zpow, ← hxeN, Rat.zpow_natCast, Rat.intCast_mul,
        Rat.intCast_natCast, Rat.natCast_pow]; rfl
    have hnin : (ArbVal.ball bx).contains (CReal.ofRat ((z * ((2 ^ xe.toNat : Nat) : Int) : Int) :
      Rat)) := by
      rw [← hmidEq]; exact CReal.inBall_ofRat.mpr (rat_inBall_mid bx.rad_nonneg)
    fsteps_straight; refine ⟨hokN, ?_⟩; fsteps_straight; dsimp only [Arg.val]
    exact hQ 1#64 nh st1 _ (Or.inr rfl) hwf1 hExt1 (fun _ =>
      ⟨z * ((2 ^ xe.toNat : Nat) : Int), hdenN, hnin,
        ArbVal.unique_int_of_rad_lt_half hradHalf hnin⟩) (fperm% hm3)
  · -- `xe < 0`: `sh = -xe > 0`
    have hshN : (0#64 - xe).toNat = (-xe.toInt).toNat := by
      have hi := bv64_toInt_sub_small (a := 0#64) (c := xe)
        (by rw [bv64_zero_toInt]; unfold arfExpBound at helo hehi; omega)
        (by rw [bv64_zero_toInt]; unfold arfExpBound at helo hehi; omega)
      rw [bv64_zero_toInt] at hi; have := (0#64 - xe).toInt_eq_toNat_cond
      unfold arfExpBound at helo hehi; omega
    fsteps_straight; refine ⟨xe, hldx1, ?_⟩
    fsteps_straight; refine ⟨xm, hldx0, ?_⟩; fcall! hBitlen
    fbranch hshBig hshSmall
    · fjoin_vars (inv := fun rc ml => storeMem m i64 zOut 1#64 = ml ∧ (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 → (ArbVal.ball bx).contains (CReal.ofRat (0 : Int))))
      · rintro ⟨rfl, h01, h1in⟩; fsteps_straight
        exact hQ rc 1#64 st _ h01 hwf (PoolState.Extends.refl st) (fun h1 =>
          ⟨0, BigInt.Denotes.zero st, h1in h1, ArbVal.unique_int_of_rad_lt_half hradHalf (h1in h1)⟩)
          (fperm% hm1)
      · fsteps_straight; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
        refine ⟨st, .finite bx.mid, some bx.rad, _, hwf, hrf', hrm, fperm% hm1U,
          fun cmp hcmp => ?_⟩; dsimp only
        have hiff := (arf_cmp_abs_mag_le_zero_iff (hcmp bx.mid bx.rad rfl rfl)).1
        fbranch hle _h
        · fsteps_straight; refine hJ 1#64 _ ⟨rfl, Or.inr rfl, fun _ => ?_⟩
          rw [Rat.intCast_zero]; exact (ArbVal.contains_zero_ball_iff bx).mpr (hiff.mp hle)
        · fsteps_straight; exact hJ 0#64 _ ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · obtain ⟨_, _, ⟨rfl, rfl⟩, hm1X⟩ := arb_at_unpack (fperm% hm1U)
      obtain ⟨xm', xe', xsp', hwfX', hm1C⟩ := arfAt_unpack (fperm% hm1X)
      have hxmEq : xm' = xm :=
        Option.some.inj ((loadVal_cell64 (fperm% hm1C : (cell64 x xm' ⋆ _) _)).symm.trans hldx0)
      have hxeEq : xe' = xe :=
        Option.some.inj
          ((loadVal_cell64 (fperm% hm1C : (cell64 (x + 8#64) xe' ⋆ _) _)).symm.trans hldx1)
      subst xm'; subst xe'
      have hxsp0 : xsp' = 0#64 := hwfX'.1
      subst hxsp0
      let XCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) 0#64 ⋆
        MagAt (x + 24#64) (some bx.rad)
      have hrepackX : ∀ {st' : PoolState} {P : Mem 64 → Prop} {m' : Mem 64},
          st.Extends st' → (XCells ⋆ P) m' → (ArbAt st' x (.ball bx) ⋆ P) m' :=
        fun {st'} {P} {m'} hExt hm' => by
          have ha := arfAt_pack (ArfWord.Wf.mono hExt hwfX') (fperm% [XCells] hm')
          exact arb_at_pack (v := .ball bx) ⟨rfl, rfl⟩ (fperm% ha)
      fsteps_straight; refine ⟨xm, hldx0, ?_⟩
      refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, XCells ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          cell64 zOut 1#64 ⋆ R,
        hwf, hden, fperm% [XCells] hm1C,
        fun nh _ st1 m2 hwf1 hExt1 hnSpec hm2 => ?_⟩
      dsimp only
      fbranch hn0 hnNz
      · have hm2x := hrepackX hExt1 (fperm% hm2)
        have hctx2 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm2x :
          (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
            region scrPtr scrCap ⋆ (cell64 zOut 1#64 ⋆ ArbAt st1 x (.ball bx) ⋆ R)) m2)
        fsteps_straight; exact hQ 0#64 1#64 st1 m2 (Or.inl rfl) hwf1 hExt1
          (fun h => absurd h (by decide)) (fperm% hctx2)
      obtain ⟨zn, hdenN, _⟩ := hnSpec.resolve_left hnNz
      refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zn, XCells ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          cell64 zOut 1#64 ⋆ R,
        hwf1, hdenN, fperm% hm2,
        fun nSh st2 m3 hwf2 hExt2 _ hnShSpec hm3 => ?_⟩
      dsimp only
      have hExt12 := PoolState.Extends.trans hExt1 hExt2
      fbranch hnSh0 hnShNz
      · have hm3x := hrepackX hExt12 (fperm% hm3)
        have hctx3 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm3x :
          (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
            region scrPtr scrCap ⋆ (cell64 zOut 1#64 ⋆ ArbAt st2 x (.ball bx) ⋆ R)) m3)
        fsteps_straight; exact hQ 0#64 1#64 st2 m3 (Or.inl rfl) hwf2 hExt12
          (fun h => absurd h (by decide)) (fperm% hctx3)
      have hdenNSh := hnShSpec.resolve_left hnShNz
      have hldx0_3 : loadVal m3 i64 x = some xm := loadVal_cell64 (fperm% [XCells] hm3)
      fsteps_straight; refine ⟨xm, hldx0_3, ?_⟩
      refine wp_call_spec hBiSub ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, z, zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int),
        XCells ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
          cell64 zOut 1#64 ⋆ R,
        hwf2, BigInt.Denotes.mono hExt12 hden, hdenNSh, fperm% hm3,
        fun dm st3 m4 hwf3 hExt3 hdmSpec hm4 => ?_⟩
      dsimp only
      have hExt13 := PoolState.Extends.trans hExt12 hExt3
      have hctx4 := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm4 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st3 ⋆
          region scrPtr scrCap ⋆ (XCells ⋆ cell64 zOut 1#64 ⋆ R)) m4)
      fbranch hdm0 hdmNz
      · have hm4x := hrepackX hExt13 (fperm% hctx4)
        fsteps_straight; exact hQ 0#64 1#64 st3 m4 (Or.inl rfl) hwf3 hExt13
          (fun h => absurd h (by decide)) (fperm% hm4x)
      have hdenDm := hdmSpec.resolve_left hdmNz
      obtain ⟨_, _, _, hm4U⟩ := arbCtxPtrs_unpack hctx4
      refine wp_ctx_loads (fperm% hm4U) ?_
      refine arb_ctx_alloc_one_wp hAlloc (sz := 24) (by decide) (by decide) (by decide) hctx4
        (fun mF hmF => by
          fguard
          have hmFx := hrepackX hExt13 (fperm% hmF)
          fsteps_straight; exact hQ 0#64 1#64 st3 mF (Or.inl rfl) hwf3 hExt13
            (fun h => absurd h (by decide)) (fperm% hmFx))
        fun m5 _ _ _ h24Le hscrNz hm5 => ?_
      fguard
      fsep_apply [region24_to_arfSlot] at hm5
      have hdiffVal : dyadicVal (z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int)) xe.toInt =
          bx.mid - (zn : Rat) := by
        have h1 := dyadicVal_shift_int zn (0#64 - xe).toNat 0
        rw [dyadicVal_zero_exp,
          show (0 : Int) - ((0#64 - xe).toNat : Int) = xe.toInt by omega,
          dyadicVal_eq_mul_zpow] at h1
        rw [hqbx, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, ← h1, Rat.intCast_sub,
          Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
      refine wp_join0 (fun m6 => ∃ dmV : ArfVal, dmV = .finite (bx.mid - (zn : Rat)) ∧
          (ArfAt st3 scrPtr dmV ⋆ ArbCtxPtrs ctx poolPtr st3 (scrPtr + 24#64) (scrCap - 24) ⋆
            cell64 zOut 1#64 ⋆ ArbAt st3 x (.ball bx) ⋆ R) m6) ?_ ?_; rotate_left
      · intro Jd hJd
        fbranch hdm1 hdmNe1
        · have hdmZ : z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int) = 0 :=
            (BigInt.Denotes.eq_one_iff hdenDm).mp hdm1
          have h0Eq : bx.mid - (zn : Rat) = 0 := by rw [← hdiffVal, hdmZ, dyadicVal_zero_mant]
          refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st3, _, hwf3, fperm% hm5, fun m6 hm6 => by
            fsteps_straight
            have hm6x := hrepackX hExt13 (fperm% [XCells] hm6)
            exact hJd m6 ⟨.finite 0, by rw [h0Eq], fperm% hm6x⟩⟩
        · have hdmNe : z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int) ≠ 0 :=
            fun h0 => hdmNe1 ((BigInt.Denotes.eq_one_iff hdenDm).mpr h0)
          have hwfD : ArfWord.Wf st3 dm xe 0#64 (.finite (bx.mid - (zn : Rat))) :=
            ⟨rfl, z - zn * ((2 ^ (0#64 - xe).toNat : Nat) : Int), hdenDm,
              fun h => absurd h hdmNe, helo, hehi, hdiffVal.symm⟩
          obtain ⟨w0, w1, w2, hm5u⟩ := arfSlot_unpack (fperm% hm5)
          obtain ⟨hok0, hm6a⟩ := store_cell64 dm (fperm% hm5u : (cell64 scrPtr w0 ⋆ _) m5)
          have hldx1_6 : loadVal (storeMem m5 i64 scrPtr dm) i64 (x + 8#64) = some xe :=
            loadVal_cell64 (fperm% [XCells] hm6a)
          obtain ⟨hok1, hm6b⟩ := store_cell64 xe
            (fperm% hm6a : (cell64 (scrPtr + 8#64) w1 ⋆ _) (storeMem m5 i64 scrPtr dm))
          obtain ⟨hok2, hm6c⟩ := store_cell64 0#64
            (fperm% hm6b : (cell64 (scrPtr + 16#64) w2 ⋆ _)
              (storeMem (storeMem m5 i64 scrPtr dm) i64 (scrPtr + 8#64) xe))
          have hm6 := arfAt_pack hwfD (fperm% hm6c)
          have hm6x := hrepackX hExt13 (fperm% [XCells] hm6)
          fsteps_straight; refine ⟨hok0, ?_⟩
          fsteps_straight; refine ⟨xe, hldx1_6, ?_⟩
          fsteps_straight; refine ⟨hok1, ?_⟩
          fsteps_straight; refine ⟨hok2, ?_⟩
          fsteps_straight; dsimp only [Arg.val]
          exact hJd _ ⟨.finite (bx.mid - (zn : Rat)), rfl, fperm% hm6x⟩
      intro _ m6 ⟨dmV, hdmEq, hm6⟩; subst hdmEq; dsimp only [Blocks.get_here]
      obtain ⟨_, _, _, hm6U⟩ := arbCtxPtrs_unpack (fperm% hm6)
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrm6⟩ := ArbReads.of_arbAt (fperm% hm6)
      fsteps_straight; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, .finite (bx.mid - (zn : Rat)), some bx.rad, _, hwf3,
        ArfReads.of_arfAt (fperm% hm6), hrm6, fperm% hm6U, fun cmp hcmp => ?_⟩; dsimp only
      have hiff := (arf_cmp_abs_mag_le_zero_iff (hcmp (bx.mid - (zn : Rat)) bx.rad rfl rfl)).1
      have hR24 := arfAt_to_region24_sep (fperm% hm6)
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 24) hcap58 hscrPos hscrFit h24Le
          (fperm% hR24 :
            (ArbCtxPtrs ctx poolPtr st3 (scrPtr + 24#64) (scrCap - 24) ⋆ region scrPtr 24 ⋆
              (cell64 zOut 1#64 ⋆ ArbAt st3 x (.ball bx) ⋆ R)) m6)
      refine wp_store2 hok1 hok2 ?_
      fbranch hle _h
      · obtain ⟨hokZ', hmF⟩ := store_cell64 nh (fperm% hctxF : (cell64 zOut 1#64 ⋆ _) _)
        have hnin : (ArbVal.ball bx).contains (CReal.ofRat (zn : Rat)) := by
          have habs := hiff.mp hle
          exact CReal.inBall_ofRat.mpr (inBall_iff_abs.mpr (by rwa [Rat.abs_sub_comm]))
        fsteps_straight; refine ⟨hokZ', ?_⟩; fsteps_straight; dsimp only [Arg.val]
        exact hQ 1#64 nh st3 _ (Or.inr rfl) hwf3 hExt13 (fun _ =>
          ⟨zn, BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt3) hdenN, hnin,
            ArbVal.unique_int_of_rad_lt_half hradHalf hnin⟩) (fperm% hmF)
      · fsteps_straight
        exact hQ 0#64 1#64 st3 _ (Or.inl rfl) hwf3 hExt13
          (fun h => absurd h (by decide)) (fperm% hctxF)

end

end LeanQbe.T.Examples.Flint.Proofs
