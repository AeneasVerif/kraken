/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proofs for FLINT / Arb `arf` Core (`1`–`20`) (`Flint/Proofs/ArfCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for the first `20` functions of `Flint/Src/Arf.lean`:
1. `arb_ctx_alloc`
2. `arf_bi_bitlen`, `arf_bi_top64`, `arf_bi_shl`, `arf_bi_shr_rnd`
3. `arf_zero`, `arf_one`, `arf_pos_inf`, `arf_neg_inf`, `arf_nan`
4. `arf_is_zero`, `arf_is_finite`, `arf_is_nan`, `arf_sgn`, `arf_set`
5. `arf_neg`, `arf_abs`, `arf_set_si`, `arf_set_fmpz`, `arf_set_fmpz_2exp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Pure-Kernel Micro-Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem nat_sub_dec {a b : Nat} (h : b < a) : a - (b + 1) < a - b := by
  rw [← Nat.sub_sub]; exact Nat.sub_lt (Nat.sub_pos_of_lt h) (d_true rfl)
private theorem nat_biMax_lt64 {n : Nat} (h : n < biMaxLimbs) : n < 2 ^ 64 :=
  Nat.lt_trans h (d_true rfl)
private theorem nat_biMax_le_lt64 {n : Nat} (h : n ≤ biMaxLimbs) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (d_true rfl)
private theorem nat_p58_lt64 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 := Nat.lt_trans h (d_true rfl)
private theorem bv64_ofNat_tn {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem bv64_add_tn {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bv64_add1_tn {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_tn h
private theorem bv64_ne0_of_pos_lt {n : Nat} (hp : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := fun h => by
  have h0 := congrArg BitVec.toNat h; rw [bv64_ofNat_tn hlt] at h0; exact Nat.ne_of_gt hp h0
private theorem nat_inline_natAbs_lt64 {z : Int} (hi : isInlineInt z) : z.natAbs < 2 ^ 64 := by
  unfold isInlineInt at hi
  by_cases hz : 0 ≤ z
  · have hlt : ((z.natAbs : Nat) : Int) < ((2 ^ 62 : Nat) : Int) := by
      rw [Int.natAbs_of_nonneg hz]; exact hi.2
    exact Nat.lt_trans (Int.ofNat_lt.mp hlt) (d_true rfl)
  · have h1 : (z.natAbs : Int) = -z := by
      rw [← Int.natAbs_neg,
        Int.natAbs_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr (Int.not_le.mp hz)))]
    have h2 : (z.natAbs : Int) ≤ (2 ^ 62 : Int) := by
      rw [h1]; have := Int.neg_le_neg hi.1; rwa [Int.neg_neg] at this
    exact Nat.lt_of_le_of_lt (Int.ofNat_le.mp h2) (d_true rfl)
private theorem ite_bv01 (p : Prop) [Decidable p] :
    (if p then (1#64 : BitVec 64) else 0#64) = 0#64 ∨
    (if p then (1#64 : BitVec 64) else 0#64) = 1#64 := by by_cases h : p <;> simp [h]
private theorem int_neg_eq_zero_iff {z : Int} (h : -z = 0) : z = 0 := by
  have := congrArg (- ·) h; rwa [Int.neg_neg, Int.neg_zero] at this
private theorem int_natAbs_eq_of_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr h))]
private theorem int_pos_of_ne_not_lt {z : Int} (hne : z ≠ 0) (hn : ¬ z < 0) : 0 < z :=
  Decidable.byContradiction fun hlt =>
    hne (Int.le_antisymm (Int.not_lt.mp hlt) (Int.not_lt.mp hn))
private theorem list_drop_take_len {α : Type _} {xs : List α} {off n : Nat}
    (h : off + n ≤ xs.length) : ((xs.drop off).take n).length = n := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem list_getD_eq_getElem {α : Type _} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
private theorem nat_le_add_add1 (a b : Nat) : a ≤ a + b + 1 :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_succ _)
private theorem bi_negBv_eq {z : Int} (hnaMax : biLimbs z < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1) =
      if z < 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases hzn : z < 0 <;> simp only [hzn, ↓reduceIte, Nat.add_zero]
  · have hlt64 : 2 * biLimbs z + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hnaMax (d_true rfl)) 1)
        (d_true rfl)
    rw [bv64_ofNat_tn hlt64, Nat.mul_add_mod_self_left]; rfl
  · have hlt64 : 2 * biLimbs z < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnaMax (d_true rfl)) (d_true rfl)
    rw [bv64_ofNat_tn hlt64, Nat.mul_mod_right]; rfl

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## Private `BiPool` & `arf_t` Low-Level Helpers -/

private theorem bipool_load_limbs_ptr {pool : BitVec 64} {st : PoolState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 pool = some st.limbsPtr := by
  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)

private theorem bipool_load_scratch_ptr {pool : BitVec 64} {st : PoolState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 24#64) = some st.scratchPtr := by
  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)

private theorem bipool_load_scratch_cap {pool : BitVec 64} {st : PoolState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)

private theorem bipool_limbs_load {pool : BitVec 64} {st : PoolState}
    {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < st.limbs.length) (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (st.limbsPtr + BitVec.ofNat 64 (8 * i)) = some (st.limbs[i]'hi) := by
  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_array64 hi (fperm% hm)

private theorem pool_multilimb_hdr {st : PoolState} {a : BitVec 64} {z : Int}
    (hwf : st.Wf) (hden : BigInt.Denotes st a z) (hev : (a &&& 1#64) = 0#64) :
    let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs z
    idx + 1 + n ≤ st.len ∧ 1 ≤ n ∧ n < biMaxLimbs ∧
    (a >>> (1 : Nat)) - 1#64 = BitVec.ofNat 64 idx ∧
    st.limbs.getD idx 0#64 = BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) ∧
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) >>> (1 : Nat)) = BitVec.ofNat 64 n ∧
    limbsVal ((st.limbs.drop (idx + 1)).take n) = z.natAbs ∧
    st.limbs.getD (idx + n) 0#64 ≠ 0#64 := by
  rcases hden with ⟨hi, rfl⟩ | ⟨_, _, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
  · rw [encodeInline_and1] at hev; exact absurd hev (d_true rfl)
  · dsimp only; let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs z
    have hidx1Lt : idx + 1 < 2 ^ 58 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_trans hlen hwf.1)) hwf.2.1
    have h2lt64 : 2 * (idx + 1) < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hidx1Lt (d_true rfl)) (d_true rfl)
    have haN : a.toNat = 2 * (idx + 1) := by rw [hbv, bv64_ofNat_tn h2lt64]
    have hshrEq : (a >>> (1 : Nat)).toNat = idx + 1 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, haN,
        Nat.mul_div_right _ (d_true rfl)]
    have hidxPos : 1 ≤ (a >>> (1 : Nat)).toNat := hshrEq ▸ Nat.succ_le_succ (Nat.zero_le idx)
    have hidxBv : (a >>> (1 : Nat)) - 1#64 = BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#64)).mpr hidxPos),
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        bv64_ofNat_tn (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ idx) hidx1Lt) (d_true rfl))]
    have hdecN : (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) >>> (1 : Nat)) =
        BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        bv64_ofNat_tn (nat_biMax_lt64 hnm)]
      by_cases hzn : z < 0 <;> simp only [hzn, ↓reduceIte, Nat.add_zero]
      · have hlt : 2 * n + 1 < 2 ^ 64 :=
          Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hnm (d_true rfl)) 1)
            (d_true rfl)
        rw [bv64_ofNat_tn hlt, Nat.mul_add_div (d_true rfl), Nat.add_zero]
      · have hlt : 2 * n < 2 ^ 64 :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnm (d_true rfl)) (d_true rfl)
        rw [bv64_ofNat_tn hlt, Nat.mul_div_right _ (d_true rfl)]
    exact ⟨hlen, hn1, hnm, hidxBv, hhdr, hdecN, hval, htop⟩

private theorem bv64_mul8_ofNat (k : Nat) : BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv64_add_ofNat_mul8 {a b : Nat} :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b) * 8#64 = BitVec.ofNat 64 (8 * (a + b)) := by
  rw [← BitVec.ofNat_add, bv64_mul8_ofNat]

private theorem bipool_rejoin_scratch_3 {pool : BitVec 64} {st st' : PoolState}
    {srcXs dstF : List (BitVec 64)} {na n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hwf' : st'.Wf) (hExt' : st.Extends st')
    (hsrcL : srcXs.length = na) (hdstL : dstF.length = n2) (hfit : na + n2 ≤ st.scratch.length)
    (hm : (BiPool.LimbsAt pool st' ⋆ array64 st.scratchPtr srcXs ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 na * 8#64) dstF ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + n2)))
        (st.scratch.drop (na + n2)) ⋆ R) m) :
    let stFin : PoolState := { st' with scratch := srcXs ++ dstF ++ st.scratch.drop (na + n2) }
    stFin.Wf ∧ st.Extends stFin ∧ stFin.len = st'.len ∧
    (∀ h z, BigInt.Denotes st' h z → BigInt.Denotes stFin h z) ∧
    (BiPool.At pool stFin ⋆ R) m := by
  let scrNew := srcXs ++ dstF ++ st.scratch.drop (na + n2)
  have hscrNewL : scrNew.length = st.scratch.length := by
    simp only [scrNew, List.length_append, List.length_drop, hsrcL, hdstL]
    exact Nat.add_sub_of_le hfit
  let stFin : PoolState := { st' with scratch := scrNew }
  have hwfFin : stFin.Wf := ⟨hwf'.1, hwf'.2.1, by simp [stFin, hscrNewL]; exact hwf.2.2⟩
  have hExtFin : st.Extends stFin :=
    ⟨hExt'.1, hExt'.2.1, hExt'.2.2.1, by simp [stFin, hscrNewL],
      hExt'.2.2.2.2.1, hExt'.2.2.2.2.2⟩
  have hLimbsEq : BiPool.LimbsAt pool stFin = BiPool.LimbsAt pool st' := by
    unfold BiPool.LimbsAt
    have hlenEq : stFin.scratch.length = st'.scratch.length := by
      simp [stFin, hscrNewL, hExt'.2.2.2.1]
    simp only [stFin, hlenEq]
  have hmFull : (BiPool.At pool stFin ⋆ R) m := by
    unfold BiPool.At; rw [hLimbsEq]
    have hjoin := array64_join3 st.scratchPtr srcXs dstF
      (st.scratch.drop (na + n2)) na n2 hsrcL hdstL
    have hsptr : stFin.scratchPtr = st.scratchPtr := hExt'.2.1
    rw [hsptr]; change (BiPool.LimbsAt pool st' ⋆ array64 st.scratchPtr scrNew ⋆ R) m
    rw [← hjoin, ← bv64_mul8_ofNat]; fperm hm
  exact ⟨hwfFin, hExtFin, rfl, fun _ _ hd => hd, hmFull⟩

private theorem wp_let_sub64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m ↔
      wp Γ Q X (k (a.val - b.val, ())) m := by rw [wp_let_sub_eq]; rfl

private theorem bv64_ptr_add_mul8_imm (p i : BitVec 64) :
    p + i * 8 = p + BitVec.ofNat 64 (8 * i.toNat) := Ext.bv64_ptr_add_mul8 p i

public section

/-! ## 1. `arb_ctx_alloc_wp` -/

theorem arb_ctx_alloc_wp (Γ : Env) :
    ∀ xs m Q X, arbCtxAllocSpec xs m Q X → Func.wp Γ arb_ctx_alloc.body xs m Q X := by
  rintro ⟨ctx, bytes, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, scrCap, R, hcap58, hscrPos, hscrFit, hm, hQ⟩
  dsimp only [Func.wp, arb_ctx_alloc, arb_ctx_alloc_body]
  let reqN := if bytes.toNat = 0 then 8 else bytes.toNat; let alN := ((reqN + 7) / 8) * 8
  fjoin_vars (inv := fun b m1 => m = m1 ∧ b.toNat = reqN)
  · rintro ⟨rfl, hbEq⟩
    fbranch hgt hle
    · fsteps_straight; exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
    · have hbLe : b.toNat ≤ 0xFFFFFFFFFFFFFFF8 := hle
      have halN : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = alN := by
        have hmask : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := d_true rfl
        have hal8 : align8 b.toNat < 2 ^ 64 := by
          unfold align8
          have h1 : (b.toNat + 7) / 8 ≤ 0x1FFFFFFFFFFFFFFF :=
            (Nat.div_le_iff_le_mul_add_pred (d_true rfl)).mpr
              (Nat.le_trans (Nat.add_le_add_right hbLe 7) (d_true rfl))
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 h1) (d_true rfl)
        rw [hmask, bv64_align8_toNat b hal8, hbEq]; rfl
      have hldCap : loadVal m i64 (ctx + 16#64) = some (BitVec.ofNat 64 scrCap) :=
        loadVal_cell64 (fperm% hm)
      fsteps_straight; refine wp_ld hldCap ?_; fsteps_straight
      fbranch htooBig hfits
      · exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
      · have hcap64 : scrCap < 2 ^ 64 := nat_p58_lt64 hcap58
        have halLe : alN ≤ scrCap := by
          have h1 : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat ≤
              (BitVec.ofNat 64 scrCap).toNat := hfits
          rwa [halN, bv64_ofNat_tn hcap64] at h1
        have hal64 : alN < 2 ^ 64 := Nat.lt_of_le_of_lt halLe hcap64
        have halBv : ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 alN := by
          apply BitVec.eq_of_toNat_eq; rw [halN, bv64_ofNat_tn hal64]
        have hldScr : loadVal m i64 (ctx + 8#64) = some scrPtr := loadVal_cell64 (fperm% hm)
        fsteps_straight; refine wp_ld hldScr ?_; fsteps_straight
        obtain ⟨hok1, hm1⟩ := store_cell64 (scrPtr + ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64))
          (fperm% hm : (cell64 (ctx + 8#64) scrPtr ⋆ _) m)
        refine wp_st hok1 ?_; fsteps_straight
        have hldCap1 : loadVal _ i64 (ctx + 16#64) = some (BitVec.ofNat 64 scrCap) :=
          loadVal_cell64 (fperm% hm1)
        refine wp_ld hldCap1 ?_; fsteps_straight
        have hsubBv : BitVec.ofNat 64 scrCap - ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
            BitVec.ofNat 64 (scrCap - alN) := by
          have h3 : scrCap - alN < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcap64
          rw [halBv]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, bv64_ofNat_tn hal64, bv64_ofNat_tn hcap64]; exact halLe),
            bv64_ofNat_tn hcap64, bv64_ofNat_tn hal64, bv64_ofNat_tn h3]
        obtain ⟨hok2, hm2⟩ := store_cell64
          (BitVec.ofNat 64 scrCap - ((b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64))
          (fperm% hm1 : (cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ _) _)
        refine wp_st hok2 ?_; fsteps_straight
        rw [show (b + 7 &&& 18446744073709551608) = BitVec.ofNat 64 alN from halBv]
        rw [show BitVec.ofNat 64 scrCap - BitVec.ofNat 64 alN =
          BitVec.ofNat 64 (scrCap - alN) from by rw [← halBv]; exact hsubBv]
        rw [hsubBv, halBv] at hm2
        have hsp : region scrPtr scrCap =
            (region scrPtr alN ⋆ region (scrPtr + BitVec.ofNat 64 alN) (scrCap - alN)) := by
          have heq : alN + (scrCap - alN) = scrCap := Nat.add_sub_of_le halLe
          conv => lhs; rw [← heq]
          exact region_split (by rw [heq]; exact Nat.le_of_lt hcap64)
        rw [hsp] at hm2; have hscrNe : scrPtr ≠ 0#64 := fun h => Nat.ne_of_gt hscrPos (h ▸ rfl)
        exact hQ scrPtr _ (Or.inr ⟨rfl, hscrNe, halLe, fperm% hm2⟩)
  · fbranch h0 hnz
    · have h0N : bytes.toNat = 0 := bv64_eq_zero_toNat h0
      exact hJ 8#64 m ⟨rfl, by dsimp only [reqN]; simp [h0N]⟩
    · have hnzN : bytes.toNat ≠ 0 := Nat.ne_of_gt (bv64_ne_zero_toNat_pos hnz)
      exact hJ bytes m ⟨rfl, by dsimp only [reqN]; simp [hnzN]⟩

/-! ## 2. `arf_bi_bitlen_wp` & `arf_bi_top64_wp` -/

theorem arf_bi_bitlen_wp (Γ : Env) :
    ∀ xs m Q X, arfBiBitlenSpec xs m Q X → Func.wp Γ arf_bi_bitlen.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_bi_bitlen, arf_bi_bitlen_body]
  fbranch ha1 haNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp ha1
    rw [hz0] at hQ; simpa [natBitLen_zero] using hQ
  fbranch ha0 haNe0
  · exact absurd ha0 (BigInt.Denotes.ne_zero hden)
  have hzNe : z ≠ 0 := fun h0 => haNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  fbranch hodd hev
  · have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
    rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
    · have hshr := encodeInline_shr63 hi; have hmag := encodeInline_mag hi; dsimp only at hmag
      fsteps_straight
      fjoin_vars (inv := fun mag m1 => m = m1 ∧ mag = BitVec.ofNat 64 z.natAbs)
      · rintro ⟨rfl, rfl⟩; fsteps_straight; have hzLt64 := nat_inline_natAbs_lt64 hi
        have htoN : (BitVec.ofNat 64 z.natAbs).toNat = z.natAbs := bv64_ofNat_tn hzLt64
        have hmagNe : BitVec.ofNat 64 z.natAbs ≠ 0#64 :=
          bv64_ne0_of_pos_lt (Int.natAbs_pos.mpr hzNe) hzLt64
        have hclz := natBitLen_bv64_eq_sub_clz hmagNe; rw [htoN] at hclz
        have hsub : (64#64 - (BitVec.ofNat 64 z.natAbs).clz) =
            BitVec.ofNat 64 (natBitLen z.natAbs) := by
          apply BitVec.eq_of_toNat_eq
          have ⟨_, hle64, _, _, h64⟩ := bv64_clz_bits_bounds hmagNe
          rw [h64, ← hclz, bv64_ofNat_tn (hclz ▸ Nat.lt_of_le_of_lt hle64 (d_true rfl))]
        change Q (64#64 - (BitVec.ofNat 64 z.natAbs).clz, ()) m; rw [hsub]; exact hQ
      · fbranch hneg hpos
        · have hzNeg : z < 0 := Decidable.byContradiction fun h => hneg (by
            rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl, hshr]
            simp [h])
          fsteps_straight; exact hJ _ m ⟨rfl, by simpa [biSignBit, hzNeg] using hmag⟩
        · have hzNn : ¬ z < 0 := fun h => absurd hpos (by
            rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl, hshr]
            simp [h])
          fsteps_straight; exact hJ _ m ⟨rfl, by simpa [biSignBit, hzNn] using hmag⟩
    · exact absurd hi hni
  · obtain ⟨hlen, hn1, hnm, hidxBv, hhdr, hdecN, hval, htop⟩ :=
      pool_multilimb_hdr hwf hden hev
    let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs z
    have hldPtr : loadVal m i64 pool = some st.limbsPtr := bipool_load_limbs_ptr hm
    fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight
    have htop1Le : idx + 1 + n ≤ st.limbs.length := Nat.le_trans hlen hwf.1
    have hidxLt : idx < st.limbs.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (Nat.le_trans (Nat.le_add_right _ n) htop1Le)
    have hldHdr : loadVal m i64 (st.limbsPtr + ((a >>> (1 : Nat)) - 1#64) * 8#64) =
        some (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0)) := by
      rw [hidxBv, bv64_mul8_ofNat]; have h1 := bipool_limbs_load hidxLt hm
      rwa [← list_getD_eq_getElem st.limbs 0#64 hidxLt, hhdr] at h1
    refine wp_ld hldHdr ?_; fsteps_straight
    rw [hdecN]; have hnNe : BitVec.ofNat 64 n ≠ 0#64 := bv64_ne0_of_pos_lt hn1 (nat_biMax_lt64 hnm)
    fbranch hn0 _h
    · exact absurd hn0 hnNe
    have htopLt : idx + n < st.limbs.length :=
      Nat.lt_of_lt_of_le (by rw [Nat.add_right_comm]; exact Nat.lt_succ_self _) htop1Le
    have hldTop : loadVal m i64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) + BitVec.ofNat 64 n) *
        8#64) = some (st.limbs[idx + n]'htopLt) := by
      rw [hidxBv, bv64_add_ofNat_mul8]; exact bipool_limbs_load htopLt hm
    fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
    let slice := (st.limbs.drop (idx + 1)).take n
    have hslLen : slice.length = n := list_drop_take_len htop1Le
    have hslTop : slice[n - 1]'(hslLen.symm ▸ Nat.sub_lt hn1 Nat.zero_lt_one) =
        st.limbs[idx + n]'htopLt := by
      have heq : idx + 1 + (n - 1) = idx + n := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hn1]
      simp [slice, heq]
    have htopNz : st.limbs[idx + n]'htopLt ≠ 0#64 := by
      rwa [← list_getD_eq_getElem st.limbs 0#64 htopLt]
    have hbl := natBitLen_limbsVal_eq hn1 hslLen (hslTop.symm ▸ htopNz); rw [hval, hslTop] at hbl
    have hres : (BitVec.ofNat 64 n - 1#64) * 64#64 +
        (64#64 - (st.limbs[idx + n]'htopLt).clz) =
        BitVec.ofNat 64 (natBitLen z.natAbs) := by
      apply BitVec.eq_of_toNat_eq
      have ⟨_, htopLe64, _, _, hsub64⟩ := bv64_clz_bits_bounds htopNz
      have hnLt64 := nat_biMax_lt64 hnm
      have hm1Lt : n - 1 < biMaxLimbs := Nat.lt_of_le_of_lt (Nat.sub_le n 1) hnm
      have hmulLt : (n - 1) * 64 < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hm1Lt (d_true rfl)) (d_true rfl)
      have hsumLt : (n - 1) * 64 + (64 - (st.limbs[idx + n]'htopLt).clz.toNat) < 2 ^ 64 :=
        Nat.lt_trans (Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm1Lt (d_true rfl))
          htopLe64) (d_true rfl)
      rw [BitVec.toNat_add, BitVec.toNat_mul, hsub64, bv64_ofNat_sub_one hn1 hnLt64,
        bv64_ofNat_tn (Nat.lt_of_le_of_lt (Nat.sub_le n 1) hnLt64),
        show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hmulLt,
        Nat.mod_eq_of_lt hsumLt, hbl, bv64_ofNat_tn hsumLt]
    change Q ((BitVec.ofNat 64 n - 1#64) * 64#64 + (64#64 - (st.limbs[idx + n]'htopLt).clz), ()) m
    rw [hres]; exact hQ

theorem arf_bi_top64_wp (Γ : Env) :
    ∀ xs m Q X, arfBiTop64Spec xs m Q X → Func.wp Γ arf_bi_top64.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_bi_top64, arf_bi_top64_body]
  fbranch ha1 haNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp ha1
    fsteps_straight; exact hQ 0#64 0#64 (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hz0 h)
  fbranch ha0 haNe0
  · exact absurd ha0 (BigInt.Denotes.ne_zero hden)
  have hzNe : z ≠ 0 := fun h0 => haNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  fbranch hodd hev
  · have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
    rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
    · have hshr := encodeInline_shr63 hi; have hmag := encodeInline_mag hi; dsimp only at hmag
      fsteps_straight
      fjoin_vars (inv := fun mag m1 => m = m1 ∧ mag = BitVec.ofNat 64 z.natAbs)
      · rintro ⟨rfl, rfl⟩; fsteps_straight; have hzLt64 := nat_inline_natAbs_lt64 hi
        have htoN : (BitVec.ofNat 64 z.natAbs).toNat = z.natAbs := bv64_ofNat_tn hzLt64
        have hmagNe : BitVec.ofNat 64 z.natAbs ≠ 0#64 :=
          bv64_ne0_of_pos_lt (Int.natAbs_pos.mpr hzNe) hzLt64
        have hblLe : natBitLen z.natAbs ≤ 64 := natBitLen_le_iff.mpr hzLt64
        obtain ⟨h63, htopEq⟩ := bv64_shl_clz_bounds hmagNe; rw [htoN] at htopEq
        exact hQ _ 0#64 (fun h0 => absurd h0 hzNe) (fun _ =>
          ⟨h63, Or.inl rfl, fun _ => ⟨rfl, htopEq⟩, fun hgt => absurd hgt (Nat.not_lt.mpr hblLe)⟩)
      · fbranch hneg hpos
        · have hzNeg : z < 0 := Decidable.byContradiction fun h => hneg (by
            rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl, hshr]
            simp [h])
          fsteps_straight; exact hJ _ m ⟨rfl, by simpa [biSignBit, hzNeg] using hmag⟩
        · have hzNn : ¬ z < 0 := fun h => absurd hpos (by
            rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl, hshr]
            simp [h])
          fsteps_straight; exact hJ _ m ⟨rfl, by simpa [biSignBit, hzNn] using hmag⟩
    · exact absurd hi hni
  · obtain ⟨hlen, hn1, hnm, hidxBv, hhdr, hdecN, hval, htop⟩ :=
      pool_multilimb_hdr hwf hden hev
    let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs z
    have hldPtr : loadVal m i64 pool = some st.limbsPtr := bipool_load_limbs_ptr hm
    fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight
    have htop1Le : idx + 1 + n ≤ st.limbs.length := Nat.le_trans hlen hwf.1
    have hidxLt : idx < st.limbs.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (Nat.le_trans (Nat.le_add_right _ n) htop1Le)
    have hldHdr : loadVal m i64 (st.limbsPtr + ((a >>> (1 : Nat)) - 1#64) * 8#64) =
        some (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0)) := by
      rw [hidxBv, bv64_mul8_ofNat]; have h1 := bipool_limbs_load hidxLt hm
      rwa [← list_getD_eq_getElem st.limbs 0#64 hidxLt, hhdr] at h1
    refine wp_ld hldHdr ?_; fsteps_straight
    rw [hdecN]; have hnLt64 := nat_biMax_lt64 hnm
    have hnNe : BitVec.ofNat 64 n ≠ 0#64 := bv64_ne0_of_pos_lt hn1 hnLt64
    fbranch hn0 _h
    · exact absurd hn0 hnNe
    have htopLt : idx + n < st.limbs.length :=
      Nat.lt_of_lt_of_le (by rw [Nat.add_right_comm]; exact Nat.lt_succ_self _) htop1Le
    have hldTop : loadVal m i64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) + BitVec.ofNat 64 n) *
        8#64) = some (st.limbs[idx + n]'htopLt) := by
      rw [hidxBv, bv64_add_ofNat_mul8]; exact bipool_limbs_load htopLt hm
    fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
    let slice := (st.limbs.drop (idx + 1)).take n
    have hslLen : slice.length = n := list_drop_take_len htop1Le
    have hslTop : slice[n - 1]'(hslLen.symm ▸ Nat.sub_lt hn1 Nat.zero_lt_one) =
        st.limbs[idx + n]'htopLt := by
      have heq : idx + 1 + (n - 1) = idx + n := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hn1]
      simp [slice, heq]
    have htopNz : st.limbs[idx + n]'htopLt ≠ 0#64 := by
      rwa [← list_getD_eq_getElem st.limbs 0#64 htopLt]
    fbranch hnEq1 hnNe1
    · have hn1Eq : n = 1 := by
        have h := congrArg BitVec.toNat hnEq1; rwa [bv64_ofNat_tn hnLt64] at h
      have hv1 : z.natAbs = (st.limbs[idx + n]'htopLt).toNat := by
        rw [← hval]; have hlt0 : 0 < slice.length := hslLen ▸ hn1
        have h1 : slice = [slice[0]'hlt0] := by
          have h := list_take_succ_append (xs := slice) (i := 0) hlt0
          have hl1 : 0 + 1 = slice.length := by rw [hslLen, hn1Eq]
          rw [hl1, List.take_length, List.take_zero, List.nil_append] at h; exact h
        change limbsVal slice = _; rw [h1, limbsVal_singleton]
        have h0eq : slice[0]'hlt0 =
            slice[n - 1]'(hslLen.symm ▸ Nat.sub_lt hn1 Nat.zero_lt_one) := by congr 1; rw [hn1Eq]
        rw [h0eq, hslTop]
      obtain ⟨h63, htopEq⟩ := bv64_shl_clz_bounds htopNz; rw [← hv1] at htopEq
      have hblLe : natBitLen z.natAbs ≤ 64 :=
        natBitLen_le_iff.mpr (by rw [hv1]; exact (st.limbs[idx + n]'htopLt).isLt)
      exact hQ _ 0#64 (fun h0 => absurd h0 hzNe) (fun _ =>
        ⟨h63, Or.inl rfl, fun _ => ⟨rfl, htopEq⟩, fun hgt => absurd hgt (Nat.not_lt.mpr hblLe)⟩)
    · have hnGe2 : 2 ≤ n := Decidable.byContradiction fun hlt => by
        have h1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp hlt)) hn1
        exact hnNe1 (by dsimp only [n] at h1; rw [h1]; rfl)
      have hprevLt : idx + n - 1 < st.limbs.length := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) htopLt
      have hldPrev : loadVal m i64 (st.limbsPtr +
          ((((a >>> (1 : Nat)) - 1#64) + BitVec.ofNat 64 n) - 1#64) * 8#64) =
          some (st.limbs[idx + n - 1]'hprevLt) := by
        have hpos : 1 ≤ idx + n := Nat.le_add_left_of_le hn1
        have hlt64 : idx + n < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans htopLt hwf.2.1) (d_true rfl)
        rw [hidxBv, ← BitVec.ofNat_add, bv64_ofNat_sub_one hpos hlt64, bv64_mul8_ofNat]
        exact bipool_limbs_load hprevLt hm
      fsteps_straight; refine wp_ld hldPrev ?_; fsteps_straight
      have hslPrev : slice[n - 2]'(hslLen.symm ▸
          Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) hnGe2) (d_true rfl)) =
          st.limbs[idx + n - 1]'hprevLt := by
        have heq : idx + 1 + (n - 2) = idx + n - 1 := by
          rw [Nat.add_assoc, Nat.add_comm 1, show 2 = 1 + 1 from rfl, ← Nat.sub_sub,
            Nat.sub_add_cancel (Nat.le_sub_of_add_le hnGe2), Nat.add_sub_assoc hn1]
        simp [slice, heq]
      let bl := natBitLen z.natAbs
      fjoin_vars (inv := fun top sticky m1 =>
        m = m1 ∧ 64 < bl ∧ 2 ^ 63 ≤ top.toNat ∧
        top.toNat = z.natAbs / 2 ^ (bl - 64) ∧
        (sticky = 0#64 ∨ sticky = 1#64) ∧
        (z.natAbs % 2 ^ (bl - 64) = 0 ↔
          sticky = 0#64 ∧ ∀ j (hj : j < n - 2),
            slice[j]'(hslLen.symm ▸ Nat.lt_of_lt_of_le hj (Nat.sub_le n 2)) = 0#64))
      · rintro ⟨rfl, hbl64, h63, htopDiv, hst01, hremIff⟩
        fwhile_vars (μ := fun _ i => n - 1 - i.toNat)
          (inv := fun stc i ml =>
            m = ml ∧ 1 ≤ i.toNat ∧ i.toNat ≤ n - 1 ∧
            (stc = 0#64 ∨ stc = 1#64) ∧
            (stc = 0#64 ↔ sticky = 0#64 ∧
              ∀ j (hj : j < n), j < i.toNat - 1 → slice[j]'(hslLen.symm ▸ hj) = 0#64))
        · rintro ⟨rfl, hi1, hiLe, hstc01, hstcIff⟩
          have hi1N : (i + 1).toNat = i.toNat + 1 :=
            bv64_add1_tn (Nat.lt_trans (Nat.add_lt_add_right
              (Nat.lt_of_le_of_lt hiLe (Nat.lt_of_le_of_lt (Nat.sub_le n 1) hnm)) 1) (d_true rfl))
          have hnN : (BitVec.ofNat 64 n).toNat = n := bv64_ofNat_tn hnLt64
          fbranch hlt hge
          · have hiLt : i.toNat + 1 < n := by rw [hi1N, hnN] at hlt; exact hlt
            have helLt : idx + i.toNat < st.limbs.length :=
              Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_of_succ_lt hiLt) idx) htopLt
            have hldEl : loadVal m i64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) + i) * 8#64) =
                some (st.limbs[idx + i.toNat]'helLt) := by
              have hidxI : (((a >>> (1 : Nat)) - 1#64) + i) * 8#64 =
                  BitVec.ofNat 64 (8 * (idx + i.toNat)) := by
                rw [hidxBv]
                have hiEqBv : i = BitVec.ofNat 64 i.toNat := by apply BitVec.eq_of_toNat_eq; simp
                conv => lhs; arg 1; arg 2; rw [hiEqBv]
                exact bv64_add_ofNat_mul8
              rw [hidxI]; exact bipool_limbs_load helLt hm
            have hiSubLt : i.toNat - 1 < n :=
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.lt_of_succ_lt hiLt)
            have hslEl : slice[i.toNat - 1]'(hslLen.symm ▸ hiSubLt) =
                st.limbs[idx + i.toNat]'helLt := by
              have heq : idx + 1 + (i.toNat - 1) = idx + i.toNat := by
                rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hi1]
              simp [slice, heq]
            fjoin_vars (inv := fun stc' ml' =>
              m = ml' ∧ (stc' = 0#64 ∨ stc' = 1#64) ∧
              (stc' = 0#64 ↔ sticky = 0#64 ∧
                ∀ j (hj : j < n), j < i.toNat → slice[j]'(hslLen.symm ▸ hj) = 0#64))
            · rintro ⟨rfl, hstc'01, hstc'Iff⟩; fsteps_straight
              have hiLtN1 : i.toNat < n - 1 := Nat.lt_sub_of_add_lt hiLt
              exact hBack stc' (i + 1) m (hi1N ▸ nat_sub_dec hiLtN1)
                ⟨rfl, hi1N ▸ Nat.le_add_left 1 i.toNat, hi1N ▸ Nat.succ_le_of_lt hiLtN1, hstc'01,
                  by rw [hi1N, Nat.add_sub_cancel]; exact hstc'Iff⟩
            · fsteps_straight; refine wp_ld hldEl ?_; fsteps_straight
              fbranch hnz hz
              · refine hJ 1#64 m ⟨rfl, Or.inr rfl, fun h => absurd h (d_true rfl), fun ⟨_, hall⟩ =>
                  absurd (hslEl ▸ hall (i.toNat - 1) hiSubLt (Nat.sub_lt hi1 (d_true rfl))) hnz⟩
              · refine hJ stc m ⟨rfl, hstc01, ?_⟩
                rw [hstcIff]; constructor
                · rintro ⟨hs, hall⟩; refine ⟨hs, fun j hj hltj => ?_⟩
                  by_cases hjeq : j = i.toNat - 1
                  · subst hjeq; rw [hslEl]; exact hz
                  · exact hall j hj (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hltj) hjeq)
                · rintro ⟨hs, hall⟩
                  exact ⟨hs, fun j hj hltj => hall j hj (Nat.lt_of_lt_of_le hltj (Nat.sub_le _ 1))⟩
          · have hiEq : i.toNat = n - 1 := by
              rw [hi1N, hnN] at hge; exact Nat.le_antisymm hiLe (Nat.sub_le_of_le_add hge)
            exact hQ top stc (fun h0 => absurd h0 hzNe) (fun _ =>
              ⟨h63, hstc01, fun hle => absurd hbl64 (Nat.not_lt.mpr hle), fun _ =>
                ⟨htopDiv, by
                  rw [hstcIff, hiEq, Nat.sub_sub, hremIff]
                  exact ⟨fun ⟨hs, hall⟩ =>
                      ⟨hs, fun j hj => hall j (Nat.lt_of_lt_of_le hj (Nat.sub_le n 2)) hj⟩,
                    fun ⟨hs, hall⟩ => ⟨hs, fun j _ hj => hall j hj⟩⟩⟩⟩)
        · fsteps_straight
          exact hJ sticky 1#64 m ⟨rfl, d_true rfl, Nat.le_sub_of_add_le hnGe2, hst01, by simp⟩
      · fbranch hlz0 hlzNz
        · obtain ⟨hbl64, h63, htopDiv, hremAll⟩ :=
            top64_multi_lz0 hnGe2 hslLen (hslTop.symm ▸ htopNz) (hslTop.symm ▸ hlz0)
          rw [hval] at hbl64 htopDiv hremAll; rw [hslTop] at h63 htopDiv
          fjoin_vars (inv := fun st0 m1 =>
            m = m1 ∧ (st0 = 0#64 ∨ st0 = 1#64) ∧
            (st0 = 0#64 ↔ st.limbs[idx + n - 1]'hprevLt = 0#64))
          · rintro ⟨rfl, hst01, hstIff⟩; fsteps_straight
            refine hJ (st.limbs[idx + n]'htopLt) st0 m ⟨rfl, hbl64, h63, htopDiv, hst01, ?_⟩
            rw [hremAll, hstIff]
            have hn2Lt : n - 2 < n - 1 := by
              rw [show 2 = 1 + 1 from rfl, ← Nat.sub_sub]
              exact Nat.sub_lt (Nat.le_sub_of_add_le hnGe2) (d_true rfl)
            constructor
            · intro hall
              exact ⟨hslPrev ▸ hall (n - 2) hn2Lt,
                fun j hj => hall j (Nat.lt_trans hj hn2Lt)⟩
            · rintro ⟨hp0, hall⟩ j hj
              by_cases hjeq : j = n - 2
              · subst hjeq; rw [hslPrev]; exact hp0
              · exact hall j (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hj) hjeq)
          · fbranch hpnz hp0
            · fsteps_straight
              exact hJ 1#64 m ⟨rfl, Or.inr rfl,
                ⟨fun h => absurd h (d_true rfl), fun h => absurd h hpnz⟩⟩
            · fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hp0]⟩
        · obtain ⟨hbl64, h63, htopDiv, hremAll⟩ :=
            top64_multi_lz_pos hnGe2 hslLen (hslTop.symm ▸ htopNz) (hslTop.symm ▸ hlzNz)
          rw [hval] at hbl64 htopDiv hremAll; rw [hslTop, hslPrev] at h63 htopDiv hremAll
          fsteps_straight
          fjoin_vars (inv := fun st0 m1 =>
            m = m1 ∧ (st0 = 0#64 ∨ st0 = 1#64) ∧
            (st0 = 0#64 ↔ ((st.limbs[idx + n - 1]'hprevLt) <<<
              ((st.limbs[idx + n]'htopLt).clz.toNat % 64)) = 0#64))
          · rintro ⟨rfl, hst01, hstIff⟩; fsteps_straight
            exact hJ _ st0 m ⟨rfl, hbl64, h63, htopDiv, hst01, by rw [hremAll, hstIff]⟩
          · fbranch hpnz hp0
            · fsteps_straight
              exact hJ 1#64 m ⟨rfl, Or.inr rfl,
                ⟨fun h => absurd h (d_true rfl), fun h => absurd h hpnz⟩⟩
            · fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl, by simp [hp0]⟩

/-! ## 3. `arf_bi_shl_wp` & `arf_bi_shr_rnd_wp` -/

theorem arf_bi_shl_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, arfBiShlSpec xs m Q X → Func.wp Γ arf_bi_shl.body xs m Q X := by
  rintro ⟨pool, a, shift, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hbud, hm, hQ⟩
  dsimp only [Func.wp, arf_bi_shl, arf_bi_shl_body]; let na := biLimbs z
  let nout := arfShlLimbs na shift.toNat
  fbranch ha1 haNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp ha1; fsteps_straight; rw [ha1]
    exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _)
      (fun h => absurd hz0 h) (fun _ h => absurd hz0 h)
      (Or.inr (by rw [hz0] at hden ⊢; simpa [ha1] using hden)) hm
  fbranch ha0 haNe0
  · exact absurd ha0 (BigInt.Denotes.ne_zero hden)
  fbranch hsh0 hshNz
  · fsteps_straight
    exact hQ a st m hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _)
      (fun _ h => absurd hsh0 h) (fun _ _ => by rw [hsh0]; exact d_true rfl)
      (Or.inr (by simpa [hsh0] using hden)) hm
  have hzNe : z ≠ 0 := fun h0 => haNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hnaPos : 1 ≤ na := by
    dsimp only [na]; unfold biLimbs limbLenNat; simp [Int.natAbs_ne_zero.mpr hzNe]
  fcall! hLen
  have hwsN : (shift >>> (6 : Nat)).toNat = shift.toNat / 64 := bv64_shr_toNat_eq shift 6
  have hbsN : (shift &&& 63#64).toNat = shift.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hnaN : (BitVec.ofNat 64 na).toNat = na := bv64_ofNat_tn (nat_biMax_lt64 hnaMax)
  fsteps_straight
  fjoin_vars (inv := fun extra m1 =>
    m = m1 ∧ extra.toNat = if shift.toNat % 64 ≠ 0 then 1 else 0)
  · rintro ⟨rfl, hexEq⟩
    have hnoutN : (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) + extra).toNat = nout := by
      have hwsLt : shift.toNat / 64 < 2 ^ 58 :=
        (Nat.div_lt_iff_lt_mul (d_true rfl)).mpr (Nat.lt_of_lt_of_eq shift.isLt (d_true rfl))
      have h1 : na + shift.toNat / 64 < biMaxLimbs + 2 ^ 58 := Nat.add_lt_add hnaMax hwsLt
      have hexLe : extra.toNat ≤ 1 := by
        rw [hexEq]; by_cases h : shift.toNat % 64 ≠ 0 <;> simp [h]
      rw [BitVec.toNat_add, BitVec.toNat_add, hnaN, hwsN,
        Nat.mod_eq_of_lt (Nat.lt_trans h1 (d_true rfl)),
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_lt_of_le h1 hexLe) (d_true rfl)), hexEq]
      rfl
    fbranch hgtMax hleMax
    · refine hQ 0#64 st m hwf (PoolState.Extends.refl st) (by simp)
        (fun _ _ h1 _ => by
          have hgt' : (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) + extra).toNat > 268435455 :=
            hgtMax
          rw [hnoutN] at hgt'; exact absurd hgt' (Nat.lt_asymm h1))
        (fun h => absurd rfl h) (Or.inl rfl) hm
    have hnoutLeMax : nout ≤ biMaxLimbs := by rw [hnoutN] at hleMax; exact hleMax
    have hldScap := bipool_load_scratch_cap hm
    fsteps_straight; refine wp_ld hldScap ?_; fsteps_straight
    have hsumN : (BitVec.ofNat 64 na + (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) +
        extra)).toNat = na + nout := by
      rw [BitVec.toNat_add, hnaN, hnoutN, Nat.mod_eq_of_lt
        (Nat.lt_trans (Nat.add_lt_add_of_lt_of_le hnaMax hnoutLeMax) (d_true rfl))]
    have hscapN : (BitVec.ofNat 64 st.scratch.length).toNat = st.scratch.length :=
      bv64_ofNat_tn (nat_p58_lt64 hwf.2.2)
    fbranch hgtScr hleScr
    · refine hQ 0#64 st m hwf (PoolState.Extends.refl st) (by simp)
        (fun _ _ _ h2 => by
          have hgt' : (BitVec.ofNat 64 na + (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) +
            extra)).toNat > (BitVec.ofNat 64 st.scratch.length).toNat := hgtScr
          rw [hsumN, hscapN] at hgt'; exact absurd h2 (Nat.not_le.mpr hgt'))
        (fun h => absurd rfl h) (Or.inl rfl) hm
    have hscrFits : na + nout ≤ st.scratch.length := by rw [hsumN, hscapN] at hleScr; exact hleScr
    obtain ⟨hnoutLtMax, hfreeOk⟩ := hbud hzNe hshNz hnoutLeMax hscrFits
    have hwsLeNout : shift.toNat / 64 ≤ nout :=
      Nat.le_trans (Nat.le_add_left _ na) (Nat.le_add_right _ _)
    have hshLt : shift.toNat < 64 * (biMaxLimbs + 1) := by
      have hdm := Nat.div_add_mod shift.toNat 64
      have h1 : 64 * (shift.toNat / 64) ≤ 64 * biMaxLimbs :=
        Nat.mul_le_mul_left 64 (Nat.le_trans hwsLeNout hnoutLeMax)
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq hdm.symm)
        (Nat.add_lt_add_of_le_of_lt h1 (Nat.mod_lt _ (d_true rfl)))
    have hldSptr := bipool_load_scratch_ptr hm
    fsteps_straight; refine wp_ld hldSptr ?_; fsteps_straight
    have hmUnp : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
        array64 st.scratchPtr (st.scratch.take na) ⋆
        (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
         cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
         cell64 (pool + 24#64) st.scratchPtr ⋆
         cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) ((st.scratch.drop na).take nout) ⋆
         array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
           (st.scratch.drop (na + nout)) ⋆ R)) m := by
      unfold BiPool.At BiPool.LimbsAt at hm
      rw [array64_split3 st.scratchPtr st.scratch na nout hscrFits] at hm; fperm hm
    refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
    have hnaLeScr : na ≤ st.scratch.length := Nat.le_trans (Nat.le_add_right na nout) hscrFits
    refine ⟨st, z, st.scratch.take na, _, hwf, hden,
      by rw [List.length_take_of_le hnaLeScr]; exact Nat.le_refl _, hmUnp,
      fun srcXs m1 hsrcLen hsrcVal hsrcTop hm1 => ?_⟩
    dsimp only; have hsrcL : srcXs.length = na := by rw [hsrcLen, List.length_take_of_le hnaLeScr]
    let dstPtr := st.scratchPtr + BitVec.ofNat 64 na * 8#64
    have hdstPtrEq : dstPtr = st.scratchPtr + BitVec.ofNat 64 (8 * na) := by
      dsimp only [dstPtr]; rw [bv64_mul8_ofNat]
    let negBv : BitVec 64 := BitVec.ofNat 64 (2 * na + if z < 0 then 1 else 0) &&& 1
    have hnegEq : negBv = if z < 0 then 1#64 else 0#64 := bi_negBv_eq hnaMax; fsteps_straight
    fwhile_vars (μ := fun i => shift.toNat / 64 - i.toNat)
      (inv := fun i ml =>
        ∃ dstXs : List (BitVec 64),
          dstXs.length = nout ∧ i.toNat ≤ shift.toNat / 64 ∧
          dstXs.take i.toNat = List.replicate i.toNat 0#64 ∧
          (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆
            array64 dstPtr dstXs ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
              (st.scratch.drop (na + nout)) ⋆ R) ml)
    · rintro ⟨dstXs, hdstL, hiLe, hdstZero, hml⟩
      fbranch hlt hge
      · have hiLt : i.toNat < shift.toNat / 64 := by rw [hwsN] at hlt; exact hlt
        have hiNout : i.toNat < dstXs.length := hdstL ▸ Nat.lt_of_lt_of_le hiLt hwsLeNout
        obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dstXs) (i := i.toNat)
          (v := 0#64) hiNout (fperm% hml : (array64 dstPtr dstXs ⋆ _) ml)
        fsteps_straight; rw [bv64_ptr_add_mul8_imm]; refine wp_st_imm hok ?_; fsteps_straight
        have hi1N : (i + 1#64).toNat = i.toNat + 1 :=
          bv64_add1_tn (Nat.lt_trans (Nat.add_lt_add_right
            (Nat.lt_of_lt_of_le hiLt (Nat.le_trans hwsLeNout hnoutLeMax)) 1) (d_true rfl))
        refine hBack (i + 1#64) _ (hi1N ▸ nat_sub_dec hiLt)
          ⟨dstXs.set i.toNat 0#64, by simp [hdstL], hi1N ▸ Nat.succ_le_of_lt hiLt, ?_, fperm% hml'⟩
        rw [hi1N]; have hrep := zeroPrefix_set (dst := dstXs) (i := i.toNat) hiNout
        have heq : dstXs = List.replicate i.toNat 0#64 ++ dstXs.drop i.toNat := by
          rw [← hdstZero, List.take_append_drop]
        conv => lhs; arg 2; arg 1; rw [heq]
        rw [hrep, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      · have hiEq : i.toNat = shift.toNat / 64 :=
          Nat.le_antisymm hiLe (by rw [hwsN] at hge; exact hge)
        rw [hiEq] at hdstZero
        fjoin_vars (inv := fun _ m2 =>
          ∃ dstF : List (BitVec 64),
            dstF.length = nout ∧
            limbsVal dstF = z.natAbs * 2 ^ shift.toNat ∧
            (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆
              array64 dstPtr dstF ⋆
              array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
                (st.scratch.drop (na + nout)) ⋆ R) m2)
        · rintro ⟨dstF, hdstFL, hdstFVal, hm2⟩
          refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
          have hvalTk : limbsVal (dstF.take nout) = z.natAbs * 2 ^ shift.toNat := by
            rw [← hdstFL, List.take_length]; exact hdstFVal
          have hzEq : (if negBv = 0#64 then ((limbsVal (dstF.take nout) : Nat) : Int)
              else -((limbsVal (dstF.take nout) : Nat) : Int)) =
              z * ((2 ^ shift.toNat : Nat) : Int) := by
            rw [hvalTk, hnegEq]
            by_cases hzn : z < 0
            · simp only [hzn, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 from d_true rfl,
                Int.natCast_mul]
              rw [← Int.neg_mul, int_natAbs_eq_of_neg hzn, Int.neg_neg]
            · simp only [hzn, ↓reduceIte, Int.natCast_mul, Int.natAbs_of_nonneg (Int.not_lt.mp hzn)]
          have hnegEq' : BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1 =
              if z < 0 then 1#64 else 0#64 := hnegEq
          have hzEq' : (if BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1 = 0#64
              then ((limbsVal (dstF.take nout) : Nat) : Int)
              else -((limbsVal (dstF.take nout) : Nat) : Int)) =
              z * ((2 ^ shift.toNat : Nat) : Int) := hzEq
          have hnoutBvN : (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) + extra).toNat = nout :=
            hnoutN
          have hbiLe : biLimbs (z * ((2 ^ shift.toNat : Nat) : Int)) ≤ nout :=
            biLimbs_mul_two_pow_le z shift.toNat
          refine ⟨st, dstF, array64 st.scratchPtr srcXs ⋆
              array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
                (st.scratch.drop (na + nout)) ⋆ R,
            hwf, by rw [hnegEq']; exact ite_bv01 _, by rw [hnoutBvN, hdstFL]; exact Nat.le_refl _,
            by rw [hnoutBvN, hzEq']; exact Nat.lt_of_le_of_lt hbiLe hnoutLtMax,
            by rw [hnoutBvN, hzEq']; exact Nat.le_trans (Nat.add_le_add_right hbiLe 1) hfreeOk,
            fperm% hm2,
            fun res st' m3 hwf' hExt' hlen' hscr' hresNz hden' hm3 => ?_⟩
          dsimp only; fsteps_straight; rw [hnoutBvN, hzEq'] at hlen' hden'
          obtain ⟨hwfFin, hExtFin, hlenFin, hdenLift, hm3Full⟩ :=
            bipool_rejoin_scratch_3 (m := m3) hwf hwf' hExt' hsrcL hdstFL hscrFits (fperm% hm3)
          exact hQ res _ m3 hwfFin hExtFin (by
              rw [hlenFin]; unfold biOom; simp only [hresNz, ↓reduceIte]
              exact Nat.le_trans hlen' (Nat.add_le_add_right (Nat.add_le_add_left hbiLe _) 1))
            (fun _ _ _ _ => hresNz) (fun _ _ => hshLt) (Or.inr (hdenLift _ _ hden')) hm3Full
        · fbranch hbs0 hbsNz
          · have hmod0 : shift.toNat % 64 = 0 := by
              have h := congrArg BitVec.toNat hbs0
              change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat at h; rwa [hbsN] at h
            have hnoutEq : nout = na + shift.toNat / 64 := by
              dsimp only [nout]; unfold arfShlLimbs; simp [hmod0]
            have hJd := hJ
            fwhile_vars (μ := fun j => na - j.toNat)
              (inv := fun j ml =>
                ∃ dXs : List (BitVec 64),
                  dXs.length = nout ∧ j.toNat ≤ na ∧
                  dXs.take (shift.toNat / 64 + j.toNat) =
                    List.replicate (shift.toNat / 64) 0#64 ++ srcXs.take j.toNat ∧
                  (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆
                    array64 dstPtr dXs ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
                      (st.scratch.drop (na + nout)) ⋆ R) ml)
            · rintro ⟨dXs, hdL, hjLe, hdTake, hml⟩
              fbranch hlt hge
              · have hjLt : j.toNat < na := by rw [hnaN] at hlt; exact hlt
                have hjS : j.toNat < srcXs.length := hsrcL ▸ hjLt
                have hldS : loadVal ml i64 (st.scratchPtr + j * 8) = some (srcXs[j.toNat]'hjS) := by
                  rw [bv64_ptr_add_mul8_imm]; exact loadVal_array64 hjS (fperm% hml)
                fsteps_straight; refine wp_ld hldS ?_; fsteps_straight
                have hkLt : shift.toNat / 64 + j.toNat < dXs.length := by
                  rw [hdL, hnoutEq, Nat.add_comm na]; exact Nat.add_lt_add_left hjLt _
                have hwsj : ((shift >>> (6 : Nat)) + j).toNat = shift.toNat / 64 + j.toNat := by
                  rw [bv64_add_tn (by
                    rw [hwsN]
                    exact Nat.lt_trans (hdL ▸ hkLt) (nat_biMax_le_lt64 hnoutLeMax)), hwsN]
                obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs)
                  (i := shift.toNat / 64 + j.toNat) (v := srcXs[j.toNat]'hjS)
                  hkLt (fperm% hml : (array64 dstPtr dXs ⋆ _) ml)
                rw [bv64_ptr_add_mul8_imm, hwsj]; refine wp_st hok ?_; fsteps_straight
                have hj1N : (j + 1#64).toNat = j.toNat + 1 :=
                  bv64_add1_tn (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hjLt hnaMax) 1)
                    (d_true rfl))
                refine hBack (j + 1#64) _ (hj1N ▸ nat_sub_dec hjLt)
                  ⟨dXs.set (shift.toNat / 64 + j.toNat) (srcXs[j.toNat]'hjS),
                    by simp [hdL], hj1N ▸ Nat.succ_le_of_lt hjLt, ?_, fperm% hml'⟩
                rw [hj1N]; let k := shift.toNat / 64 + j.toNat
                have hdeq : dXs = dXs.take k ++ dXs.drop k := (List.take_append_drop k dXs).symm
                have hdrop : dXs.drop k = dXs[k]'hkLt :: dXs.drop (k + 1) :=
                  List.drop_eq_getElem_cons hkLt
                have hkLen : (dXs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hkLt)
                have hset : dXs.set k (srcXs[j.toNat]'hjS) =
                    (List.replicate (shift.toNat / 64) 0#64 ++ srcXs.take (j.toNat + 1)) ++
                    dXs.drop (k + 1) := by
                  conv => lhs; arg 1; rw [hdeq]
                  rw [List.set_append, hkLen]
                  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hdrop, List.set_cons_zero]
                  rw [hdTake]; simp only [List.append_assoc]
                  rw [list_take_succ_append (xs := srcXs) (i := j.toNat) hjS]
                  simp only [List.append_assoc, List.singleton_append]
                have hlenP :
                    (List.replicate (shift.toNat / 64) 0#64 ++ srcXs.take (j.toNat + 1)).length =
                    k + 1 := by
                  rw [List.length_append, List.length_replicate,
                    List.length_take_of_le (Nat.succ_le_of_lt hjS), Nat.add_assoc]
                rw [hset, ← Nat.add_assoc, List.take_append_of_le_length (Nat.le_of_eq hlenP.symm),
                  List.take_of_length_le (Nat.le_of_eq hlenP)]
              · have hjEq : j.toNat = na := Nat.le_antisymm hjLe (by rw [hnaN] at hge; exact hge)
                refine hJd j ml ⟨dXs, hdL, ?_, hml⟩
                have hdAll : dXs = List.replicate (shift.toNat / 64) 0#64 ++ srcXs := by
                  have h1 : dXs.take (shift.toNat / 64 + na) = dXs := by
                    rw [Nat.add_comm, ← hnoutEq, ← hdL, List.take_length]
                  have htkS : srcXs.take na = srcXs := by rw [← hsrcL, List.take_length]
                  rwa [hjEq, h1, htkS] at hdTake
                have htkS : srcXs = srcXs.take na := by rw [← hsrcL, List.take_length]
                have hmul64 : 64 * (shift.toNat / 64) = shift.toNat := by
                  have h := Nat.div_add_mod shift.toNat 64; rwa [hmod0, Nat.add_zero] at h
                rw [hdAll, limbsVal_shl_bs0, htkS, hsrcVal, hmul64]
            · fsteps_straight
              exact hJ 0#64 ml ⟨dstXs, hdstL, Nat.zero_le _, by simpa using hdstZero, hml⟩
          · have hmodNz : shift.toNat % 64 ≠ 0 := fun h0 =>
              hbsNz (BitVec.eq_of_toNat_eq (by
                change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat; rw [hbsN, h0]; rfl))
            have hbsPos : 1 ≤ shift.toNat % 64 := Nat.pos_of_ne_zero hmodNz
            have hbsLt : shift.toNat % 64 < 64 := Nat.mod_lt _ (d_true rfl)
            have hnoutEq : nout = na + shift.toNat / 64 + 1 := by
              dsimp only [nout]; unfold arfShlLimbs; simp [hmodNz]
            have hrshN : (64 - (shift &&& 63)).toNat = 64 - shift.toNat % 64 := by
              have hbsN' : (shift &&& 63).toNat = shift.toNat % 64 := hbsN
              rw [BitVec.toNat_sub_of_le
                ((BitVec.le_def (y := (64 : BitVec 64))).mpr (hbsN' ▸ Nat.le_of_lt hbsLt)), hbsN']
              rfl
            have hJd := hJ; rw [wp_let_sub64]; dsimp only [Arg.val]
            fwhile_vars (μ := fun j _ => na - j.toNat)
              (inv := fun j carry ml =>
                ∃ dXs : List (BitVec 64),
                  dXs.length = nout ∧ j.toNat ≤ na ∧
                  carry.toNat < 2 ^ (shift.toNat % 64) ∧
                  limbsVal (dXs.take (shift.toNat / 64 + j.toNat)) +
                    2 ^ (64 * (shift.toNat / 64 + j.toNat)) * carry.toNat =
                    limbsVal (srcXs.take j.toNat) * 2 ^ shift.toNat ∧
                  (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆
                    array64 dstPtr dXs ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
                      (st.scratch.drop (na + nout)) ⋆ R) ml)
            · rintro ⟨dXs, hdL, hjLe, hcLt, hinvVal, hml⟩
              fbranch hlt hge
              · have hjLt : j.toNat < na := by rw [hnaN] at hlt; exact hlt
                have hjS : j.toNat < srcXs.length := hsrcL ▸ hjLt
                have hldS : loadVal ml i64 (st.scratchPtr + j * 8) = some (srcXs[j.toNat]'hjS) := by
                  rw [bv64_ptr_add_mul8_imm]; exact loadVal_array64 hjS (fperm% hml)
                fsteps_straight; refine wp_ld hldS ?_; fsteps_straight; let w := srcXs[j.toNat]'hjS
                let wOut := (w <<< ((shift &&& 63).toNat % 64)) ||| carry
                let carry' := w >>> ((64 - (shift &&& 63)).toNat % 64)
                have hkLt : shift.toNat / 64 + j.toNat < dXs.length := by
                  rw [hdL, hnoutEq, Nat.add_comm na]
                  exact Nat.lt_succ_of_lt (Nat.add_lt_add_left hjLt _)
                have hwsj : ((shift >>> (6 : Nat)) + j).toNat = shift.toNat / 64 + j.toNat := by
                  rw [bv64_add_tn (by
                    rw [hwsN]
                    exact Nat.lt_trans (hdL ▸ hkLt) (nat_biMax_le_lt64 hnoutLeMax)), hwsN]
                obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs)
                  (i := shift.toNat / 64 + j.toNat) (v := wOut)
                  hkLt (fperm% hml : (array64 dstPtr dXs ⋆ _) ml)
                rw [bv64_ptr_add_mul8_imm, hwsj]; refine wp_st hok ?_; fsteps_straight
                obtain ⟨hstepEq, hc'Lt⟩ := bv64_shl_or_carry (w := w) hbsPos hbsLt hcLt
                have hbsN' : (shift &&& 63).toNat = shift.toNat % 64 := hbsN
                rw [← hrshN] at hc'Lt; rw [← hrshN, ← hbsN'] at hstepEq
                have hj1N : (j + 1#64).toNat = j.toNat + 1 :=
                  bv64_add1_tn (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hjLt hnaMax) 1)
                    (d_true rfl))
                refine hBack (j + 1#64) carry' _ (hj1N ▸ nat_sub_dec hjLt)
                  ⟨dXs.set (shift.toNat / 64 + j.toNat) wOut,
                    by simp [hdL], hj1N ▸ Nat.succ_le_of_lt hjLt, hc'Lt, ?_, fperm% hml'⟩
                rw [hj1N]; let k := shift.toNat / 64 + j.toNat
                have htk : (dXs.set k wOut).take (k + 1) = dXs.take k ++ [wOut] := by
                  rw [list_take_succ_append (by rw [List.length_set]; exact hkLt)]
                  simp [List.take_set_of_le (Nat.le_refl k)]
                have hpow1 : 2 ^ (64 * (k + 1)) = 2 ^ (64 * k) * 2 ^ 64 := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
                have hpow2 : 2 ^ (64 * j.toNat) * 2 ^ shift.toNat =
                    2 ^ (64 * k) * 2 ^ (shift.toNat % 64) := by
                  rw [← Nat.pow_add, ← Nat.pow_add]
                  exact congrArg (2 ^ ·) (by
                    have hdm := Nat.div_add_mod shift.toNat 64
                    calc 64 * j.toNat + shift.toNat
                        = 64 * j.toNat + (64 * (shift.toNat / 64) + shift.toNat % 64) := by rw [hdm]
                      _ = 64 * k + shift.toNat % 64 := by dsimp only [k]; rw [Nat.mul_add]; ac_rfl)
                rw [← Nat.add_assoc, htk, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hkLt),
                  limbsVal_take_succ hjS, Nat.add_mul, Nat.mul_comm (2 ^ (64 * j.toNat)),
                  Nat.mul_assoc, hpow2, hpow1, Nat.mul_assoc]
                have hmul := congrArg (2 ^ (64 * k) * ·) hstepEq
                conv at hmul => lhs; rw [Nat.mul_add]
                conv at hmul =>
                  rhs; rw [Nat.mul_add, hbsN', ← Nat.mul_assoc,
                    Nat.mul_comm (2 ^ (64 * k)) w.toNat, Nat.mul_assoc]
                dsimp only [k, wOut, carry', w] at hmul hinvVal ⊢
                calc limbsVal (dXs.take k) + 2 ^ (64 * k) * wOut.toNat +
                        2 ^ (64 * k) * (2 ^ 64 * carry'.toNat)
                    = limbsVal (dXs.take k) +
                        (2 ^ (64 * k) * wOut.toNat + 2 ^ (64 * k) * (2 ^ 64 * carry'.toNat)) :=
                        Nat.add_assoc _ _ _
                  _ = limbsVal (dXs.take k) +
                        (w.toNat * (2 ^ (64 * k) * 2 ^ (shift.toNat % 64)) +
                          2 ^ (64 * k) * carry.toNat) := by rw [hmul]
                  _ = (limbsVal (dXs.take k) + 2 ^ (64 * k) * carry.toNat) +
                        w.toNat * (2 ^ (64 * k) * 2 ^ (shift.toNat % 64)) := by ac_rfl
                  _ = _ := by rw [hinvVal]
              · have hjEq : j.toNat = na := Nat.le_antisymm hjLe (by rw [hnaN] at hge; exact hge)
                have hwsnaLt : shift.toNat / 64 + na < dXs.length := by
                  rw [hdL, hnoutEq, Nat.add_comm]; exact Nat.lt_succ_self _
                have hwsna : ((shift >>> (6 : Nat)) + BitVec.ofNat 64 na).toNat =
                    shift.toNat / 64 + na := by
                  rw [bv64_add_tn (by
                    rw [hwsN, hnaN]
                    exact Nat.lt_trans (hdL ▸ hwsnaLt) (nat_biMax_le_lt64 hnoutLeMax)), hwsN, hnaN]
                obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs)
                  (i := shift.toNat / 64 + na) (v := carry) hwsnaLt
                  (fperm% hml : (array64 dstPtr dXs ⋆ _) ml)
                fsteps_straight; rw [bv64_ptr_add_mul8_imm, hwsna]
                refine wp_st hok ?_; fsteps_straight
                refine hJd j _ ⟨dXs.set (shift.toNat / 64 + na) carry, by simp [hdL], ?_,
                  fperm% hml'⟩
                let k := shift.toNat / 64 + na
                have hlenEq : (dXs.set k carry).length = k + 1 := by
                  rw [List.length_set, hdL, hnoutEq, Nat.add_comm na]
                have htk : dXs.set k carry = dXs.take k ++ [carry] := by
                  have h1 := list_take_succ_append (xs := dXs.set k carry) (i := k)
                    (by rw [hlenEq]; exact Nat.lt_succ_self k)
                  have h2 : (dXs.set k carry).take (k + 1) = dXs.set k carry := by
                    rw [← hlenEq, List.take_length]
                  rw [h2] at h1; simpa [List.take_set_of_le (Nat.le_refl k)] using h1
                rw [htk, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hwsnaLt)]
                dsimp only [k]; rw [← hjEq, hinvVal, hjEq, hsrcVal]
            · fsteps_straight
              refine hJ 0#64 0#64 ml ⟨dstXs, hdstL, Nat.zero_le _, Nat.two_pow_pos _, ?_, hml⟩
              simp only [BitVec.toNat_zero, Nat.add_zero, Nat.mul_zero, limbsVal_take_zero,
                Nat.zero_mul]
              rw [hdstZero, limbsVal_replicate_zero]
    · fsteps_straight
      refine hJ 0#64 m1 ⟨(st.scratch.drop na).take nout, list_drop_take_len hscrFits,
        Nat.zero_le _, rfl, ?_⟩
      unfold BiPool.LimbsAt; rw [hdstPtrEq]; fperm hm1
  · fbranch hnz h0
    · have hmodNz : shift.toNat % 64 ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq (by
        change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat; rw [hbsN, h]; rfl))
      exact hJ 1#64 m ⟨rfl, by simp [hmodNz]⟩
    · have hmod0 : shift.toNat % 64 = 0 := by
        have h := congrArg BitVec.toNat h0
        change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat at h; rwa [hbsN] at h
      exact hJ 0#64 m ⟨rfl, by simp [hmod0]⟩

private theorem arf_shr_inc_step {dXs : List (BitVec 64)} {i nq : Nat}
    (hi : i < nq) (hdL : nq ≤ dXs.length) :
    let w := dXs[i]'(Nat.lt_of_lt_of_le hi hdL) + 1#64; let c : Nat := if w = 0#64 then 1 else 0
    w.toNat + 2 ^ 64 * c = (dXs[i]'(Nat.lt_of_lt_of_le hi hdL)).toNat + 1 := by
  dsimp only; have hiD : i < dXs.length := Nat.lt_of_lt_of_le hi hdL; have hlt := (dXs[i]'hiD).isLt
  by_cases hmax : (dXs[i]'hiD).toNat = 2 ^ 64 - 1
  · have hw0 : dXs[i]'hiD + 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hmax, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact d_true rfl
    simp [hw0, hmax]
  · have hlt1 : (dXs[i]'hiD).toNat + 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hlt) fun heq =>
        hmax (Nat.sub_eq_of_eq_add heq.symm).symm
    have hadd : (dXs[i]'hiD + 1#64).toNat = (dXs[i]'hiD).toNat + 1 := bv64_add1_tn hlt1
    have hwNe : dXs[i]'hiD + 1#64 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [hadd] at this; simp at this
    simp [hwNe, hadd]

private theorem arf_shr_inc_step_inv {dXs dstXs : List (BitVec 64)} {i nq : Nat}
    (hi : i < nq) (hdL : nq ≤ dXs.length) (hdstL : nq ≤ dstXs.length)
    (hdDrop : dXs.drop i = dstXs.drop i)
    (hdInv : limbsVal (dXs.take i) + 2 ^ (64 * i) * 1 = limbsVal (dstXs.take i) + 1) :
    let w := dXs[i]'(Nat.lt_of_lt_of_le hi hdL) + 1#64
    let c' : BitVec 64 := if w = 0#64 then 1#64 else 0#64
    (dXs.set i w).drop (i + 1) = dstXs.drop (i + 1) ∧
    limbsVal ((dXs.set i w).take (i + 1)) + 2 ^ (64 * (i + 1)) * c'.toNat =
      limbsVal (dstXs.take (i + 1)) + 1 := by
  dsimp only; have hiD : i < dXs.length := Nat.lt_of_lt_of_le hi hdL
  have hiDst : i < dstXs.length := Nat.lt_of_lt_of_le hi hdstL; let w := dXs[i]'hiD + 1#64
  have hstep := arf_shr_inc_step hi hdL
  have hdEq : dXs[i]'hiD = dstXs[i]'hiDst := by
    have h1 : (dXs.drop i)[0]? = (dstXs.drop i)[0]? := by rw [hdDrop]
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hiD,
      List.getElem?_eq_getElem hiDst] at h1
    exact Option.some.inj h1
  constructor
  · rw [List.drop_set_of_lt (Nat.lt_succ_self i)]
    have h2 : dXs.drop (i + 1) = (dXs.drop i).drop 1 := by rw [List.drop_drop]
    have h3 : dstXs.drop (i + 1) = (dstXs.drop i).drop 1 := by rw [List.drop_drop]
    rw [h2, h3, hdDrop]
  · rw [list_take_succ_append (by simp [hiD])]
    simp only [List.take_set_of_le (Nat.le_refl i), List.getElem_set_self, limbsVal_snoc,
      limbsVal_take_succ hiDst, List.length_take_of_le (Nat.le_of_lt hiD)]
    have hcN : (if w = 0#64 then (1#64 : BitVec 64) else 0#64).toNat =
        if w = 0#64 then 1 else 0 := by
      by_cases hw : w = 0#64 <;> simp only [hw, ↓reduceIte] <;> rfl
    rw [Nat.mul_one] at hdInv; rw [hcN]
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mul_assoc]; have hmul := congrArg (2 ^ (64 * i) * ·) hstep
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
    conv at hmul => rhs; lhs; arg 2; arg 1; rw [hdEq]
    dsimp only [w] at hmul ⊢
    calc limbsVal (dXs.take i) + 2 ^ (64 * i) * w.toNat +
            2 ^ (64 * i) * (2 ^ 64 * if w = 0#64 then 1 else 0)
        = limbsVal (dXs.take i) + (2 ^ (64 * i) * w.toNat +
            2 ^ (64 * i) * (2 ^ 64 * if w = 0#64 then 1 else 0)) := Nat.add_assoc _ _ _
      _ = limbsVal (dXs.take i) + (2 ^ (64 * i) * (dstXs[i]'hiDst).toNat + 2 ^ (64 * i)) := by
            rw [hmul]
      _ = (limbsVal (dXs.take i) + 2 ^ (64 * i)) +
            2 ^ (64 * i) * (dstXs[i]'hiDst).toNat := by ac_rfl
      _ = limbsVal (dstXs.take i) + 2 ^ (64 * i) * (dstXs[i]'hiDst).toNat + 1 := by
            rw [hdInv]; ac_rfl

private theorem arf_shr_inc_finish_carry {dXs dstXs : List (BitVec 64)} {nq qv : Nat}
    (hdL : nq + 1 ≤ dXs.length) (hdstVal : limbsVal (dstXs.take nq) = qv)
    (hdInv : limbsVal (dXs.take nq) + 2 ^ (64 * nq) * 1 = limbsVal (dstXs.take nq) + 1) :
    limbsVal ((dXs.set nq 1#64).take (nq + 1)) = qv + 1 := by
  rw [list_take_succ_append (by rw [List.length_set]; exact hdL)]
  simp only [List.take_set_of_le (Nat.le_refl nq), List.getElem_set_self, limbsVal_snoc,
    show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [List.length_take_of_le (Nat.le_of_lt hdL), hdInv, hdstVal]

private theorem arf_shr_inc_finish_nocarry {dXs dstXs : List (BitVec 64)} {i nq qv : Nat}
    (hi : i ≤ nq) (hdL : nq ≤ dXs.length) (hdstL : nq ≤ dstXs.length)
    (hdDrop : dXs.drop i = dstXs.drop i) (hdstVal : limbsVal (dstXs.take nq) = qv)
    (hdInv : limbsVal (dXs.take i) = limbsVal (dstXs.take i) + 1) :
    limbsVal (dXs.take nq) = qv + 1 := by
  have hsp : dXs.take nq = dXs.take i ++ (dXs.drop i).take (nq - i) := by
    have h1 := (List.take_append_drop i (dXs.take nq)).symm
    rwa [List.take_take, Nat.min_eq_left hi, List.drop_take] at h1
  have hsp0 : dstXs.take nq = dstXs.take i ++ (dstXs.drop i).take (nq - i) := by
    have h1 := (List.take_append_drop i (dstXs.take nq)).symm
    rwa [List.take_take, Nat.min_eq_left hi, List.drop_take] at h1
  rw [hsp, limbsVal_append, List.length_take_of_le (Nat.le_trans hi hdL), hdDrop, hdInv,
    ← hdstVal, hsp0, limbsVal_append, List.length_take_of_le (Nat.le_trans hi hdstL)]
  ac_rfl

private theorem arf_shr_bs_pos_step_inv {srcXs dXs : List (BitVec 64)} {ws na j bs : Nat}
    (hsrcL : srcXs.length = na) (hdL : na + 1 ≤ dXs.length) (hws : ws < na)
    (hj : j < na - ws) (hbs1 : 1 ≤ bs) (hbs63 : bs < 64)
    (hdInv : limbsVal (dXs.take j) * 2 ^ bs +
      (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take j) +
        2 ^ (64 * j) * (if h : ws + j < na then
          (srcXs[ws + j]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0)) :
    let loW := srcXs[ws + j]'(hsrcL.symm ▸ Nat.add_lt_of_lt_sub' hj)
    let hiW := if h : ws + j + 1 < na then srcXs[ws + j + 1]'(hsrcL.symm ▸ h) else 0#64
    let wOut := (loW >>> (bs % 64)) ||| (hiW <<< ((64 - bs) % 64))
    limbsVal ((dXs.set j wOut).take (j + 1)) * 2 ^ bs +
      (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take (j + 1)) +
        2 ^ (64 * (j + 1)) *
          (if h : ws + (j + 1) < na then
            (srcXs[ws + (j + 1)]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0) := by
  dsimp only; have hwsjLt : ws + j < na := Nat.add_lt_of_lt_sub' hj
  have hjD : j < dXs.length := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le hj (Nat.sub_le na ws)) (Nat.le_trans (Nat.le_succ na) hdL)
  let loW := srcXs[ws + j]'(hsrcL.symm ▸ hwsjLt)
  let hiW := if h : ws + j + 1 < na then srcXs[ws + j + 1]'(hsrcL.symm ▸ h) else 0#64
  let wOut := (loW >>> (bs % 64)) ||| (hiW <<< ((64 - bs) % 64))
  have hcomb := bv64_shr_combine_mul (loW := loW) (hiW := hiW) hbs1 hbs63
  have hhiMod : hiW.toNat % 2 ^ bs =
      if h : ws + (j + 1) < na then
        (srcXs[ws + (j + 1)]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0 := by
    dsimp only [hiW]
    by_cases h : ws + j + 1 < na
    · have h' : ws + (j + 1) < na := Nat.add_assoc ws j 1 ▸ h
      simp only [h, h', ↓reduceDIte]; congr 2
    · have h' : ¬ ws + (j + 1) < na := fun hh => h (Nat.add_assoc ws j 1 ▸ hh); simp [h, h']
  have hjDrop : j < (srcXs.drop ws).length := by rw [List.length_drop, hsrcL]; exact hj
  rw [list_take_succ_append (by simp [hjD])]
  simp only [List.take_set_of_le (Nat.le_refl j), List.getElem_set_self, limbsVal_snoc,
    limbsVal_take_succ hjDrop, List.getElem_drop, List.length_take_of_le (Nat.le_of_lt hjD)]
  simp only [hwsjLt, ↓reduceDIte] at hdInv; rw [Nat.add_mul, Nat.mul_assoc, ← hhiMod]
  have hpow : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
  rw [hpow, Nat.mul_assoc]; have hmul := congrArg (2 ^ (64 * j) * ·) hcomb
  rw [Nat.mul_add, Nat.mul_add] at hmul; dsimp only [wOut, loW, hiW] at hmul ⊢
  have hL : limbsVal (dXs.take j) * 2 ^ bs + 2 ^ (64 * j) * (wOut.toNat * 2 ^ bs) +
      (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs + 2 ^ (64 * j) * (loW.toNat % 2 ^ bs) =
      limbsVal ((srcXs.drop ws).take j) + 2 ^ (64 * j) * (loW.toNat % 2 ^ bs) +
        (2 ^ (64 * j) * loW.toNat + 2 ^ (64 * j) * (2 ^ 64 * (hiW.toNat % 2 ^ bs))) :=
    calc _ = (limbsVal (dXs.take j) * 2 ^ bs + (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs) +
              (2 ^ (64 * j) * (wOut.toNat * 2 ^ bs) + 2 ^ (64 * j) * (loW.toNat % 2 ^ bs)) := by
              ac_rfl
      _ = _ := by rw [hdInv, hmul]
  have hR : limbsVal ((srcXs.drop ws).take j) + 2 ^ (64 * j) * (loW.toNat % 2 ^ bs) +
      (2 ^ (64 * j) * loW.toNat + 2 ^ (64 * j) * (2 ^ 64 * (hiW.toNat % 2 ^ bs))) =
      (limbsVal ((srcXs.drop ws).take j) + 2 ^ (64 * j) * loW.toNat +
        2 ^ (64 * j) * (2 ^ 64 * (hiW.toNat % 2 ^ bs))) + 2 ^ (64 * j) * (loW.toNat % 2 ^ bs) := by
    ac_rfl
  exact Nat.add_right_cancel (hL.trans hR)

private theorem arf_shr_inv_cast {srcXs dXs : List (BitVec 64)} {ws na bs j1 j2 : Nat}
    (hsrcL : srcXs.length = na) (hws : ws < na) (h : j1 = j2)
    (hinv : limbsVal (dXs.take j1) * 2 ^ bs + (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take j1) + 2 ^ (64 * j1) *
        (if h : ws + j1 < na then (srcXs[ws + j1]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0)) :
    limbsVal (dXs.take j2) * 2 ^ bs + (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take j2) + 2 ^ (64 * j2) *
        (if h : ws + j2 < na then (srcXs[ws + j2]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0) := by
  subst h; exact hinv

private theorem arf_shr_bs_pos_finish {srcXs dXs : List (BitVec 64)} {ws na bs zAbs : Nat}
    (hsrcL : srcXs.length = na) (hws : ws < na) (_hbs1 : 1 ≤ bs)
    (hsrcVal : limbsVal (srcXs.take na) = zAbs)
    (hdInv : limbsVal (dXs.take (na - ws)) * 2 ^ bs +
      (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take (na - ws)) +
        2 ^ (64 * (na - ws)) *
          (if h : ws + (na - ws) < na then
            (srcXs[ws + (na - ws)]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0)) :
    limbsVal (dXs.take (na - ws)) = zAbs / 2 ^ (64 * ws + bs) := by
  have hnotLt : ¬ ws + (na - ws) < na := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt hws)]; exact Nat.lt_irrefl na
  simp only [hnotLt, ↓reduceDIte, Nat.mul_zero, Nat.add_zero] at hdInv
  have hmLt : (srcXs[ws]'(hsrcL.symm ▸ hws)).toNat % 2 ^ bs < 2 ^ bs :=
    Nat.mod_lt _ (Nat.two_pow_pos bs)
  have hdiv1 : limbsVal (dXs.take (na - ws)) =
      limbsVal ((srcXs.drop ws).take (na - ws)) / 2 ^ bs := by
    rw [← hdInv, Nat.mul_comm _ (2 ^ bs), Nat.mul_add_div (Nat.two_pow_pos bs),
      Nat.div_eq_of_lt hmLt, Nat.add_zero]
  rw [hdiv1, limbsVal_shr_bs0 hws (Nat.le_of_eq hsrcL.symm), hsrcVal, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]

private theorem arf_shr_qodd_iff {dstXs : List (BitVec 64)} {nq qv : Nat}
    (hnqPos : 0 < nq) (hdstL : nq ≤ dstXs.length) (hdstVal : limbsVal (dstXs.take nq) = qv) :
    ((dstXs[0]'(Nat.lt_of_lt_of_le hnqPos hdstL) &&& 1#64) ≠ 0#64) ↔ qv % 2 = 1 := by
  have h0D : 0 < dstXs.length := Nat.lt_of_lt_of_le hnqPos hdstL
  have hbit0 : (dstXs[0]'h0D &&& 1#64).toNat = qv % 2 := by
    rw [← hdstVal, BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.and_one_is_mod]
    have hcons : dstXs.take nq = dstXs[0]'h0D :: (dstXs.drop 1).take (nq - 1) := by
      rcases dstXs with _ | ⟨d0, ds⟩
      · exact absurd h0D (Nat.lt_irrefl 0)
      · conv => lhs; rw [← Nat.sub_add_cancel hnqPos]
        rw [List.take_succ_cons]; simp
    rw [hcons, limbsVal_cons, show 2 ^ 64 = 2 * 2 ^ 63 from d_true rfl,
      Nat.mul_assoc, Nat.add_mul_mod_self_left]
  constructor
  · intro hne
    have h1 : (dstXs[0]'h0D &&& 1#64).toNat ≠ 0 := fun h0 =>
      hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [hbit0] at h1; exact (Nat.mod_two_eq_zero_or_one qv).resolve_left h1
  · intro h1 h0; have h := congrArg BitVec.toNat h0
    rw [hbit0, h1] at h; exact absurd h (d_true rfl)

private abbrev ShrFrame (pool : BitVec 64) (st : PoolState) (srcXs dstXs : List (BitVec 64))
    (na : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 na * 8#64) dstXs ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 1)))
      (st.scratch.drop (2 * na + 1)) ⋆ R

private theorem arf_shr_pack_tail {Γ : Env} {Q : Post [i64, i64]} {X : XPost}
    {pool : BitVec 64} {st : PoolState} {z : Int} {shift rnd remNz negBv nqF : BitVec 64}
    {srcXs dstF : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {hbB bhB remB incB : Bool}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    (hwf : st.Wf) (hzNe : z ≠ 0) (hshPos : 1 ≤ shift.toNat)
    (hnaMax : biLimbs z < biMaxLimbs) (hscrFits : 2 * biLimbs z + 1 ≤ st.scratch.length)
    (hfreeOk : biLimbs z + 1 ≤ st.freeLimbs) (hsrcL : srcXs.length = biLimbs z)
    (hdstFL : dstF.length = biLimbs z + 1) (hnqFLe : nqF.toNat ≤ biLimbs z + 1)
    (hnegEq : negBv = if z < 0 then 1#64 else 0#64)
    (hhalf : hbB = true ↔ 2 ^ (shift.toNat - 1) ≤ z.natAbs % 2 ^ shift.toNat)
    (hbelow : bhB = true ↔ z.natAbs % 2 ^ (shift.toNat - 1) ≠ 0)
    (hrem : remB = (hbB || bhB)) (hremBEq : remB = decide (remNz ≠ 0#64))
    (hinc : incB =
      if remB then
        if rnd = 1#64 then true
        else if rnd = 2#64 then decide (z < 0)
        else if rnd = 3#64 then decide (¬ z < 0)
        else if rnd = 4#64 then hbB && (bhB || decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1))
        else false
      else false)
    (hdstFVal : limbsVal (dstF.take nqF.toNat) =
      z.natAbs / 2 ^ shift.toNat + (if incB then 1 else 0))
    (hm : ShrFrame pool st srcXs dstF (biLimbs z) R m)
    (hQ : ∀ (res inx : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if res = biOom then 0 else biLimbs z + 1) →
      (z ≠ 0 → shift ≠ 0#64 → 2 * biLimbs z + 1 ≤ st.scratch.length → res ≠ biOom) →
      (res = biOom ∨
        ∃ q : Int, BigInt.Denotes st' res q ∧ biLimbs q ≤ biLimbs z ∧
          (inx = 0#64 → z = q * (2 ^ shift.toNat : Nat)) ∧
          (inx ≠ 0#64 → (q - 1) * (2 ^ shift.toNat : Nat) ≤ z ∧
            z ≤ (q + 1) * (2 ^ shift.toNat : Nat)) ∧
          (rnd = 0#64 → q = z.tdiv (2 ^ shift.toNat : Nat)) ∧
          (rnd = 2#64 → q = z.ediv (2 ^ shift.toNat : Nat)) ∧
          (rnd = 4#64 → (2 * q - 1) * (2 ^ shift.toNat : Nat) ≤ 2 * z ∧
            2 * z ≤ (2 * q + 1) * (2 ^ shift.toNat : Nat))) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, inx, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
      (Arg.var pool, Arg.var negBv, Arg.var (st.scratchPtr + BitVec.ofNat 64 (biLimbs z) * 8#64),
        Arg.var nqF, ())
      fun p => .ret (Arg.var p.1, Arg.var remNz, ())) m := by
  let na := biLimbs z
  obtain ⟨hqMagLe, hEx, hInx, hR0, hR2, hR4⟩ := shr_rnd_modes hshPos hhalf hbelow hrem hinc
  let qMag := z.natAbs / 2 ^ shift.toNat + if incB then 1 else 0
  let qVal : Int := if z < 0 then -(qMag : Int) else (qMag : Int)
  have hqLimbs : biLimbs qVal ≤ na := biLimbs_of_shr_rnd_le hzNe hshPos hqMagLe
  have hqSignEq : (if negBv = 0#64 then ((limbsVal (dstF.take nqF.toNat) : Nat) : Int)
      else -((limbsVal (dstF.take nqF.toNat) : Nat) : Int)) = qVal := by
    rw [hdstFVal, hnegEq]; by_cases hzn : z < 0 <;> simp [qVal, qMag, hzn]
  refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, dstF, array64 st.scratchPtr srcXs ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 1)))
        (st.scratch.drop (2 * na + 1)) ⋆ R,
    hwf, hnegEq ▸ ite_bv01 _, hdstFL.symm ▸ hnqFLe,
    hqSignEq.symm ▸ Nat.lt_of_le_of_lt hqLimbs hnaMax,
    hqSignEq.symm ▸ Nat.le_trans (Nat.add_le_add_right hqLimbs 1) hfreeOk,
    by unfold ShrFrame at hm; fperm hm,
    fun rh st' m6 hwf' hExt' hlen' _ hrhNz hden' hm6 => ?_⟩
  dsimp only; fsteps_straight; rw [hqSignEq] at hlen' hden'
  have h2na1 : na + (na + 1) = 2 * na + 1 := by rw [← Nat.add_assoc, ← Nat.two_mul]
  obtain ⟨hwfFin, hExtFin, hlenFin, hdenLift, hm6Full⟩ :=
    bipool_rejoin_scratch_3 (n2 := na + 1) (m := m6) hwf hwf' hExt' hsrcL hdstFL
      (h2na1.symm ▸ hscrFits) (by rw [h2na1]; fperm hm6)
  exact hQ rh remNz _ m6 hwfFin hExtFin (by
      rw [hlenFin]; unfold biOom; simp only [hrhNz, ↓reduceIte]
      exact Nat.le_trans hlen' (Nat.add_le_add_right (Nat.add_le_add_left hqLimbs _) 1))
    (fun _ _ _ => hrhNz)
    (Or.inr ⟨qVal, hdenLift _ _ hden', hqLimbs,
      fun hr0 => hEx (by rw [hremBEq, hr0]; exact d_true rfl),
      fun hrNz => hInx (by rw [hremBEq]; simp [hrNz]), hR0, hR2, hR4⟩) hm6Full

private theorem arf_shr_below_loop_zero {srcXs : List (BitVec 64)} {i : Nat}
    (hi : i < srcXs.length) (hz : srcXs[i] = 0#64) :
    (∃ j < i + 1, srcXs[j]! ≠ 0#64) ↔ (∃ j < i, srcXs[j]! ≠ 0#64) := by
  constructor
  · rintro ⟨j, hj, hne⟩
    by_cases hjeq : j = i
    · subst hjeq; rw [getElem!_pos srcXs j hi] at hne; exact absurd hz hne
    · exact ⟨j, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq, hne⟩
  · rintro ⟨j, hj, hne⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hne⟩

private theorem arf_shr_add1_toNat {x : BitVec 64} {n : Nat}
    (hx : x.toNat < n) (hn : n < biMaxLimbs) : (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_tn (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hx hn) 1) (d_true rfl))

private theorem arf_shr_wsj_toNat {shift j : BitVec 64} {na : Nat}
    (h : shift.toNat / 64 + j.toNat < na) (hna : na < biMaxLimbs) :
    ((shift >>> (6 : Nat)) + j).toNat = shift.toNat / 64 + j.toNat := by
  have hws := bv64_shr_toNat_eq shift 6
  rw [bv64_add_tn (by rw [hws]; exact Nat.lt_trans h (nat_biMax_lt64 hna)), hws]

private theorem arf_shr_bs0_step {srcXs dXs : List (BitVec 64)} {ws na j : Nat}
    (hsrcL : srcXs.length = na) (hdL : na + 1 ≤ dXs.length)
    (hj : j < na - ws) (hdEq : dXs.take j = (srcXs.drop ws).take j) :
    (dXs.set j (srcXs[ws + j]'(hsrcL.symm ▸ Nat.add_lt_of_lt_sub' hj))).take (j + 1) =
      (srcXs.drop ws).take (j + 1) := by
  have hjD : j < dXs.length := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le hj (Nat.sub_le na ws)) (Nat.le_trans (Nat.le_succ na) hdL)
  have hjDr : j < (srcXs.drop ws).length := by rw [List.length_drop, hsrcL]; exact hj
  rw [list_take_succ_append (by simp [hjD]), list_take_succ_append hjDr]
  simp [List.take_set_of_le (Nat.le_refl j), hdEq]

private theorem arf_shr_unpack_split {pool : BitVec 64} {st : PoolState} {na : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hscrFits : 2 * na + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m) :
    (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
      array64 st.scratchPtr (st.scratch.take na) ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) ((st.scratch.drop na).take (na + 1)) ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 1)))
         (st.scratch.drop (2 * na + 1)) ⋆ R)) m := by
  have h2na1 : na + (na + 1) = 2 * na + 1 := by rw [← Nat.add_assoc, ← Nat.two_mul]
  unfold BiPool.At BiPool.LimbsAt at hm
  rw [array64_split3 st.scratchPtr st.scratch na (na + 1) (h2na1.symm ▸ hscrFits), h2na1] at hm
  fperm hm

private theorem bv64_and1_zero_or_one (x : BitVec 64) : (x &&& 1) = 0#64 ∨ (x &&& 1) = 1#64 := by
  have hmod : (x &&& 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq (hmod.trans h))
  · exact Or.inr (BitVec.eq_of_toNat_eq (hmod.trans h))

private theorem arf_shr_zero_post {st : PoolState} {a shift rnd : BitVec 64} {z : Int}
    (ha1 : a = 1#64) (hz0 : z = 0) (hden : BigInt.Denotes st a z) :
    (1#64 = biOom ∨ ∃ q : Int, BigInt.Denotes st 1#64 q ∧ biLimbs q ≤ biLimbs z ∧
      (0#64 = 0#64 → z = q * (2 ^ shift.toNat : Nat)) ∧
      (0#64 ≠ 0#64 → (q - 1) * (2 ^ shift.toNat : Nat) ≤ z ∧
        z ≤ (q + 1) * (2 ^ shift.toNat : Nat)) ∧
      (rnd = 0#64 → q = z.tdiv (2 ^ shift.toNat : Nat)) ∧
      (rnd = 2#64 → q = z.ediv (2 ^ shift.toNat : Nat)) ∧
      (rnd = 4#64 → (2 * q - 1) * (2 ^ shift.toNat : Nat) ≤ 2 * z ∧
        2 * z ≤ (2 * q + 1) * (2 ^ shift.toNat : Nat))) :=
  Or.inr ⟨0, by rw [← hz0]; simpa [ha1] using hden, by rw [hz0]; exact Nat.le_refl _,
    fun _ => by rw [hz0]; simp, fun h => absurd rfl h, fun _ => by rw [hz0, Int.zero_tdiv],
    fun _ => by rw [hz0]; change 0 = (0 : Int) / _; rw [Int.zero_ediv],
    fun _ => by
      rw [hz0]; simp only [Int.mul_zero, Int.zero_sub, Int.zero_add, Int.neg_mul, Int.one_mul]
      exact ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), Int.natCast_nonneg _⟩⟩

private theorem arf_shr_shift0_post {st : PoolState} {a shift rnd : BitVec 64} {z : Int}
    (hsh0 : shift = 0#64) (hden : BigInt.Denotes st a z) :
    (a = biOom ∨ ∃ q : Int, BigInt.Denotes st a q ∧ biLimbs q ≤ biLimbs z ∧
      (0#64 = 0#64 → z = q * (2 ^ shift.toNat : Nat)) ∧
      (0#64 ≠ 0#64 → (q - 1) * (2 ^ shift.toNat : Nat) ≤ z ∧
        z ≤ (q + 1) * (2 ^ shift.toNat : Nat)) ∧
      (rnd = 0#64 → q = z.tdiv (2 ^ shift.toNat : Nat)) ∧
      (rnd = 2#64 → q = z.ediv (2 ^ shift.toNat : Nat)) ∧
      (rnd = 4#64 → (2 * q - 1) * (2 ^ shift.toNat : Nat) ≤ 2 * z ∧
        2 * z ≤ (2 * q + 1) * (2 ^ shift.toNat : Nat))) :=
  Or.inr ⟨z, hden, Nat.le_refl _, fun _ => by simp [hsh0], fun h => absurd rfl h,
    fun _ => by simp [hsh0], fun _ => by simp [hsh0]; exact (Int.ediv_one z).symm,
    fun _ => by
      simp only [hsh0, BitVec.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one]
      exact ⟨Int.sub_le_self _ (d_true rfl), Int.le_add_of_nonneg_right (d_true rfl)⟩⟩

private theorem arf_shr_setup_arith {st : PoolState} {shift : BitVec 64} {z : Int}
    (hwf : st.Wf) (hzNe : z ≠ 0) (hshPos : 1 ≤ shift.toNat) (hnaMax : biLimbs z < biMaxLimbs) :
    1 ≤ biLimbs z ∧ (BitVec.ofNat 64 (biLimbs z)).toNat = biLimbs z ∧
    BitVec.ofNat 64 (biLimbs z) ≠ 0#64 ∧
    (2 * BitVec.ofNat 64 (biLimbs z) + 1).toNat = 2 * biLimbs z + 1 ∧
    (BitVec.ofNat 64 st.scratch.length).toNat = st.scratch.length ∧
    ((shift - 1) >>> (6 : Nat)).toNat = (shift.toNat - 1) / 64 ∧
    ((shift - 1) &&& 63).toNat = (shift.toNat - 1) % 64 ∧
    (shift >>> (6 : Nat)).toNat = shift.toNat / 64 ∧
    (shift &&& 63).toNat = shift.toNat % 64 := by
  have hnaPos : 1 ≤ biLimbs z := by unfold biLimbs limbLenNat; simp [Int.natAbs_ne_zero.mpr hzNe]
  have hnaLt64 := nat_biMax_lt64 hnaMax
  have hnaN : (BitVec.ofNat 64 (biLimbs z)).toNat = biLimbs z := bv64_ofNat_tn hnaLt64
  have hhidxN : (shift - 1).toNat = shift.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := (1 : BitVec 64))).mpr hshPos)]; rfl
  have h2naLt : 2 * biLimbs z < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnaMax (d_true rfl)) (d_true rfl)
  have h2na1Lt : 2 * biLimbs z + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hnaMax (d_true rfl)) 1)
      (d_true rfl)
  refine ⟨hnaPos, hnaN, bv64_ne0_of_pos_lt hnaPos hnaLt64, by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hnaN, show (2 : BitVec 64).toNat = 2 from rfl,
        show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h2naLt,
        Nat.mod_eq_of_lt h2na1Lt],
    bv64_ofNat_tn (nat_p58_lt64 hwf.2.2),
    by rw [bv64_shr_toNat_eq, hhidxN],
    by rw [BitVec.toNat_and, hhidxN, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
         Nat.and_two_pow_sub_one_eq_mod],
    bv64_shr_toNat_eq shift 6,
    by rw [BitVec.toNat_and, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
         Nat.and_two_pow_sub_one_eq_mod]⟩

theorem arf_bi_shr_rnd_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, arfBiShrRndSpec xs m Q X → Func.wp Γ arf_bi_shr_rnd.body xs m Q X := by
  rintro ⟨pool, a, shift, rnd, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hbud, hm, hQ⟩
  dsimp only [Func.wp, arf_bi_shr_rnd, arf_bi_shr_rnd_body]; let na := biLimbs z
  fbranch ha1 haNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp ha1; rw [ha1]
    exact hQ 1#64 0#64 st m hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _)
      (fun h => absurd hz0 h) (arf_shr_zero_post ha1 hz0 hden) hm
  fbranch ha0 haNe0; · exact absurd ha0 (BigInt.Denotes.ne_zero hden)
  fbranch hsh0 hshNz
  · exact hQ a 0#64 st m hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _)
      (fun _ h => absurd hsh0 h) (arf_shr_shift0_post hsh0 hden) hm
  have hzNe : z ≠ 0 := fun h0 => haNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hshPos : 1 ≤ shift.toNat := bv64_ne_zero_toNat_pos hshNz
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  obtain ⟨hnaPos, hnaN, hnaNe0, h2naN, hscapN, hhwN, hhbN, hwsN, hbsN⟩ :=
    arf_shr_setup_arith hwf hzNe hshPos hnaMax
  fcall! hLen
  fbranch h0 _h; · exact absurd h0 hnaNe0
  fbranch hgtMax _h
  · exfalso; have hgt' : (BitVec.ofNat 64 na).toNat > 268435455 := hgtMax
    rw [hnaN] at hgt'; exact Nat.lt_asymm hnaMax hgt'
  fsteps_straight; refine wp_ld (bipool_load_scratch_cap hm) ?_; fsteps_straight
  fbranch hgtScr hleScr
  · exact hQ 0#64 0#64 st m hwf (PoolState.Extends.refl st) (by simp)
      (fun _ _ h2 => by
        have hgt' : (2 * BitVec.ofNat 64 na + 1).toNat >
            (BitVec.ofNat 64 st.scratch.length).toNat := hgtScr
        rw [h2naN, hscapN] at hgt'; exact absurd h2 (Nat.not_le.mpr hgt')) (Or.inl rfl) hm
  have hscrFits : 2 * na + 1 ≤ st.scratch.length := by rw [h2naN, hscapN] at hleScr; exact hleScr
  have hnaLeScr : na ≤ st.scratch.length :=
    Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left na (d_true rfl)) (Nat.le_succ _)) hscrFits
  have hna2LeScr : na + (na + 1) ≤ st.scratch.length := by rwa [← Nat.add_assoc, ← Nat.two_mul]
  have hfreeOk : na + 1 ≤ st.freeLimbs := hbud hzNe hshNz hscrFits
  fsteps_straight; refine wp_ld (bipool_load_scratch_ptr hm) ?_; fsteps_straight
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, st.scratch.take na, _, hwf, hden,
    by rw [List.length_take_of_le hnaLeScr]; exact Nat.le_refl _,
    arf_shr_unpack_split hscrFits hm, fun srcXs m1 hsrcLen hsrcVal _ hm1 => ?_⟩
  dsimp only; have hsrcL : srcXs.length = na := by rw [hsrcLen, List.length_take_of_le hnaLeScr]
  let dstPtr := st.scratchPtr + BitVec.ofNat 64 na * 8#64
  let negBv : BitVec 64 := BitVec.ofNat 64 (2 * na + if z < 0 then 1 else 0) &&& 1
  have hnegEq : negBv = if z < 0 then 1#64 else 0#64 := bi_negBv_eq hnaMax
  let hw := (shift.toNat - 1) / 64; let hb := (shift.toNat - 1) % 64
  have hhbLt64 : hb < 64 := Nat.mod_lt _ (d_true rfl)
  obtain ⟨hhalfSpec, hbelowSpec⟩ :=
    limbsVal_shr_bit_extract (src := srcXs) (na := na) (shift := shift.toNat)
      (Nat.le_of_eq hsrcL.symm) hshPos
  rw [hsrcVal] at hhalfSpec hbelowSpec
  have hm1Shr : ShrFrame pool st srcXs ((st.scratch.drop na).take (na + 1)) na R m1 := by
    unfold ShrFrame BiPool.LimbsAt; rw [bv64_mul8_ofNat]; fperm hm1
  -- 1. `half_bit`
  fsteps_straight
  fjoin_vars (inv := fun halfBit ml => m1 = ml ∧ (halfBit = 0#64 ∨ halfBit = 1#64) ∧
    (halfBit ≠ 0#64 ↔ 2 ^ (shift.toNat - 1) ≤ z.natAbs % 2 ^ shift.toNat)); rotate_left
  · fbranch hhwLt hhwGe
    · have hhwLtN : hw < na := by rw [hhwN, hnaN] at hhwLt; exact hhwLt
      have hhwS : hw < srcXs.length := hsrcL.symm ▸ hhwLtN
      fsteps_straight; refine wp_ld (by
        rw [bv64_ptr_add_mul8_imm, hhwN]; exact loadVal_array64 hhwS (fperm% hm1)) ?_
      fsteps_straight
      have hbitEq : ((srcXs[hw]'hhwS >>> (((shift - 1) &&& 63).toNat % 64)) &&& 1) =
          ((srcXs[hw]! >>> hb) &&& 1#64) := by
        rw [getElem!_pos srcXs hw hhwS, hhbN, Nat.mod_eq_of_lt hhbLt64]; rfl
      exact hJ _ m1 ⟨rfl, bv64_and1_zero_or_one _, by
        rw [hbitEq, ← hhalfSpec]; dsimp only [hw, hb] at hhwLtN ⊢; simp [hhwLtN]⟩
    · have hnot : ¬ hw < na := Nat.not_lt.mpr (by rw [hhwN, hnaN] at hhwGe; exact hhwGe)
      fsteps_straight; exact hJ 0#64 m1 ⟨rfl, Or.inl rfl, by
        rw [← hhalfSpec]; dsimp only [hw] at hnot; simp [hnot]⟩
  rintro ⟨rfl, hhalf01, hhalfIff⟩
  -- 2. `lim = min(hw, na)` and `below_half`
  fjoin_vars (inv := fun lim ml => m1 = ml ∧ lim.toNat = min hw na); rotate_left
  · fbranch hlt hge
    · fsteps_straight; exact hJ _ m1 ⟨rfl, by
        rw [hhwN, Nat.min_eq_left (Nat.le_of_lt (by rw [hhwN, hnaN] at hlt; exact hlt))]⟩
    · fsteps_straight; exact hJ _ m1 ⟨rfl, by
        rw [hnaN, Nat.min_eq_right (by rw [hhwN, hnaN] at hge; exact hge)]⟩
  rintro ⟨rfl, hlimEq⟩
  fwhile_vars (μ := fun _ i => min hw na - i.toNat)
    (inv := fun bh i ml => m1 = ml ∧ i.toNat ≤ min hw na ∧ (bh = 0#64 ∨ bh = 1#64) ∧
      (bh ≠ 0#64 ↔ ∃ j < i.toNat, srcXs[j]! ≠ 0#64)); rotate_left
  · fsteps_straight; exact hJ 0#64 0#64 m1 ⟨rfl, Nat.zero_le _, Or.inl rfl, by simp⟩
  rintro ⟨rfl, hiLe, hbh01, hbhIff⟩
  fbranch hlt hge
  · have hiLt : i.toNat < min hw na := by rw [hlimEq] at hlt; exact hlt
    have hiLtNa : i.toNat < na := Nat.lt_of_lt_of_le hiLt (Nat.min_le_right hw na)
    have hiS : i.toNat < srcXs.length := hsrcL.symm ▸ hiLtNa
    have hi1N := arf_shr_add1_toNat hiLtNa hnaMax
    fjoin_vars (inv := fun bh' ml' => m1 = ml' ∧ (bh' = 0#64 ∨ bh' = 1#64) ∧
      (bh' ≠ 0#64 ↔ ∃ j < i.toNat + 1, srcXs[j]! ≠ 0#64)); rotate_left
    · fsteps_straight; refine wp_ld (by
        rw [bv64_ptr_add_mul8_imm]; exact loadVal_array64 hiS (fperm% hm1)) ?_; fsteps_straight
      fbranch hnz hz
      · exact hJ 1#64 m1 ⟨rfl, Or.inr rfl,
          ⟨fun _ => ⟨i.toNat, Nat.lt_succ_self _, by rwa [getElem!_pos srcXs i.toNat hiS]⟩,
           fun _ => d_true rfl⟩⟩
      · exact hJ bh m1 ⟨rfl, hbh01, by rw [hbhIff, arf_shr_below_loop_zero hiS hz]⟩
    rintro ⟨rfl, hbh'01, hbh'Iff⟩; fsteps_straight
    exact hBack bh' (i + 1#64) m1 (hi1N ▸ nat_sub_dec hiLt)
      ⟨rfl, hi1N ▸ Nat.succ_le_of_lt hiLt, hbh'01, by rw [hi1N]; exact hbh'Iff⟩
  have hiEq : i.toNat = min hw na := Nat.le_antisymm hiLe (by rw [hlimEq] at hge; exact hge)
  rw [hiEq] at hbhIff
  fjoin_vars (inv := fun bh2 ml => m1 = ml ∧ (bh2 = 0#64 ∨ bh2 = 1#64) ∧
    (bh2 ≠ 0#64 ↔ z.natAbs % 2 ^ (shift.toNat - 1) ≠ 0)); rotate_left
  · fbranch hhwLt hhwGe
    · have hhwLtN : hw < na := by rw [hhwN, hnaN] at hhwLt; exact hhwLt
      have hhwS : hw < srcXs.length := hsrcL.symm ▸ hhwLtN
      fbranch hhbPos hhb0
      · have hhbPosN : 0 < hb := (by rw [hhbN] at hhbPos; exact hhbPos); have hJbh := hJ
        fjoin_vars (inv := fun bh' ml => m1 = ml ∧ (bh' = 0#64 ∨ bh' = 1#64) ∧
          (bh' ≠ 0#64 ↔ z.natAbs % 2 ^ (shift.toNat - 1) ≠ 0)); rotate_left
        · fsteps_straight; refine wp_ld (by
            rw [bv64_ptr_add_mul8_imm, hhwN]; exact loadVal_array64 hhwS (fperm% hm1)) ?_
          fsteps_straight; fbranch hmaskNz hmask0
          · refine hJ 1#64 m1 ⟨rfl, Or.inr rfl, ?_⟩
            rw [← hbelowSpec]; simp only [show (1#64 : BitVec 64) ≠ 0#64 from d_true rfl,
              ne_eq, not_false_eq_true, true_iff]
            right; refine ⟨hhwLtN, hhbPosN, ?_⟩
            rw [getElem!_pos srcXs hw hhwS]; rwa [hhbN, Nat.mod_eq_of_lt hhbLt64] at hmaskNz
          · refine hJ bh m1 ⟨rfl, hbh01, ?_⟩; rw [hbhIff, ← hbelowSpec]
            have hm0 : (srcXs[hw]! &&& ((1#64 <<< hb) - 1#64)) = 0#64 := by
              rw [getElem!_pos srcXs hw hhwS]; rwa [hhbN, Nat.mod_eq_of_lt hhbLt64] at hmask0
            dsimp only [hw, hb] at hm0 ⊢; rw [hm0]; simp
        rintro ⟨rfl, h1, h2⟩; fsteps_straight; exact hJbh bh' m1 ⟨rfl, h1, h2⟩
      · have hhbEq0 : hb = 0 := by rw [hhbN] at hhb0; exact Nat.eq_zero_of_le_zero hhb0
        fsteps_straight; exact hJ bh m1 ⟨rfl, hbh01, by
          rw [hbhIff, ← hbelowSpec]; dsimp only [hw, hb] at hhbEq0 ⊢; simp [hhbEq0]⟩
    · have hnot : ¬ hw < na := Nat.not_lt.mpr (by rw [hhwN, hnaN] at hhwGe; exact hhwGe)
      fsteps_straight; exact hJ bh m1 ⟨rfl, hbh01, by
        rw [hbhIff, ← hbelowSpec]; dsimp only [hw] at hnot ⊢; simp [hnot]⟩
  rintro ⟨rfl, hbh201, hbh2Iff⟩
  -- 3. `rem_nz`
  fjoin_vars (inv := fun remNz ml => m1 = ml ∧ (remNz = 0#64 ∨ remNz = 1#64) ∧
    (remNz ≠ 0#64 ↔ halfBit ≠ 0#64 ∨ bh2 ≠ 0#64)); rotate_left
  · fbranch hhNz hh0
    · fsteps_straight
      exact hJ 1#64 m1 ⟨rfl, Or.inr rfl, ⟨fun _ => Or.inl hhNz, fun _ => d_true rfl⟩⟩
    fbranch hbNz hb0
    · fsteps_straight
      exact hJ 1#64 m1 ⟨rfl, Or.inr rfl, ⟨fun _ => Or.inr hbNz, fun _ => d_true rfl⟩⟩
    fsteps_straight; exact hJ 0#64 m1 ⟨rfl, Or.inl rfl, by simp [hh0, hb0]⟩
  rintro ⟨rfl, hrem01, hremIff⟩
  -- 4. Shift limbs `dst[0..nq-1] = |z| / 2^shift`
  fsteps_straight
  fjoin_vars (inv := fun _j nq m2 => ∃ dstXs : List (BitVec 64), dstXs.length = na + 1 ∧
    nq.toNat ≤ na ∧ limbsVal (dstXs.take nq.toNat) = z.natAbs / 2 ^ shift.toNat ∧
    ShrFrame pool st srcXs dstXs na R m2); rotate_left
  · fbranch hwsLt hwsGe
    · have hwsLtN : shift.toNat / 64 < na := by rw [hwsN, hnaN] at hwsLt; exact hwsLt
      have hnqSub : (BitVec.ofNat 64 na - (shift >>> (6 : Nat))).toNat = na - shift.toNat / 64 := by
        rw [BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (by rw [hwsN, hnaN]; exact Nat.le_of_lt hwsLtN)), hnaN, hwsN]
      let ws := shift.toNat / 64; let nqN := na - ws; have hJOut := hJ; fsteps_straight
      fjoin_vars (inv := fun jOut mOut => ∃ dstXs : List (BitVec 64), dstXs.length = na + 1 ∧
        limbsVal (dstXs.take nqN) = z.natAbs / 2 ^ shift.toNat ∧
        ShrFrame pool st srcXs dstXs na R mOut); rotate_left
      · fbranch hbs0 hbsNz
        · have hmod0 : shift.toNat % 64 = 0 := by
            have h := congrArg BitVec.toNat hbs0; rwa [hbsN] at h
          have hJIn := hJ
          fwhile_vars (μ := fun j => nqN - j.toNat)
            (inv := fun j ml => ∃ dXs : List (BitVec 64), dXs.length = na + 1 ∧ j.toNat ≤ nqN ∧
              dXs.take j.toNat = (srcXs.drop ws).take j.toNat ∧
              ShrFrame pool st srcXs dXs na R ml); rotate_left
          · fsteps_straight; exact hJ 0#64 m1 ⟨(st.scratch.drop na).take (na + 1),
              list_drop_take_len hna2LeScr, Nat.zero_le _, rfl, hm1Shr⟩
          rintro ⟨dXs, hdL, hjLe, hdEq, hml⟩
          fbranch hlt hge
          · have hjLt : j.toNat < nqN := by rw [hnqSub] at hlt; exact hlt
            have hwsjLtNa : ws + j.toNat < na := Nat.add_lt_of_lt_sub' hjLt
            have hwsj := arf_shr_wsj_toNat hwsjLtNa hnaMax
            have hwsjS : ws + j.toNat < srcXs.length := hsrcL.symm ▸ hwsjLtNa
            have hjLtNa : j.toNat < na := Nat.lt_of_lt_of_le hjLt (Nat.sub_le na ws)
            have hjD : j.toNat < dXs.length := hdL ▸ Nat.lt_succ_of_lt hjLtNa
            have hj1N := arf_shr_add1_toNat hjLtNa hnaMax
            fsteps_straight; refine wp_ld (by
              rw [bv64_ptr_add_mul8_imm, hwsj]
              exact loadVal_array64 hwsjS (fperm% [ShrFrame] hml)) ?_; fsteps_straight
            obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := j.toNat)
              (v := srcXs[ws + j.toNat]'hwsjS) hjD (fperm% [ShrFrame] hml)
            rw [bv64_ptr_add_mul8_imm]; refine wp_st hok ?_; fsteps_straight
            exact hBack (j + 1#64) _ (hj1N ▸ nat_sub_dec hjLt)
              ⟨dXs.set j.toNat (srcXs[ws + j.toNat]'hwsjS), by simp [hdL],
                hj1N ▸ Nat.succ_le_of_lt hjLt,
                by rw [hj1N]; exact arf_shr_bs0_step hsrcL (Nat.le_of_eq hdL.symm) hjLt hdEq,
                fperm% [ShrFrame] hml'⟩
          have hjEq : j.toNat = nqN := Nat.le_antisymm hjLe (by rw [hnqSub] at hge; exact hge)
          have hmul64 : 64 * ws = shift.toNat := by
            have h := Nat.div_add_mod shift.toNat 64; rwa [hmod0, Nat.add_zero] at h
          fsteps_straight; refine hJIn j ml ⟨dXs, hdL, ?_, hml⟩
          rw [← hjEq, hdEq, hjEq, limbsVal_shr_bs0 hwsLtN (Nat.le_of_eq hsrcL.symm), hsrcVal,
            hmul64]
        have hmodNz : shift.toNat % 64 ≠ 0 := fun h0 =>
          hbsNz (BitVec.eq_of_toNat_eq (by rw [hbsN, h0]; rfl))
        let bs := shift.toNat % 64; have hbsPos : 1 ≤ bs := Nat.pos_of_ne_zero hmodNz
        have hbsLt : bs < 64 := Nat.mod_lt _ (d_true rfl)
        have hlshN : (64 - (shift &&& 63)).toNat = 64 - bs := by
          rw [BitVec.toNat_sub_of_le
            ((BitVec.le_def (y := (64 : BitVec 64))).mpr (hbsN ▸ Nat.le_of_lt hbsLt)), hbsN]; rfl
        have hJIn := hJ; rw [wp_let_sub64]; dsimp only [Arg.val]
        fwhile_vars (μ := fun j => nqN - j.toNat)
          (inv := fun j ml => ∃ dXs : List (BitVec 64), dXs.length = na + 1 ∧ j.toNat ≤ nqN ∧
            limbsVal (dXs.take j.toNat) * 2 ^ bs +
              (srcXs[ws]'(hsrcL.symm ▸ hwsLtN)).toNat % 2 ^ bs =
              limbsVal ((srcXs.drop ws).take j.toNat) + 2 ^ (64 * j.toNat) *
                (if h : ws + j.toNat < na then
                  (srcXs[ws + j.toNat]'(hsrcL.symm ▸ h)).toNat % 2 ^ bs else 0) ∧
            ShrFrame pool st srcXs dXs na R ml); rotate_left
        · fsteps_straight; exact hJ 0#64 m1 ⟨(st.scratch.drop na).take (na + 1),
            list_drop_take_len hna2LeScr, Nat.zero_le _, by
              simp only [BitVec.toNat_zero, List.take_zero, limbsVal_nil, Nat.zero_mul,
                Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
              have hws0 : ws < na := hwsLtN; simp only [hws0, ↓reduceDIte], hm1Shr⟩
        rintro ⟨dXs, hdL, hjLe, hdInv, hml⟩
        fbranch hlt hge
        · have hjLt : j.toNat < nqN := by rw [hnqSub] at hlt; exact hlt
          have hwsjLtNa : ws + j.toNat < na := Nat.add_lt_of_lt_sub' hjLt
          have hwsj := arf_shr_wsj_toNat hwsjLtNa hnaMax
          have hwsj1 : ((shift >>> (6 : Nat)) + j + 1).toNat = ws + j.toNat + 1 := by
            rw [bv64_add_tn (by
              rw [hwsj, show (1 : BitVec 64).toNat = 1 from rfl]
              exact Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hwsjLtNa hnaMax) 1)
                (d_true rfl)), hwsj]; rfl
          have hwsjS : ws + j.toNat < srcXs.length := hsrcL.symm ▸ hwsjLtNa
          have hjLtNa : j.toNat < na := Nat.lt_of_lt_of_le hjLt (Nat.sub_le na ws)
          have hjD : j.toNat < dXs.length := hdL ▸ Nat.lt_succ_of_lt hjLtNa
          fsteps_straight; refine wp_ld (by
            rw [bv64_ptr_add_mul8_imm, hwsj]
            exact loadVal_array64 hwsjS (fperm% [ShrFrame] hml)) ?_; fsteps_straight
          let hiWord : BitVec 64 :=
            if h : ws + j.toNat + 1 < na then srcXs[ws + j.toNat + 1]'(hsrcL ▸ h) else 0#64
          fjoin_vars (inv := fun hiV ml' => ml = ml' ∧ hiV = hiWord <<< ((64 - bs) % 64))
          rotate_left
          · fbranch hltN hgeN
            · have hlt1 : ws + j.toNat + 1 < na := by rw [hwsj1, hnaN] at hltN; exact hltN
              fsteps_straight; refine wp_ld (by
                rw [bv64_ptr_add_mul8_imm, hwsj1]
                exact loadVal_array64 (hsrcL ▸ hlt1) (fperm% [ShrFrame] hml)) ?_; fsteps_straight
              exact hJ _ ml ⟨rfl, by simp only [hiWord, hlt1, ↓reduceDIte]; rw [hlshN]⟩
            · fsteps_straight; exact hJ 0#64 ml ⟨rfl, by
                have hno : ¬ ws + j.toNat + 1 < na :=
                  Nat.not_lt.mpr (by rw [hwsj1, hnaN] at hgeN; exact hgeN)
                simp [hiWord, hno]⟩
          rintro ⟨rfl, rfl⟩
          let wOut := (srcXs[ws + j.toNat]'hwsjS >>> ((shift &&& 63).toNat % 64)) |||
            (hiWord <<< ((64 - bs) % 64))
          obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := j.toNat)
            (v := wOut) hjD (fperm% [ShrFrame] hml)
          fsteps_straight; rw [bv64_ptr_add_mul8_imm]; refine wp_st hok ?_; fsteps_straight
          have hj1N := arf_shr_add1_toNat hjLtNa hnaMax
          refine hBack (j + 1#64) _ (hj1N ▸ nat_sub_dec hjLt)
            ⟨dXs.set j.toNat wOut, by simp [hdL], hj1N ▸ Nat.succ_le_of_lt hjLt, ?_,
              fperm% [ShrFrame] hml'⟩
          have hstep := arf_shr_bs_pos_step_inv hsrcL (Nat.le_of_eq hdL.symm) hwsLtN hjLt
            hbsPos hbsLt hdInv
          dsimp only at hstep
          have hwEq : wOut = (srcXs[ws + j.toNat]'hwsjS >>> (bs % 64)) |||
              ((if h : ws + j.toNat + 1 < na then srcXs[ws + j.toNat + 1]'(hsrcL ▸ h) else 0#64) <<<
                ((64 - bs) % 64)) := by dsimp only [wOut, hiWord]; rw [hbsN]
          rw [← hwEq] at hstep; exact arf_shr_inv_cast hsrcL hwsLtN hj1N.symm hstep
        have hjEq : j.toNat = na - ws := Nat.le_antisymm hjLe (by rw [hnqSub] at hge; exact hge)
        fsteps_straight; refine hJIn j ml ⟨dXs, hdL, ?_, hml⟩
        rw [(Nat.div_add_mod shift.toNat 64).symm]
        exact arf_shr_bs_pos_finish hsrcL hwsLtN hbsPos hsrcVal
          (arf_shr_inv_cast hsrcL hwsLtN hjEq hdInv)
      rintro ⟨dstXs, hdstL, hdstV, hmOut⟩; fsteps_straight
      exact hJOut jOut (BitVec.ofNat 64 na - (shift >>> (6 : Nat))) mOut
        ⟨dstXs, hdstL, hnqSub ▸ Nat.sub_le na ws, by rw [hnqSub]; exact hdstV, hmOut⟩
    have hwsGeN : na ≤ shift.toNat / 64 := by rw [hwsN, hnaN] at hwsGe; exact hwsGe
    have hqZero : z.natAbs / 2 ^ shift.toNat = 0 := Nat.div_eq_of_lt <|
      Nat.lt_of_lt_of_le (by rw [← hsrcVal]; exact limbsVal_take_lt_pow srcXs na)
        (Nat.pow_le_pow_right (d_true rfl)
          (Nat.le_trans (Nat.mul_le_mul_left 64 hwsGeN) (Nat.mul_div_le shift.toNat 64)))
    fsteps_straight; exact hJ i 0#64 m1 ⟨(st.scratch.drop na).take (na + 1),
      list_drop_take_len hna2LeScr, Nat.zero_le _, by simp [hqZero], hm1Shr⟩
  rintro ⟨dstXs, hdstL, hnqLe, hdstVal, hm2⟩
  -- 5. `q_odd`, `inc_mag`, increment carry loop, and `bi_pack_limbs`
  fjoin_vars (inv := fun qOdd m3 => m2 = m3 ∧ (qOdd = 0#64 ∨ qOdd = 1#64) ∧
    (qOdd ≠ 0#64 ↔ (z.natAbs / 2 ^ shift.toNat) % 2 = 1)); rotate_left
  · fbranch hgt0 hle0
    · fsteps_straight; refine wp_ld (by
        simpa using loadVal_array64 (a := dstPtr) (xs := dstXs) (i := 0)
          (hdstL ▸ Nat.zero_lt_succ na) (fperm% [ShrFrame] hm2)) ?_; fsteps_straight
      exact hJ _ m2 ⟨rfl, bv64_and1_zero_or_one _,
        arf_shr_qodd_iff hgt0 (hdstL ▸ Nat.le_succ_of_le hnqLe) hdstVal⟩
    · have hq0 : z.natAbs / 2 ^ shift.toNat = 0 := by
        rw [← hdstVal, Nat.eq_zero_of_le_zero hle0]; rfl
      fsteps_straight; exact hJ 0#64 m2 ⟨rfl, Or.inl rfl, by simp [hq0]⟩
  rintro ⟨rfl, hqOdd01, hqOddIff⟩
  let hbB : Bool := decide (halfBit ≠ 0#64); let bhB : Bool := decide (bh2 ≠ 0#64)
  let remB : Bool := hbB || bhB
  let incB : Bool := if remB then
    if rnd = 1#64 then true else if rnd = 2#64 then decide (z < 0)
    else if rnd = 3#64 then decide (¬ z < 0)
    else if rnd = 4#64 then hbB && (bhB || decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1))
    else false else false
  have hremBEq : remB = decide (remNz ≠ 0#64) := by
    dsimp only [remB, hbB, bhB]; by_cases h : remNz ≠ 0#64
    · rcases hremIff.mp h with h1 | h1 <;> simp [h, h1]
    · have h1 := not_or.mp fun hx => h (hremIff.mpr hx); simp [h, h1]
  let incInv : BitVec 64 → Mem 64 → Prop := fun v ml => m2 = ml ∧ v = if incB then 1#64 else 0#64
  fjoin_vars (inv := incInv); rotate_left
  · fbranch hremNz hrem0
    · have hremBT : remB = true := by rw [hremBEq]; exact decide_eq_true hremNz
      have hJ0 := hJ; fjoin_vars (inv := incInv); rotate_left
      · fbranch hr1 hrNe1
        · change rnd = 1#64 at hr1; fsteps_straight
          exact hJ 1#64 m2 ⟨rfl, by simp [incB, hremBT, hr1]⟩
        change rnd ≠ 1#64 at hrNe1; have hJ1 := hJ; fjoin_vars (inv := incInv); rotate_left
        · fbranch hr2 hrNe2
          · change rnd = 2#64 at hr2; fsteps_straight
            exact hJ negBv m2 ⟨rfl, by
              rw [hnegEq]; by_cases hzn : z < 0 <;> simp [incB, hremBT, hr2, hzn]⟩
          change rnd ≠ 2#64 at hrNe2; have hJ2 := hJ; fjoin_vars (inv := incInv); rotate_left
          · fbranch hr3 hrNe3
            · change rnd = 3#64 at hr3
              have hnegEq' : BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1 =
                  if z < 0 then 1#64 else 0#64 := hnegEq
              fjoin_vars (inv := fun v ml =>
                m2 = ml ∧ v = if decide (¬ z < 0) then 1#64 else 0#64); rotate_left
              · fbranch hn0 hnNz
                · have hnn : ¬ z < 0 := by
                    rw [hnegEq'] at hn0; by_cases h : z < 0 <;> simp [h] at hn0 ⊢
                  fsteps_straight; exact hJ 1#64 m2 ⟨rfl, by simp [hnn]⟩
                · have hneg : z < 0 := by
                    rw [hnegEq'] at hnNz; by_cases h : z < 0 <;> simp [h] at hnNz ⊢
                  fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by simp [hneg]⟩
              rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ _ m2 ⟨rfl, by simp [incB, hremBT, hr3]⟩
            change rnd ≠ 3#64 at hrNe3; have hJ3 := hJ; fjoin_vars (inv := incInv); rotate_left
            · fbranch hr4 hrNe4
              · change rnd = 4#64 at hr4; have hJ4 := hJ; fjoin_vars (inv := incInv); rotate_left
                · fbranch hhbNz hhb0
                  · have hhbT : hbB = true := by simp [hbB, show halfBit ≠ 0#64 from hhbNz]
                    have hJ5 := hJ; fjoin_vars (inv := incInv); rotate_left
                    · fbranch hbhNz hbh0
                      · have hbhT : bhB = true := by simp [bhB, show bh2 ≠ 0#64 from hbhNz]
                        fsteps_straight
                        exact hJ 1#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbT, hbhT]⟩
                      fbranch hqoNz hqo0
                      · have hqoT : decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1) = true :=
                          decide_eq_true (hqOddIff.mp hqoNz)
                        fsteps_straight
                        exact hJ 1#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbT, hqoT]⟩
                      have hbhF : bhB = false := by simp [bhB, show bh2 = 0#64 from hbh0]
                      have hqoF : decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1) = false :=
                        decide_eq_false fun h1 => absurd hqo0 (hqOddIff.mpr h1)
                      fsteps_straight
                      exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbT, hbhF, hqoF]⟩
                    rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ5 _ m2 ⟨rfl, rfl⟩
                  · have hhbF : hbB = false := by simp [hbB, show halfBit = 0#64 from hhb0]
                    fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbF]⟩
                rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ4 _ m2 ⟨rfl, rfl⟩
              · change rnd ≠ 4#64 at hrNe4; fsteps_straight
                exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremBT, hrNe1, hrNe2, hrNe3, hrNe4]⟩
            rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ3 _ m2 ⟨rfl, rfl⟩
          rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ2 _ m2 ⟨rfl, rfl⟩
        rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ1 _ m2 ⟨rfl, rfl⟩
      rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ0 _ m2 ⟨rfl, rfl⟩
    · have hremF : remB = false := by rw [hremBEq, hrem0]; exact d_true rfl
      fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremF]⟩
  rintro ⟨rfl, hincEq⟩
  fjoin_vars (inv := fun _i nqF m5 => ∃ dstF : List (BitVec 64),
    dstF.length = na + 1 ∧ nqF.toNat ≤ na + 1 ∧
    limbsVal (dstF.take nqF.toNat) = z.natAbs / 2 ^ shift.toNat + (if incB then 1 else 0) ∧
    ShrFrame pool st srcXs dstF na R m5); rotate_left
  · fbranch hincNz hinc0
    · have hincT : incB = true := by
        cases hb : incB <;> simp [hb] at hincEq; · exact absurd hincEq hincNz
        · rfl
      have hJInc := hJ
      fwhile_vars (μ := fun i c => (nq.toNat - i.toNat) + c.toNat)
        (inv := fun i c ml => ∃ dXs : List (BitVec 64),
          dXs.length = na + 1 ∧ i.toNat ≤ nq.toNat ∧ (c = 0#64 ∨ c = 1#64) ∧
          dXs.drop i.toNat = dstXs.drop i.toNat ∧
          limbsVal (dXs.take i.toNat) + 2 ^ (64 * i.toNat) * c.toNat =
            limbsVal (dstXs.take i.toNat) + 1 ∧ ShrFrame pool st srcXs dXs na R ml); rotate_left
      · fsteps_straight
        exact hJ 0#64 1#64 m2 ⟨dstXs, hdstL, Nat.zero_le _, Or.inr rfl, rfl, by simp, hm2⟩
      rintro ⟨dXs, hdL, hiLe, hc01, hdDrop, hdInv, hml⟩
      refine wp_join0 (fun mExit => ml = mExit ∧ (i.toNat = nq.toNat ∨ c = 0#64)) ?_ ?_
      · intro _ mExit ⟨rfl, hexit⟩; dsimp only [Blocks.get_here]
        fjoin_vars (inv := fun nqOut mOut => ∃ dstF : List (BitVec 64),
          dstF.length = na + 1 ∧ nqOut.toNat ≤ na + 1 ∧
          limbsVal (dstF.take nqOut.toNat) = z.natAbs / 2 ^ shift.toNat + (if incB then 1 else 0) ∧
          ShrFrame pool st srcXs dstF na R mOut); rotate_left
        · fbranch hcNz hc0
          · have hiEq : i.toNat = nq.toNat := hexit.resolve_right hcNz
            have hc1 : c = 1#64 := hc01.resolve_left hcNz
            obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := nq.toNat)
              (v := 1#64) (hdL ▸ Nat.lt_succ_of_le hnqLe) (fperm% [ShrFrame] hml)
            fsteps_straight; rw [bv64_ptr_add_mul8_imm]; refine wp_st_imm hok ?_; fsteps_straight
            have hnq1 : (nq + 1#64).toNat = nq.toNat + 1 := bv64_add1_tn (Nat.lt_trans
              (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hnqLe hnaMax) 1) (d_true rfl))
            refine hJ (nq + 1#64) _ ⟨dXs.set nq.toNat 1#64, by simp [hdL],
              hnq1 ▸ Nat.add_le_add_right hnqLe 1, ?_, by unfold ShrFrame; fperm hml'⟩
            rw [hnq1, hincT]; simp only [↓reduceIte]
            exact arf_shr_inc_finish_carry (hdL ▸ Nat.add_le_add_right hnqLe 1) hdstVal
              (by rwa [hiEq, hc1] at hdInv)
          · fsteps_straight; refine hJ nq ml ⟨dXs, hdL, Nat.le_succ_of_le hnqLe, ?_, hml⟩
            rw [hincT]; simp only [↓reduceIte]
            exact arf_shr_inc_finish_nocarry hiLe (hdL ▸ Nat.le_succ_of_le hnqLe)
              (hdstL ▸ Nat.le_succ_of_le hnqLe) hdDrop hdstVal (by simpa [hc0] using hdInv)
        rintro ⟨dstF, hdstFL, hnqOLe, hdstFV, hmOut⟩
        fsteps_straight; exact hJInc i nqOut mOut ⟨dstF, hdstFL, hnqOLe, hdstFV, hmOut⟩
      intro Jex hJex
      fbranch hlt hge; rotate_left
      · fsteps_straight; exact hJex ml ⟨rfl, Or.inl (Nat.le_antisymm hiLe hge)⟩
      fbranch hcNz hc0; rotate_left; · fsteps_straight; exact hJex ml ⟨rfl, Or.inr hc0⟩
      have hiLt : i.toNat < nq.toNat := hlt
      have hiLtNa : i.toNat < na := Nat.lt_of_lt_of_le hiLt hnqLe
      have hiD : i.toNat < dXs.length := hdL ▸ Nat.lt_succ_of_lt hiLtNa
      have hc1 : c = 1#64 := hc01.resolve_left hcNz
      fsteps_straight; refine wp_ld (by
        rw [bv64_ptr_add_mul8_imm]; exact loadVal_array64 hiD (fperm% [ShrFrame] hml)) ?_
      fsteps_straight; let w : BitVec 64 := dXs[i.toNat]'hiD + 1
      obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := i.toNat) (v := w)
        hiD (fperm% [ShrFrame] hml)
      rw [bv64_ptr_add_mul8_imm]; refine wp_st hok ?_; fsteps_straight
      fjoin_vars (inv := fun c' ml' => storeMem ml i64
        (dstPtr + BitVec.ofNat 64 (8 * i.toNat)) w = ml' ∧
        c' = if w = 0#64 then 1#64 else 0#64); rotate_left
      · fbranch hw0 hwNz
        · fsteps_straight; exact hJ 1#64 _ ⟨rfl, by have hw0' : w = 0#64 := hw0; simp [hw0']⟩
        · fsteps_straight; exact hJ 0#64 _ ⟨rfl, by have hwNz' : w ≠ 0#64 := hwNz; simp [hwNz']⟩
      rintro ⟨rfl, rfl⟩; have hi1N := arf_shr_add1_toNat hiLtNa hnaMax
      obtain ⟨hdrop', hinv'⟩ := arf_shr_inc_step_inv hiLt (hdL ▸ Nat.le_succ_of_le hnqLe)
        (hdstL ▸ Nat.le_succ_of_le hnqLe) hdDrop (by rwa [hc1] at hdInv)
      fsteps_straight; exact hBack (i + 1#64) (if w = 0#64 then 1#64 else 0#64) _
        (by rw [hi1N, hc1]; by_cases hw : w = 0#64 <;> simp only [hw, ↓reduceIte]
            · exact Nat.add_lt_add_right (nat_sub_dec hiLt) 1
            · exact Nat.lt_of_le_of_lt (Nat.le_of_lt (nat_sub_dec hiLt)) (Nat.lt_succ_self _))
        ⟨dXs.set i.toNat w, by simp [hdL], hi1N ▸ Nat.succ_le_of_lt hiLt, ite_bv01 _,
          by rw [hi1N]; exact hdrop', by rw [hi1N]; exact hinv', fperm% [ShrFrame] hml'⟩
    · have hincF : incB = false := by
        cases hb : incB <;> simp [hb] at hincEq; · rfl
        · rw [hinc0] at hincEq; exact absurd hincEq (d_true rfl)
      fsteps_straight; exact hJ _j nq m2
        ⟨dstXs, hdstL, Nat.le_succ_of_le hnqLe, by simp [hincF, hdstVal], hm2⟩
  rintro ⟨dstF, hdstFL, hnqFLe, hdstFVal, hm5⟩
  exact arf_shr_pack_tail hPack hwf hzNe hshPos hnaMax hscrFits hfreeOk
    hsrcL hdstFL hnqFLe hnegEq (by simp [hbB, hhalfIff])
    (by simp [bhB, hbh2Iff]) rfl hremBEq rfl hdstFVal hm5 hQ

/-! ## 4. `arf_zero`, `arf_one`, `arf_pos_inf`, `arf_neg_inf`, `arf_nan` -/

theorem arf_zero_wp (Γ : Env) :
    ∀ xs m Q X, arfZeroSpec xs m Q X → Func.wp Γ arf_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_zero, arf_zero_body]
  obtain ⟨h0, h1, h2, hm', _⟩ := arfSlot_store_triple (arfWord_wf_zero st) hm
  fsteps_straight; refine wp_st_imm h0 ?_; fsteps_straight; refine wp_st_imm h1 ?_
  fsteps_straight; refine wp_st_imm h2 ?_; fsteps_straight; exact hQ _ hm'

theorem arf_one_wp (Γ : Env) :
    ∀ xs m Q X, arfOneSpec xs m Q X → Func.wp Γ arf_one.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_one, arf_one_body]
  obtain ⟨h0, h1, h2, hm', _⟩ := arfSlot_store_triple (arfWord_wf_one st) hm
  fsteps_straight; refine wp_st_imm h0 ?_; fsteps_straight; refine wp_st_imm h1 ?_
  fsteps_straight; refine wp_st_imm h2 ?_; fsteps_straight; exact hQ _ hm'

theorem arf_pos_inf_wp (Γ : Env) :
    ∀ xs m Q X, arfPosInfSpec xs m Q X → Func.wp Γ arf_pos_inf.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_pos_inf, arf_pos_inf_body]
  obtain ⟨h0, h1, h2, hm', _⟩ := arfSlot_store_triple (arfWord_wf_posInf st) hm
  fsteps_straight; refine wp_st_imm h0 ?_; fsteps_straight; refine wp_st_imm h1 ?_
  fsteps_straight; refine wp_st_imm h2 ?_; fsteps_straight; exact hQ _ hm'

theorem arf_neg_inf_wp (Γ : Env) :
    ∀ xs m Q X, arfNegInfSpec xs m Q X → Func.wp Γ arf_neg_inf.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_neg_inf, arf_neg_inf_body]
  obtain ⟨h0, h1, h2, hm', _⟩ := arfSlot_store_triple (arfWord_wf_negInf st) hm
  fsteps_straight; refine wp_st_imm h0 ?_; fsteps_straight; refine wp_st_imm h1 ?_
  fsteps_straight; refine wp_st_imm h2 ?_; fsteps_straight; exact hQ _ hm'

theorem arf_nan_wp (Γ : Env) :
    ∀ xs m Q X, arfNanSpec xs m Q X → Func.wp Γ arf_nan.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_nan, arf_nan_body]
  obtain ⟨h0, h1, h2, hm', _⟩ := arfSlot_store_triple (arfWord_wf_nan st) hm
  fsteps_straight; refine wp_st_imm h0 ?_; fsteps_straight; refine wp_st_imm h1 ?_
  fsteps_straight; refine wp_st_imm h2 ?_; fsteps_straight; exact hQ _ hm'

/-! ## 5. `arf_is_zero`, `arf_is_finite`, `arf_is_nan`, `arf_sgn`, `arf_set` -/

theorem arf_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, arfIsZeroSpec xs m Q X → Func.wp Γ arf_is_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_is_zero, arf_is_zero_body]
  obtain ⟨mant, exp, spec, hwfX, hld0, _, hld2, hdrop⟩ := arfAt_load_triple hm; clear hdrop
  have hiff := arfWord_wf_finite_zero_iff hwfX
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = if vx = .finite 0 then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs0 hsNz
    · fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
      fbranch hm1 hmNe1
      · have hv0 : vx = .finite 0 := hiff.mp ⟨hs0, hm1⟩; exact hJ 1#64 m ⟨rfl, by simp [hv0]⟩
      · have hvNe0 : vx ≠ .finite 0 := fun h => hmNe1 (hiff.mpr h).2
        exact hJ 0#64 m ⟨rfl, by simp [hvNe0]⟩
    · have hvNe0 : vx ≠ .finite 0 := fun h => hsNz (hiff.mpr h).1
      exact hJ 0#64 m ⟨rfl, by simp [hvNe0]⟩

private def arfIsFinWord : ArfVal → BitVec 64
  | .finite _ => 1#64
  | _ => 0#64

theorem arf_is_finite_wp (Γ : Env) :
    ∀ xs m Q X, arfIsFiniteSpec xs m Q X → Func.wp Γ arf_is_finite.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_is_finite, arf_is_finite_body]
  obtain ⟨mant, exp, spec, hwfX, _, _, hld2, hdrop⟩ := arfAt_load_triple hm; clear hdrop
  have hiff := arfWord_wf_finite_iff hwfX
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = arfIsFinWord vx)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; cases vx <;> exact hQ
  · fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs0 hsNz
    · obtain ⟨q, rfl⟩ := hiff.mp hs0; exact hJ 1#64 m ⟨rfl, rfl⟩
    · cases vx with
      | finite q => exact absurd (hiff.mpr ⟨q, rfl⟩) hsNz
      | posInf => exact hJ 0#64 m ⟨rfl, rfl⟩
      | negInf => exact hJ 0#64 m ⟨rfl, rfl⟩
      | nan => exact hJ 0#64 m ⟨rfl, rfl⟩

theorem arf_is_nan_wp (Γ : Env) :
    ∀ xs m Q X, arfIsNanSpec xs m Q X → Func.wp Γ arf_is_nan.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_is_nan, arf_is_nan_body]
  obtain ⟨mant, exp, spec, hwfX, _, _, hld2, hdrop⟩ := arfAt_load_triple hm; clear hdrop
  have hiff := arfWord_wf_nan_iff hwfX
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = if vx = .nan then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs3 hsNe3
    · have hnan := hiff.mp hs3; exact hJ 1#64 m ⟨rfl, by simp [hnan]⟩
    · have hnnan : vx ≠ .nan := fun h => hsNe3 (hiff.mpr h); exact hJ 0#64 m ⟨rfl, by simp [hnnan]⟩

theorem arf_sgn_wp (Γ : Env) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec) :
    ∀ xs m Q X, arfSgnSpec xs m Q X → Func.wp Γ arf_sgn.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_sgn, arf_sgn_body]
  obtain ⟨mant, exp, spec, hwfX, hld0, _, hld2, hdrop⟩ :=
    arfAt_load_triple (fperm% hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ R)) m)
  clear hdrop; fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight; fbranch hs1 hsNe1
  · cases vx with
    | posInf => fsteps_straight; exact hQ
    | _ => exact absurd (hs1.symm.trans hwfX.1) (by decide)
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hs2 hsNe2
  · cases vx with
    | negInf => fsteps_straight; exact hQ
    | _ => exact absurd (hs2.symm.trans hwfX.1) (by decide)
  refine wp_join0_same (vx = .nan ∨ vx = .finite 0) ?_ ?_
  · intro _ h0; dsimp only [Blocks.get_here]; fsteps_straight
    rcases h0 with rfl | rfl <;> simpa [arfSgnVal] using hQ
  · intro J0 hJ0; fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs3 hsNe3
    · fsteps_straight; exact hJ0 (Or.inl ((arfWord_wf_nan_iff hwfX).mp hs3))
    fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    fbranch hm1 hmNe1
    · cases vx with
      | finite q =>
        have h0 := (arfWord_wf_finite_zero_iff hwfX).mp ⟨hwfX.1, hm1⟩
        fsteps_straight; exact hJ0 (Or.inr h0)
      | posInf => exact absurd hwfX.1 hsNe1
      | negInf => exact absurd hwfX.1 hsNe2
      | nan => exact absurd hwfX.1 hsNe3
    cases vx with
    | posInf => exact absurd hwfX.1 hsNe1
    | negInf => exact absurd hwfX.1 hsNe2
    | nan => exact absurd hwfX.1 hsNe3
    | finite q =>
      obtain ⟨_, z, hden, _, _, _, rfl⟩ := hwfX
      have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
      fjoin_vars (inv := fun rc32 m1 =>
        m = m1 ∧ BitVec.signExtend 64 rc32 =
          BitVec.ofInt 64 (arfSgnVal (.finite (dyadicVal z exp.toInt))))
      · rintro ⟨rfl, hrc⟩; fsteps_straight; rw [hrc]; exact hQ
      · fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, z, ArfAt st x (.finite (dyadicVal z exp.toInt)) ⋆ R, hwf, hden,
          fperm% hm, ?_⟩
        dsimp only; fbranch hneg hpos
        · have hzLt : z < 0 := by
            by_cases h : z < 0
            · exact h
            · simp [h] at hneg
          have hqLt : dyadicVal z exp.toInt < 0 := (dyadicVal_lt_zero_iff z exp.toInt).mpr hzLt
          fsteps_straight; refine hJ (-(1 : BitVec 32)) m ⟨rfl, ?_⟩
          simp only [arfSgnVal, hqLt, ↓reduceIte]; decide
        · have hzGt : 0 < z := int_pos_of_ne_not_lt hzNe fun h => by simp [h] at hpos
          have hqGt : 0 < dyadicVal z exp.toInt := (dyadicVal_gt_zero_iff z exp.toInt).mpr hzGt
          have hqNlt : ¬ dyadicVal z exp.toInt < 0 := Rat.not_lt.mpr (Rat.le_of_lt hqGt)
          fsteps_straight; refine hJ (1 : BitVec 32) m ⟨rfl, ?_⟩
          simp only [arfSgnVal, hqNlt, hqGt, ↓reduceIte]; exact d_true rfl

theorem arf_set_wp (Γ : Env) :
    ∀ xs m Q X, arfSetSpec xs m Q X → Func.wp Γ arf_set.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩; dsimp only [Func.wp, arf_set, arf_set_body]
  obtain ⟨xm, xe, xs', hwfX, hmX⟩ := arfAt_unpack (fperm% hm : (ArfAt st x vx ⋆ _) m)
  obtain ⟨w0, w1, w2, hm0⟩ := arfSlot_unpack (fperm% hmX : (ArfSlot res ⋆ _) m)
  have hld0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hm0)
  obtain ⟨hok0, hm1⟩ := store_cell64 xm (fperm% hm0 : (cell64 res w0 ⋆ _) m)
  have hld1 : loadVal _ i64 (x + 8#64) = some xe := loadVal_cell64 (fperm% hm1)
  obtain ⟨hok1, hm2⟩ := store_cell64 xe (fperm% hm1 : (cell64 (res + 8#64) w1 ⋆ _) _)
  have hld2 : loadVal _ i64 (x + 16#64) = some xs' := loadVal_cell64 (fperm% hm2)
  obtain ⟨hok2, hm3⟩ := store_cell64 xs' (fperm% hm2 : (cell64 (res + 16#64) w2 ⋆ _) _)
  have hmRes := arfAt_pack hwfX
    (fperm% hm3 : (cell64 res xm ⋆ cell64 (res + 8#64) xe ⋆ cell64 (res + 16#64) xs' ⋆ _) _)
  have hmFin := arfAt_pack hwfX
    (fperm% hmRes : (cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xs' ⋆ _) _)
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; refine wp_st hok0 ?_
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; refine wp_st hok1 ?_
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight; refine wp_st hok2 ?_
  fsteps_straight; exact hQ _ (fperm% hmFin)

/-! ## 6. `arf_neg`, `arf_abs`, `arf_set_si`, `arf_set_fmpz`, `arf_set_fmpz_2exp` -/

private theorem arfAt_limbsLe_nonfinite {st : PoolState} {res : BitVec 64} {v : ArfVal}
    {P : Mem 64 → Prop} {m : Mem 64} {b : Nat} (hv : v = .posInf ∨ v = .negInf ∨ v = .nan)
    (hm : (ArfAt st res v ⋆ P) m) : ArfLimbsLe st m res b := by
  obtain ⟨_, _, _, hw0, hld, _, _, _⟩ := arfAt_load_triple hm
  rcases hv with rfl | rfl | rfl <;> (obtain ⟨_, rfl, _⟩ := hw0; exact arfLimbsLe_of_one hld)

private theorem arfAt_limbsLe_zero {st : PoolState} {res : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {b : Nat}
    (hm : (ArfAt st res (.finite 0) ⋆ P) m) : ArfLimbsLe st m res b := by
  obtain ⟨_, _, _, hw0, hld, _, _, _⟩ := arfAt_load_triple hm
  obtain ⟨_, z0, hdz0, _, _, _, hq0⟩ := hw0
  have hz00 : z0 = 0 := (dyadicVal_eq_zero_iff z0 _).mp hq0.symm
  exact arfLimbsLe_of_denotes hld hdz0 (by rw [hz00, biLimbs_zero]; exact Nat.zero_le b)

theorem arf_neg_wp (Γ : Env)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegSpec) :
    ∀ xs m Q X, arfNegSpec xs m Q X → Func.wp Γ arf_neg.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, bx, R, hwf, hbx, hfree, hm, hQ⟩
  dsimp only [Func.wp, arf_neg, arf_neg_body]
  obtain ⟨mant, exp, spec, hwfX, hld0, hld1, hld2, hdrop⟩ :=
    arfAt_load_triple (fperm% hm :
      (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ ArfSlot res ⋆ R)) m)
  clear hdrop; fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight; fbranch hs1 hsNe1
  · cases vx with
    | posInf =>
      dsimp only [ArfVal.neg] at hQ
      refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfAt st x .posInf ⋆ R, hwf, fperm% hm,
        fun m' hm' => ?_⟩
      dsimp only; fsteps_straight
      exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st) (nat_le_add_add1 _ _)).1 rfl
        (arfAt_limbsLe_nonfinite (Or.inr (Or.inl rfl)) hm') (fperm% hm')
    | _ => exact absurd (hs1.symm.trans hwfX.1) (d_true rfl)
  fbranch hs2 hsNe2
  · cases vx with
    | negInf =>
      dsimp only [ArfVal.neg] at hQ
      refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfAt st x .negInf ⋆ R, hwf, fperm% hm,
        fun m' hm' => ?_⟩
      dsimp only; fsteps_straight
      exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st) (nat_le_add_add1 _ _)).1 rfl
        (arfAt_limbsLe_nonfinite (Or.inl rfl) hm') (fperm% hm')
    | _ => exact absurd (hs2.symm.trans hwfX.1) (d_true rfl)
  fbranch hs3 hsNe3
  · cases vx with
    | nan =>
      dsimp only [ArfVal.neg] at hQ
      refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfAt st x .nan ⋆ R, hwf, fperm% hm,
        fun m' hm' => ?_⟩
      dsimp only; fsteps_straight
      exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st) (nat_le_add_add1 _ _)).1 rfl
        (arfAt_limbsLe_nonfinite (Or.inr (Or.inr rfl)) hm') (fperm% hm')
    | _ => exact absurd (hs3.symm.trans hwfX.1) (d_true rfl)
  cases vx with
  | posInf => exact absurd hwfX.1 hsNe1
  | negInf => exact absurd hwfX.1 hsNe2
  | nan => exact absurd hwfX.1 hsNe3
  | finite q =>
    obtain ⟨_, z, hden, hz0, helo, hehi, rfl⟩ := hwfX
    fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    fbranch hm1 hmNe1
    · have hzEq0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
      have hneg0 : ArfVal.neg (.finite (dyadicVal z exp.toInt)) = .finite 0 := by
        rw [hzEq0, dyadicVal_zero_mant]; rfl
      rw [hneg0] at hQ; refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfAt st x (.finite (dyadicVal z exp.toInt)) ⋆ R, hwf,
        fperm% hm, fun m' hm' => ?_⟩
      dsimp only; fsteps_straight
      exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st) (nat_le_add_add1 _ _)).1 rfl
        (arfAt_limbsLe_zero hm') (fperm% hm')
    · have hblz : biLimbs z ≤ bx := arfLimbsLe_extract hbx hld0 hden
      obtain ⟨xm, xe, xs', hwfX0, hmX⟩ := arfAt_unpack
        (fperm% hm : (ArfAt st x (.finite (dyadicVal z exp.toInt)) ⋆
          (BiPool.At pool st ⋆ ArfSlot res ⋆ R)) m)
      have hxmEq : xm = mant :=
        Option.some.inj ((loadVal_cell64 (a := x) (fperm% hmX)).symm.trans hld0)
      subst xm
      have hxeEq : xe = exp :=
        Option.some.inj ((loadVal_cell64 (a := x + 8#64) (fperm% hmX)).symm.trans hld1)
      subst xe; fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, ArfSlot res ⋆ cell64 x mant ⋆ cell64 (x + 8#64) exp ⋆
          cell64 (x + 16#64) xs' ⋆ R,
        hwf, hden, Nat.le_trans (Nat.add_le_add_right hblz 1) hfree, fperm% hmX,
        fun nm st' m1 hwf' hExt' hlen' hnmNz hdenNeg hm1 => ?_⟩
      dsimp only; fbranch hoom _h
      · exact absurd hoom hnmNz
      have hwfNeg : ArfWord.Wf st' nm exp 0#64 (.finite (-dyadicVal z exp.toInt)) :=
        ⟨rfl, -z, hdenNeg, fun h => hz0 (int_neg_eq_zero_iff h), helo, hehi,
          (dyadicVal_neg z exp.toInt).symm⟩
      obtain ⟨w0, w1, w2, hm1u⟩ := arfSlot_unpack (fperm% hm1 : (ArfSlot res ⋆ _) m1)
      obtain ⟨hok0, hm2⟩ := store_cell64 nm (fperm% hm1u : (cell64 res w0 ⋆ _) m1)
      have hldE1 : loadVal _ i64 (x + 8#64) = some exp := loadVal_cell64 (fperm% hm2)
      obtain ⟨hok1, hm3⟩ := store_cell64 exp (fperm% hm2 : (cell64 (res + 8#64) w1 ⋆ _) _)
      obtain ⟨hok2, hm4⟩ := store_cell64 0#64 (fperm% hm3 : (cell64 (res + 16#64) w2 ⋆ _) _)
      have hldRes : loadVal _ i64 res = some nm := loadVal_cell64 (fperm% hm4)
      have hmRes := arfAt_pack hwfNeg
        (fperm% hm4 : (cell64 res nm ⋆ cell64 (res + 8#64) exp ⋆ cell64 (res + 16#64) 0#64 ⋆ _) _)
      have hmFin := arfAt_pack (ArfWord.Wf.mono hExt' hwfX0)
        (fperm% hmRes : (cell64 x mant ⋆ cell64 (x + 8#64) exp ⋆ cell64 (x + 16#64) xs' ⋆ _) _)
      dsimp only [ArfVal.neg] at hQ; fsteps_straight; refine wp_st hok0 ?_
      fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; refine wp_st hok1 ?_
      fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
      refine (hQ 1#64 st' _ (Or.inr rfl) hwf' hExt'
        (Nat.le_trans hlen' (Nat.add_le_add_right (Nat.add_le_add_left hblz _) 1))).1 rfl ?_
        (fperm% hmFin)
      exact arfLimbsLe_of_denotes hldRes hdenNeg (by rw [biLimbs_neg]; exact hblz)

theorem arf_abs_wp (Γ : Env)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegSpec) :
    ∀ xs m Q X, arfAbsSpec xs m Q X → Func.wp Γ arf_abs.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, bx, R, hwf, hbx, hfree, hm, hQ⟩
  dsimp only [Func.wp, arf_abs, arf_abs_body]
  obtain ⟨mant, exp, spec, hwfX, hld0, hld1, hld2, hdrop⟩ :=
    arfAt_load_triple (fperm% hm :
      (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ ArfSlot res ⋆ R)) m)
  clear hdrop; fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  refine wp_join0_same (vx = .posInf ∨ vx = .negInf) ?_ ?_
  · intro _ hinf; dsimp only [Blocks.get_here]
    have habs : ArfVal.abs vx = .posInf := (by rcases hinf with rfl | rfl <;> rfl)
    rw [habs] at hQ
    refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
    refine ⟨st, BiPool.At pool st ⋆ ArfAt st x vx ⋆ R, hwf, fperm% hm,
      fun m' hm' => ?_⟩
    dsimp only; fsteps_straight
    exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st) (nat_le_add_add1 _ _)).1 rfl
      (arfAt_limbsLe_nonfinite (Or.inl rfl) hm') (fperm% hm')
  · intro Jinf hJinf
    fbranch hs1 hsNe1
    · cases vx with
      | posInf => fsteps_straight; exact hJinf (Or.inl rfl)
      | _ => exact absurd (hs1.symm.trans hwfX.1) (d_true rfl)
    fbranch hs2 hsNe2
    · cases vx with
      | negInf => fsteps_straight; exact hJinf (Or.inr rfl)
      | _ => exact absurd (hs2.symm.trans hwfX.1) (d_true rfl)
    fbranch hs3 hsNe3
    · cases vx with
      | nan =>
        dsimp only [ArfVal.abs] at hQ
        refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
        refine ⟨st, BiPool.At pool st ⋆ ArfAt st x .nan ⋆ R, hwf, fperm% hm,
          fun m' hm' => ?_⟩
        dsimp only; fsteps_straight
        exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)
          (nat_le_add_add1 _ _)).1 rfl (arfAt_limbsLe_nonfinite (Or.inr (Or.inr rfl)) hm')
          (fperm% hm')
      | _ => exact absurd (hs3.symm.trans hwfX.1) (d_true rfl)
    cases vx with
    | posInf => exact absurd hwfX.1 hsNe1
    | negInf => exact absurd hwfX.1 hsNe2
    | nan => exact absurd hwfX.1 hsNe3
    | finite q =>
      obtain ⟨_, z, hden, hz0, helo, hehi, rfl⟩ := hwfX
      fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
      fbranch hm1 hmNe1
      · have hzEq0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
        have habs0 : ArfVal.abs (.finite (dyadicVal z exp.toInt)) = .finite 0 := by
          rw [hzEq0, dyadicVal_zero_mant]; rfl
        rw [habs0] at hQ; refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st, BiPool.At pool st ⋆ ArfAt st x (.finite (dyadicVal z exp.toInt)) ⋆ R, hwf,
          fperm% hm, fun m' hm' => ?_⟩
        dsimp only; fsteps_straight
        exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)
          (nat_le_add_add1 _ _)).1 rfl (arfAt_limbsLe_zero hm') (fperm% hm')
      · have hblz : biLimbs z ≤ bx := arfLimbsLe_extract hbx hld0 hden
        obtain ⟨xm, xe, xs', hwfX0, hmX⟩ := arfAt_unpack
          (fperm% hm : (ArfAt st x (.finite (dyadicVal z exp.toInt)) ⋆
            (BiPool.At pool st ⋆ ArfSlot res ⋆ R)) m)
        have hxmEq : xm = mant :=
          Option.some.inj ((loadVal_cell64 (a := x) (fperm% hmX)).symm.trans hld0)
        subst xm
        have hxeEq : xe = exp :=
          Option.some.inj ((loadVal_cell64 (a := x + 8#64) (fperm% hmX)).symm.trans hld1)
        subst xe
        refine wp_join0 (fun m1 =>
          ∃ (st' : PoolState) (rm w1 w2 : BitVec 64),
            st'.Wf ∧ st.Extends st' ∧ st'.len ≤ st.len + bx + 1 ∧
            BigInt.Denotes st' rm (z.natAbs : Int) ∧
            (BiPool.At pool st' ⋆ cell64 res rm ⋆ cell64 (res + 8#64) w1 ⋆
              cell64 (res + 16#64) w2 ⋆ cell64 x mant ⋆ cell64 (x + 8#64) exp ⋆
              cell64 (x + 16#64) xs' ⋆ R) m1) ?_ ?_
        · intro _ m1 ⟨st', rm, w1, w2, hwf', hExt', hlen', hdenAbs, hm1⟩
          dsimp only [Blocks.get_here]
          have hldE1 : loadVal m1 i64 (x + 8#64) = some exp := loadVal_cell64 (fperm% hm1)
          obtain ⟨hok1, hm2⟩ := store_cell64 exp (fperm% hm1 : (cell64 (res + 8#64) w1 ⋆ _) m1)
          obtain ⟨hok2, hm3⟩ := store_cell64 0#64 (fperm% hm2 : (cell64 (res + 16#64) w2 ⋆ _) _)
          have hldRes : loadVal _ i64 res = some rm := loadVal_cell64 (fperm% hm3)
          have hwfAbs : ArfWord.Wf st' rm exp 0#64
              (ArfVal.abs (.finite (dyadicVal z exp.toInt))) :=
            ⟨rfl, (z.natAbs : Int), hdenAbs,
              fun h => hz0 (Int.natAbs_eq_zero.mp (Int.ofNat.inj h)),
              helo, hehi, dyadicVal_abs z exp.toInt⟩
          have hmRes := arfAt_pack hwfAbs
            (fperm% hm3 :
              (cell64 res rm ⋆ cell64 (res + 8#64) exp ⋆ cell64 (res + 16#64) 0#64 ⋆ _) _)
          have hmFin := arfAt_pack (ArfWord.Wf.mono hExt' hwfX0)
            (fperm% hmRes :
              (cell64 x mant ⋆ cell64 (x + 8#64) exp ⋆ cell64 (x + 16#64) xs' ⋆ _) _)
          fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; refine wp_st hok1 ?_
          fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
          refine (hQ 1#64 st' _ (Or.inr rfl) hwf' hExt' hlen').1 rfl ?_ (fperm% hmFin)
          exact arfLimbsLe_of_denotes hldRes hdenAbs (by unfold biLimbs at hblz ⊢; simpa using hblz)
        · intro Jm hJm; fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨st, z, ArfSlot res ⋆ cell64 x mant ⋆ cell64 (x + 8#64) exp ⋆
              cell64 (x + 16#64) xs' ⋆ R, hwf, hden, fperm% hmX, ?_⟩
          dsimp only; fbranch hneg hnn
          · have hzLt : z < 0 := Decidable.byContradiction fun h => by simp [h] at hneg
            fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
            refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨st, z, ArfSlot res ⋆ cell64 x mant ⋆ cell64 (x + 8#64) exp ⋆
                cell64 (x + 16#64) xs' ⋆ R,
              hwf, hden, Nat.le_trans (Nat.add_le_add_right hblz 1) hfree, fperm% hmX,
              fun nm st' m1 hwf' hExt' hlen' hnmNz hdenNeg hm1 => ?_⟩
            dsimp only; fbranch hoom _h; · exact absurd hoom hnmNz
            obtain ⟨w0, w1, w2, hflat⟩ := arfSlot_unpack (fperm% hm1 : (ArfSlot res ⋆ _) m1)
            obtain ⟨hok0, hm2⟩ := store_cell64 nm (fperm% hflat : (cell64 res w0 ⋆ _) m1)
            fsteps_straight; refine wp_st hok0 ?_; fsteps_straight
            exact hJm _ ⟨st', nm, w1, w2, hwf', hExt',
              Nat.le_trans hlen' (Nat.add_le_add_right (Nat.add_le_add_left hblz _) 1),
              by rw [int_natAbs_eq_of_neg hzLt]; exact hdenNeg, fperm% hm2⟩
          · have hzNn : 0 ≤ z := Int.not_lt.mp fun h => by simp [h] at hnn
            obtain ⟨w0, w1, w2, hflat⟩ := arfSlot_unpack (fperm% hmX : (ArfSlot res ⋆ _) m)
            obtain ⟨hok0, hm2⟩ := store_cell64 mant (fperm% hflat : (cell64 res w0 ⋆ _) m)
            fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; refine wp_st hok0 ?_
            fsteps_straight; exact hJm _ ⟨st, mant, w1, w2, hwf, PoolState.Extends.refl st,
              nat_le_add_add1 _ _, by rw [Int.natAbs_of_nonneg hzNn]; exact hden, fperm% hm2⟩

theorem arf_set_si_wp (Γ : Env)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64Spec) :
    ∀ xs m Q X, arfSetSiSpec xs m Q X → Func.wp Γ arf_set_si.body xs m Q X := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  dsimp only [Func.wp, arf_set_si, arf_set_si_body]
  fbranch hv0 hvNz
  · have hvI0 : v.toInt = 0 := (by rw [hv0]; exact d_true rfl); rw [hvI0] at hQ
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, BiPool.At pool st ⋆ R, hwf, fperm% hm, fun m' hm' => ?_⟩
    dsimp only; fsteps_straight
    exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st) (Nat.le_add_right _ _)).1 rfl
      (arfAt_limbsLe_zero hm') (fperm% hm')
  · refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArfSlot res ⋆ R, hwf, hfree, fperm% hm,
      fun h st' m1 hwf' hExt' hlen' hhNz hden hm1 => ?_⟩
    dsimp only; fbranch hoom _h
    · exact absurd hoom hhNz
    have hwfV : ArfWord.Wf st' h 0#64 0#64 (.finite (v.toInt : Rat)) :=
      ⟨rfl, v.toInt, hden, fun _ => rfl,
        by rw [bv64_zero_toInt]; exact d_true rfl,
        by rw [bv64_zero_toInt]; exact d_true rfl,
        by rw [bv64_zero_toInt, dyadicVal_zero_exp]⟩
    obtain ⟨hok0, hok1, hok2, hm2, hldRes⟩ := arfSlot_store_triple hwfV
      (fperm% hm1 : (ArfSlot res ⋆ (BiPool.At pool st' ⋆ R)) m1)
    fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_
    fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
    refine (hQ 1#64 st' _ (Or.inr rfl) hwf' hExt' hlen').1 rfl ?_ (fperm% hm2)
    exact arfLimbsLe_of_denotes hldRes hden (biLimbs_of_toInt v)

theorem arf_set_fmpz_wp (Γ : Env) (hZero : Γ.Has "arf_zero" arfZeroSpec) :
    ∀ xs m Q X, arfSetFmpzSpec xs m Q X → Func.wp Γ arf_set_fmpz.body xs m Q X := by
  rintro ⟨res, zH, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_set_fmpz, arf_set_fmpz_body]
  fbranch hoom _h
  · exact absurd hoom (BigInt.Denotes.ne_zero hden)
  fbranch hz1 hzNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hz1; rw [hz0] at hQ
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, R, hwf, hm, fun m' hm' => ?_⟩
    dsimp only; fsteps_straight; exact hQ m' (arfAt_limbsLe_zero hm') hm'
  · have hwfZ : ArfWord.Wf st zH 0#64 0#64 (.finite (z : Rat)) :=
      ⟨rfl, z, hden, fun _ => rfl,
        by rw [bv64_zero_toInt]; exact d_true rfl,
        by rw [bv64_zero_toInt]; exact d_true rfl,
        by rw [bv64_zero_toInt, dyadicVal_zero_exp]⟩
    obtain ⟨hok0, hok1, hok2, hm', hldRes⟩ := arfSlot_store_triple hwfZ hm
    fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_
    fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
    exact hQ _ (arfLimbsLe_of_denotes hldRes hden (Nat.le_refl _)) hm'

theorem arf_set_fmpz_2exp_wp (Γ : Env)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec) :
    ∀ xs m Q X, arfSetFmpz2ExpSpec xs m Q X → Func.wp Γ arf_set_fmpz_2exp.body xs m Q X := by
  rintro ⟨pool, res, zH, e, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_set_fmpz_2exp, arf_set_fmpz_2exp_body]
  fbranch hoom _h
  · exact absurd hoom (BigInt.Denotes.ne_zero hden)
  fbranch hz1 hzNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hz1; fcall! hZero; fsteps_straight
    refine (hQ 1#64 st (.finite 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun q hq _ => by cases hq; rw [hz0, dyadicVal_zero_mant]) (by fperm)
  · have hzNe : z ≠ 0 := fun h0 => hzNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
    fbranch hgt hle
    · refine wp_join0 (fun m1 => ∃ vr : ArfVal, (vr = .negInf ∨ vr = .posInf) ∧
          (BiPool.At pool st ⋆ ArfAt st res vr ⋆ R) m1) ?_ ?_
      · intro _ m1 ⟨vr, hvr, hm1⟩; dsimp only [Blocks.get_here]; fsteps_straight
        refine (hQ 1#64 st vr m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ hq => by rcases hvr with rfl | rfl <;> cases hq) hm1
      · intro Ji hJi
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, z, ArfSlot res ⋆ R, hwf, hden, fperm% hm, ?_⟩
        dsimp only; fbranch hneg _h
        · fcall! hNegInf; fsteps_straight; exact hJi _ ⟨.negInf, Or.inl rfl, by fperm⟩
        · fcall! hPosInf; fsteps_straight; exact hJi _ ⟨.posInf, Or.inr rfl, by fperm⟩
    · have heHi : e.toInt ≤ arfExpBound := by unfold arfExpBound; exact hle
      fbranch hlt hge
      · have heLt : e.toInt < -arfExpBound := by rwa [bv64_neg_arfExpBound_toInt] at hlt
        fcall! hZero; fsteps_straight
        exact (hQ 1#64 st (.finite 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fun _ _ hb => absurd hb.1 (Int.not_le.mpr heLt)) (by fperm)
      · have heLo : -arfExpBound ≤ e.toInt := by rwa [bv64_neg_arfExpBound_toInt] at hge
        have hwfE : ArfWord.Wf st zH e 0#64 (.finite (dyadicVal z e.toInt)) :=
          ⟨rfl, z, hden, fun h => absurd h hzNe, heLo, heHi, rfl⟩
        obtain ⟨hok0, hok1, hok2, hm', _⟩ := arfSlot_store_triple hwfE
          (fperm% hm : (ArfSlot res ⋆ (BiPool.At pool st ⋆ R)) m)
        fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st hok1 ?_
        fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
        exact (hQ 1#64 st (.finite (dyadicVal z e.toInt)) _ (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl
          (fun q hq _ => (ArfVal.finite.inj hq).symm) (fperm% hm')

end

end LeanQbe.T.Examples.Flint.Proofs
