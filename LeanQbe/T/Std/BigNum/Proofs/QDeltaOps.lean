/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit
import Kraken.Separation

/-!
# WP Soundness Proofs for `QDelta` Infinitesimal Simplex Operations (`Proofs/QDeltaOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for all `5` `QDelta`
functions in `Src/BigRat.lean`:
`qd_add`, `qd_sub`, `qd_cmp`, `qd_mul_rat`, `qd_floor`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open scoped LeanQbe.T.FC

private theorem br_at_unpack_qd {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd,
      BigInt.Denotes st hn q.num ∧
      BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  refine ⟨hn, hd, hdn, hdd, ?_⟩
  have h12 : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hunion, hdisj, hm1, hm2⟩
  framecalc using h12

private theorem br_at_mono_sep_qd {st st' : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (BigRat.At st p q ⋆ R) m) :
    (BigRat.At st' p q ⋆ R) m :=
  sep_mono (P' := BigRat.At st' p q) (fun _ h => BigRat.At.mono hExt h) hm

private theorem qd_at_mono_sep {st st' : PoolState} {p : BitVec 64} {qd : QDelta}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (QDelta.At st p qd ⋆ R) m) :
    (QDelta.At st' p qd ⋆ R) m :=
  sep_mono (P' := QDelta.At st' p qd) (fun _ h => QDelta.At.mono hExt h) hm

public section

/-! ## 1. `qd_add_wp` -/

theorem qd_add_wp (Γ : Env) (hBrAdd : Γ.Has "br_add" brAddSpec) :
    ∀ xs m Q X, qdAddSpec xs m Q X → Func.wp Γ qd_add.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  let s := max qa.size qb.size
  have hfree' : 40 * s + 36 ≤ st.limbs.length - st.len := hfree
  have hsr : max qa.rat.size qb.rat.size ≤ s := by
    have := BigRat.size_le_qd_rat qa; have := BigRat.size_le_qd_rat qb; omega
  have hsi : max qa.inf.size qb.inf.size ≤ s := by
    have := BigRat.size_le_qd_inf qa; have := BigRat.size_le_qd_inf qb; omega
  unfold QDelta.Slot QDelta.At at hm
  dsimp only [Func.wp, qd_add, qd_add_body]
  refine wp_call_spec hBrAdd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qb.rat,
    BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆
    BigRat.At st (b + 16#64) qb.inf ⋆ R,
    hwf, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hm, ?_⟩
  dsimp only
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have hwf1_l := hExt1.2.2.1; have hwf1_s := hExt1.2.2.2.1
  wp_unfold
  refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
  have hma1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (a + 16#64) qa.inf ⋆ (BiPool.At pool st1 ⋆
      BigRat.At st1 out (qa.rat.add qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 b qb.rat ⋆ BigRat.Slot (out + 16#64) ⋆
      BigRat.At st (b + 16#64) qb.inf ⋆ R)) m1 by framecalc using hm1)
  have hmb1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (b + 16#64) qb.inf ⋆ (BiPool.At pool st1 ⋆
      BigRat.At st1 out (qa.rat.add qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 b qb.rat ⋆ BigRat.Slot (out + 16#64) ⋆
      BigRat.At st1 (a + 16#64) qa.inf ⋆ R)) m1 by framecalc using hma1)
  refine wp_call_spec hBrAdd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st1, qa.inf, qb.inf,
    BigRat.At st1 out (qa.rat.add qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
    BigRat.At st1 b qb.rat ⋆ R,
    hwf1, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hmb1, ?_⟩
  dsimp only
  intro st2 m2 hwf2 hExt12 hlen2 hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hmo2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 out (qa.rat.add qb.rat) ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 (out + 16#64) (qa.inf.add qb.inf) ⋆
      BigRat.At st2 (a + 16#64) qa.inf ⋆ BigRat.At st2 (b + 16#64) qb.inf ⋆
      BigRat.At st1 a qa.rat ⋆ BigRat.At st1 b qb.rat ⋆ R)) m2 by framecalc using hm2)
  have hma2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 a qa.rat ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 out (qa.rat.add qb.rat) ⋆ BigRat.At st2 (out + 16#64) (qa.inf.add qb.inf) ⋆
      BigRat.At st2 (a + 16#64) qa.inf ⋆ BigRat.At st2 (b + 16#64) qb.inf ⋆
      BigRat.At st1 b qb.rat ⋆ R)) m2 by framecalc using hmo2)
  have hmb2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 b qb.rat ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 out (qa.rat.add qb.rat) ⋆ BigRat.At st2 (out + 16#64) (qa.inf.add qb.inf) ⋆
      BigRat.At st2 a qa.rat ⋆ BigRat.At st2 (a + 16#64) qa.inf ⋆
      BigRat.At st2 (b + 16#64) qb.inf ⋆ R)) m2 by framecalc using hma2)
  refine hQ st2 m2 hwf2 hExt02 (by omega) ?_
  unfold QDelta.At QDelta.add; dsimp only; framecalc using hmb2

/-! ## 2. `qd_sub_wp` -/

theorem qd_sub_wp (Γ : Env) (hBrSub : Γ.Has "br_sub" brSubSpec) :
    ∀ xs m Q X, qdSubSpec xs m Q X → Func.wp Γ qd_sub.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  let s := max qa.size qb.size
  have hfree' : 40 * s + 36 ≤ st.limbs.length - st.len := hfree
  have hsr : max qa.rat.size qb.rat.size ≤ s := by
    have := BigRat.size_le_qd_rat qa; have := BigRat.size_le_qd_rat qb; omega
  have hsi : max qa.inf.size qb.inf.size ≤ s := by
    have := BigRat.size_le_qd_inf qa; have := BigRat.size_le_qd_inf qb; omega
  unfold QDelta.Slot QDelta.At at hm
  dsimp only [Func.wp, qd_sub, qd_sub_body]
  refine wp_call_spec hBrSub ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qb.rat,
    BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆
    BigRat.At st (b + 16#64) qb.inf ⋆ R,
    hwf, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hm, ?_⟩
  dsimp only
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have hwf1_l := hExt1.2.2.1; have hwf1_s := hExt1.2.2.2.1
  wp_unfold
  refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
  have hma1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (a + 16#64) qa.inf ⋆ (BiPool.At pool st1 ⋆
      BigRat.At st1 out (qa.rat.sub qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 b qb.rat ⋆ BigRat.Slot (out + 16#64) ⋆
      BigRat.At st (b + 16#64) qb.inf ⋆ R)) m1 by framecalc using hm1)
  have hmb1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (b + 16#64) qb.inf ⋆ (BiPool.At pool st1 ⋆
      BigRat.At st1 out (qa.rat.sub qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 b qb.rat ⋆ BigRat.Slot (out + 16#64) ⋆
      BigRat.At st1 (a + 16#64) qa.inf ⋆ R)) m1 by framecalc using hma1)
  refine wp_call_spec hBrSub ?_
  dsimp only [vals, Arg.val]
  refine ⟨st1, qa.inf, qb.inf,
    BigRat.At st1 out (qa.rat.sub qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
    BigRat.At st1 b qb.rat ⋆ R,
    hwf1, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hmb1, ?_⟩
  dsimp only
  intro st2 m2 hwf2 hExt12 hlen2 hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hmo2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 out (qa.rat.sub qb.rat) ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 (out + 16#64) (qa.inf.sub qb.inf) ⋆
      BigRat.At st2 (a + 16#64) qa.inf ⋆ BigRat.At st2 (b + 16#64) qb.inf ⋆
      BigRat.At st1 a qa.rat ⋆ BigRat.At st1 b qb.rat ⋆ R)) m2 by framecalc using hm2)
  have hma2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 a qa.rat ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 out (qa.rat.sub qb.rat) ⋆ BigRat.At st2 (out + 16#64) (qa.inf.sub qb.inf) ⋆
      BigRat.At st2 (a + 16#64) qa.inf ⋆ BigRat.At st2 (b + 16#64) qb.inf ⋆
      BigRat.At st1 b qb.rat ⋆ R)) m2 by framecalc using hmo2)
  have hmb2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 b qb.rat ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 out (qa.rat.sub qb.rat) ⋆ BigRat.At st2 (out + 16#64) (qa.inf.sub qb.inf) ⋆
      BigRat.At st2 a qa.rat ⋆ BigRat.At st2 (a + 16#64) qa.inf ⋆
      BigRat.At st2 (b + 16#64) qb.inf ⋆ R)) m2 by framecalc using hma2)
  refine hQ st2 m2 hwf2 hExt02 (by omega) ?_
  unfold QDelta.At QDelta.sub; dsimp only; framecalc using hmb2

/-! ## 3. `qd_cmp_wp` -/

theorem qd_cmp_wp (Γ : Env) (hBrCmp : Γ.Has "br_cmp" brCmpSpec) :
    ∀ xs m Q X, qdCmpSpec xs m Q X → Func.wp Γ qd_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  let s := max qa.size qb.size
  have hfree' : 8 * s + 4 ≤ st.limbs.length - st.len := hfree
  have hsr : max qa.rat.size qb.rat.size ≤ s := by
    have := BigRat.size_le_qd_rat qa; have := BigRat.size_le_qd_rat qb; omega
  have hsi : max qa.inf.size qb.inf.size ≤ s := by
    have := BigRat.size_le_qd_inf qa; have := BigRat.size_le_qd_inf qb; omega
  unfold QDelta.At at hm
  dsimp only [Func.wp, qd_cmp, qd_cmp_body]
  refine wp_call_spec hBrCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qb.rat,
    BigRat.At st (a + 16#64) qa.inf ⋆ BigRat.At st (b + 16#64) qb.inf ⋆ R,
    hwf, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hm, ?_⟩
  dsimp only
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have hwf1_l := hExt1.2.2.1; have hwf1_s := hExt1.2.2.2.1
  have hma1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (a + 16#64) qa.inf ⋆ (BiPool.At pool st1 ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 b qb.rat ⋆ BigRat.At st (b + 16#64) qb.inf ⋆ R)) m1 by framecalc using hm1)
  have hmb1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (b + 16#64) qb.inf ⋆ (BiPool.At pool st1 ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 b qb.rat ⋆ BigRat.At st1 (a + 16#64) qa.inf ⋆ R)) m1 by framecalc using hma1)
  wp_unfold
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hne' : qa.rat.cmp64 qb.rat ≠ 0#64 := hne
    have hqEq : qa.cmp64 qb = qa.rat.cmp64 qb.rat := by
      unfold QDelta.cmp64; exact ite_eq_left hne'
    rw [← hqEq]
    refine hQ st1 m1 hwf1 hExt1 (by omega) ?_
    unfold QDelta.At; framecalc using hmb1
  · refine wp_call_spec hBrCmp ?_
    dsimp only [vals, Arg.val]
    refine ⟨st1, qa.inf, qb.inf, BigRat.At st1 a qa.rat ⋆ BigRat.At st1 b qb.rat ⋆ R,
      hwf1, by omega, by unfold PoolState.freeLimbs; omega, by omega,
      by framecalc using hmb1, ?_⟩
    dsimp only
    intro st2 m2 hwf2 hExt12 hlen2 hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    have heq' : qa.rat.cmp64 qb.rat = 0#64 := heq
    have hqEq : qa.cmp64 qb = qa.inf.cmp64 qb.inf := by
      unfold QDelta.cmp64; simp only [heq', ne_eq, not_true_eq_false, ↓reduceIte]
    rw [← hqEq]
    have hma2 := br_at_mono_sep_qd hExt12
      (show (BigRat.At st1 a qa.rat ⋆ (BiPool.At pool st2 ⋆ BigRat.At st2 (a + 16#64) qa.inf ⋆
        BigRat.At st2 (b + 16#64) qb.inf ⋆ BigRat.At st1 b qb.rat ⋆ R)) m2 by framecalc using hm2)
    have hmb2 := br_at_mono_sep_qd hExt12
      (show (BigRat.At st1 b qb.rat ⋆ (BiPool.At pool st2 ⋆ BigRat.At st2 a qa.rat ⋆
        BigRat.At st2 (a + 16#64) qa.inf ⋆ BigRat.At st2 (b + 16#64) qb.inf ⋆ R)) m2
        by framecalc using hma2)
    refine hQ st2 m2 hwf2 hExt02 (by omega) ?_
    unfold QDelta.At; framecalc using hmb2

/-! ## 4. `qd_mul_rat_wp` -/

theorem qd_mul_rat_wp (Γ : Env) (hBrMul : Γ.Has "br_mul" brMulSpec) :
    ∀ xs m Q X, qdMulRatSpec xs m Q X → Func.wp Γ qd_mul_rat.body xs m Q X := by
  rintro ⟨pool, out, a, k, ⟨⟩⟩ m Q X ⟨st, qa, qk, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  let s := max qa.size qk.size
  have hfree' : 32 * s + 24 ≤ st.limbs.length - st.len := hfree
  have hsr : max qa.rat.size qk.size ≤ s := by have := BigRat.size_le_qd_rat qa; omega
  have hsi : max qa.inf.size qk.size ≤ s := by have := BigRat.size_le_qd_inf qa; omega
  unfold QDelta.Slot QDelta.At at hm
  dsimp only [Func.wp, qd_mul_rat, qd_mul_rat_body]
  refine wp_call_spec hBrMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qk, BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆ R,
    hwf, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hm, ?_⟩
  dsimp only
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have hwf1_l := hExt1.2.2.1; have hwf1_s := hExt1.2.2.2.1
  wp_unfold
  refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
  have hma1 := br_at_mono_sep_qd hExt1
    (show (BigRat.At st (a + 16#64) qa.inf ⋆ (BiPool.At pool st1 ⋆
      BigRat.At st1 out (qa.rat.mul qk) ⋆ BigRat.At st1 a qa.rat ⋆
      BigRat.At st1 k qk ⋆ BigRat.Slot (out + 16#64) ⋆ R)) m1 by framecalc using hm1)
  refine wp_call_spec hBrMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st1, qa.inf, qk,
    BigRat.At st1 out (qa.rat.mul qk) ⋆ BigRat.At st1 a qa.rat ⋆ R,
    hwf1, by omega, by unfold PoolState.freeLimbs; omega, by omega,
    by framecalc using hma1, ?_⟩
  dsimp only
  intro st2 m2 hwf2 hExt12 hlen2 hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hmo2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 out (qa.rat.mul qk) ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 (out + 16#64) (qa.inf.mul qk) ⋆ BigRat.At st2 (a + 16#64) qa.inf ⋆
      BigRat.At st2 k qk ⋆ BigRat.At st1 a qa.rat ⋆ R)) m2 by framecalc using hm2)
  have hma2 := br_at_mono_sep_qd hExt12
    (show (BigRat.At st1 a qa.rat ⋆ (BiPool.At pool st2 ⋆
      BigRat.At st2 out (qa.rat.mul qk) ⋆ BigRat.At st2 (out + 16#64) (qa.inf.mul qk) ⋆
      BigRat.At st2 (a + 16#64) qa.inf ⋆ BigRat.At st2 k qk ⋆ R)) m2 by framecalc using hmo2)
  refine hQ st2 m2 hwf2 hExt02 (by omega) ?_
  unfold QDelta.At QDelta.mulRat; dsimp only; framecalc using hma2

/-! ## 5. `qd_floor_wp` -/

theorem qd_floor_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hSub : Γ.Has "bi_sub" biSubSpec)
    (hBrFloor : Γ.Has "br_floor" brFloorSpec) :
    ∀ xs m Q X, qdFloorSpec xs m Q X → Func.wp Γ qd_floor.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, qa, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  let s := qa.size
  have hsPos : 1 ≤ s := qa.size_pos
  have hsr : qa.rat.size ≤ s := BigRat.size_le_qd_rat qa
  have hfree' : 2 * s + 2 ≤ st.limbs.length - st.len := hfree
  have hmUnf : (BiPool.At pool st ⋆ BigRat.At st a qa.rat ⋆
      BigRat.At st (a + 16#64) qa.inf ⋆ R) m := by
    unfold QDelta.At at hm; framecalc using hm
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack_qd (m := m) (p := a)
    (R := BiPool.At pool st ⋆ BigRat.At st (a + 16#64) qa.inf ⋆ R) (by framecalc using hmUnf)
  obtain ⟨in_, id_, hdin, hdid, hmai⟩ := br_at_unpack_qd (m := m) (p := a + 16#64)
    (R := cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ BiPool.At pool st ⋆ R) (by framecalc using hma)
  dsimp only [Func.wp, qd_floor, qd_floor_body]
  wp_unfold
  have hLdAd : loadVal m i64 (a + 8#64) = some ad :=
    loadVal_cell64 (R := cell64 a an ⋆ cell64 (a + 16#64) in_ ⋆
      cell64 (a + 16#64 + 8#64) id_ ⋆ BiPool.At pool st ⋆ R) (by framecalc using hmai)
  have hLdAn : loadVal m i64 a = some an :=
    loadVal_cell64 (R := cell64 (a + 8#64) ad ⋆ cell64 (a + 16#64) in_ ⋆
      cell64 (a + 16#64 + 8#64) id_ ⋆ BiPool.At pool st ⋆ R) (by framecalc using hmai)
  have hLdIn : loadVal m i64 (a + 16#64) = some in_ :=
    loadVal_cell64 (R := cell64 a an ⋆ cell64 (a + 8#64) ad ⋆
      cell64 (a + 16#64 + 8#64) id_ ⋆ BiPool.At pool st ⋆ R) (by framecalc using hmai)
  refine ⟨ad, hLdAd, fun had1 => ?_, fun hadNe1 => ?_⟩
  · have hqa1 : qa.rat.den = 1 := by
      have := (BigInt.Denotes.eq_three_iff hdad).mp had1; omega
    refine ⟨in_, hLdIn, ?_⟩
    refine wp_call_spec hIsNeg ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.inf.num, QDelta.At st a qa ⋆ R, hwf, hdin, by framecalc using hm, ?_⟩
    wp_unfold
    by_cases hneg : qa.inf.num < 0
    · simp only [hneg, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h1 => absurd h1 (by decide)⟩
      refine ⟨an, hLdAn, ?_⟩
      have hanL : biLimbs qa.rat.num ≤ s := Nat.le_trans (biLimbs_num_le_size qa.rat) hsr
      refine wp_call_spec hSub ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, qa.rat.num, 1, QDelta.At st a qa ⋆ R, hwf, hdan, BigInt.Denotes.one st,
        by unfold brSizeLimit at hsLim; unfold biOpLimbLimit; omega,
        by rw [biLimbs_one]; unfold biOpLimbLimit; omega,
        by unfold PoolState.freeLimbs; rw [biLimbs_one]; omega,
        by rw [biLimbs_one]; omega, by framecalc using hm, ?_⟩
      dsimp only
      intro res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1
      have hfl : qa.floor = qa.rat.num - 1 := by
        unfold QDelta.floor; simp only [hqa1, hneg, ↓reduceIte]
      rw [← hfl] at hdres
      have hma1 := qd_at_mono_sep hExt1
        (show (QDelta.At st a qa ⋆ (BiPool.At pool st1 ⋆ R)) m1 by framecalc using hm1)
      exact hQ res st1 m1 hwf1 hExt1 (by rw [biLimbs_one] at hlen1; omega)
        hresNe hdres (by framecalc using hma1)
    · simp only [hneg, ↓reduceIte]
      refine ⟨fun h1 => absurd rfl h1, fun _ => ?_⟩
      refine ⟨an, hLdAn, ?_⟩
      have hfl : qa.floor = qa.rat.num := by
        unfold QDelta.floor; simp only [hqa1, hneg, ↓reduceIte]
      rw [← hfl] at hdan
      exact hQ an st m hwf (PoolState.Extends.refl st) (by omega)
        (BigInt.Denotes.ne_zero hdan) hdan hm
  · have hqaNe1 : qa.rat.den ≠ 1 := fun h =>
      hadNe1 ((BigInt.Denotes.eq_three_iff hdad).mpr (by omega))
    refine wp_call_spec hBrFloor ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.rat, BigRat.At st (a + 16#64) qa.inf ⋆ R, hwf, by omega,
      by unfold PoolState.freeLimbs; omega, by omega, by framecalc using hmUnf, ?_⟩
    dsimp only
    intro res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1
    have hfl : qa.floor = qa.rat.floor := by
      unfold QDelta.floor; simp only [hqaNe1, ↓reduceIte]
    rw [← hfl] at hdres
    have hmi1 := br_at_mono_sep_qd hExt1
      (show (BigRat.At st (a + 16#64) qa.inf ⋆ (BiPool.At pool st1 ⋆ BigRat.At st1 a qa.rat ⋆ R)) m1
        by framecalc using hm1)
    refine hQ res st1 m1 hwf1 hExt1 (by omega) hresNe hdres ?_
    unfold QDelta.At; framecalc using hmi1

end

end LeanQbe.T.Std.BigNum.Proofs
