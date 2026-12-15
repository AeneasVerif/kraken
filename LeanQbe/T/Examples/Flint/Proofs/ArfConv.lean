/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfCore
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT / Arb `arf` Conversions & Ordering (`21`-`26`) (`ArfConv.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `21`–`26` of `Flint/Src/Arf.lean`:
* `arf_set_round_fmpz_err`, `arf_cmp`, `arf_get_mag`, `arf_get_mag_lower`,
  `arf_cmp_abs_mag`, `arf_get_si_floor`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

private theorem magAt_load_pair_conv {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64,
      MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp ∧
      (MagSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨man, exp, hwf, hval, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨man, exp, hwf, hval, loadVal_cell64 (fperm% h0),
    loadVal_cell64 (fperm% h0), sep_iff.mpr ⟨m1, m2, hu, hd, ⟨man, exp, hm1⟩, hm2⟩⟩

private theorem arfWord_to_limbsLe_conv {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) :
    (v = .posInf ∨ v = .negInf ∨ v = .nan) → ∀ b : Nat, ArfLimbsLe st m p b := by
  intro hsp b
  obtain ⟨mant, _, _, hwf, hld, _, _, _⟩ := arfAt_load_triple hm
  rcases hsp with rfl | rfl | rfl
  · obtain ⟨_, rfl, _⟩ := hwf; exact arfLimbsLe_of_one hld
  · obtain ⟨_, rfl, _⟩ := hwf; exact arfLimbsLe_of_one hld
  · obtain ⟨_, rfl, _⟩ := hwf; exact arfLimbsLe_of_one hld

private theorem arfZero_limbsLe_conv {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (ArfAt st p (.finite 0) ⋆ R) m) (b : Nat) : ArfLimbsLe st m p b := by
  obtain ⟨mant, exp, _, hwf, hld, _, _, _⟩ := arfAt_load_triple hm
  obtain ⟨_, z0, hdz0, _, _, _, hq0⟩ := hwf
  have hz0 : z0 = 0 := (dyadicVal_eq_zero_iff z0 exp.toInt).mp hq0.symm
  exact arfLimbsLe_of_denotes hld hdz0 (by rw [hz0, biLimbs_zero]; exact Nat.zero_le b)

private theorem arf_denotes_bitlen_lt {st : PoolState} {h : BitVec 64} {z : Int}
    (hden : BigInt.Denotes st h z) : natBitLen z.natAbs < 2 ^ 34 := by
  have := BigInt.Denotes.biLimbs_lt_max hden
  have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at *; omega

private theorem arf_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 34) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem arf_exp_add_bl_toInt {e : BitVec 64} {n : Nat}
    (hlo : -arfExpBound ≤ e.toInt) (hhi : e.toInt ≤ arfExpBound) (hn : n < 2 ^ 34) :
    (e + BitVec.ofNat 64 n).toInt = e.toInt + (n : Int) := by
  have hnI := bv64_toInt_ofNat_small (n := n) (by omega)
  rw [bv64_toInt_add_small (a := e) (c := BitVec.ofNat 64 n)
    (by rw [hnI]; unfold arfExpBound at *; omega)
    (by rw [hnI]; unfold arfExpBound at *; omega), hnI]

private theorem arfSlot_store_triple_conv {res m0 e0 s0 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (ArfSlot res ⋆ R) m) :
    storeOk m i64 res ∧
    storeOk (storeMem m i64 res m0) i64 (res + 8#64) ∧
    storeOk (storeMem (storeMem m i64 res m0) i64 (res + 8#64) e0) i64 (res + 16#64) ∧
    (cell64 res m0 ⋆ cell64 (res + 8#64) e0 ⋆ cell64 (res + 16#64) s0 ⋆ R)
      (storeMem (storeMem (storeMem m i64 res m0) i64 (res + 8#64) e0) i64 (res + 16#64) s0) := by
  obtain ⟨w0, w1, w2, hu⟩ := arfSlot_unpack hm
  obtain ⟨h0, hm1⟩ := store_cell64 (a := res) m0 (fperm% hu)
  obtain ⟨h1, hm2⟩ := store_cell64 (a := res + 8#64) e0 (fperm% hm1)
  obtain ⟨h2, hm3⟩ := store_cell64 (a := res + 16#64) s0 (fperm% hm2)
  exact ⟨h0, h1, h2, fperm% hm3⟩

private theorem rat_not_lt_of_gt {a b : Rat} (h : a < b) : ¬ b < a :=
  Rat.not_lt.mpr (Rat.le_of_lt h)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Decidable.byContradiction fun h => Rat.not_lt.mpr (Rat.le_trans h2 (Rat.not_lt.mp h)) h1

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Decidable.byContradiction fun h => Rat.not_lt.mpr (Rat.le_trans (Rat.not_lt.mp h) h1) h2

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem rat_eq_of_not_lt {a b : Rat} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b :=
  Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)

public section

/-! ## 1. `arf_set_round_fmpz_err_wp` (Fn 21) -/

private theorem wp_let_emin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ p : Tup Val [i64], p.1.toInt = -arfExpBound → wp Γ Q X (k p) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 0, Arg.imm 288230376151711744, ()) } k) m := by
  rw [wp_let_sub_eq]
  dsimp only [lift2, Arg.val]
  exact hk ((0 : BitVec 64) - 288230376151711744, ()) bv64_neg_arfExpBound_toInt

private theorem arf_round_underflow_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pool res err e emin bl : BitVec 64} {st : PoolState} {z : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hwf : st.Wf) (hblLt : natBitLen z.natAbs < 2 ^ 34)
    (hblEq : bl = BitVec.ofNat 64 (natBitLen z.natAbs))
    (heminI : emin.toInt = -arfExpBound) (heLt : e.toInt < -arfExpBound)
    (hm : (BiPool.At pool st ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m)
    (hQ : ∀ er m', ArfRatErrCovers (dyadicVal z e.toInt) (.finite 0) er →
      (BiPool.At pool st ⋆ ArfAt st res (.finite 0) ⋆ MagAt err er ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var res, ()) fun _ =>
      .group (sig := [[i64]]) (fun _ => .cons (fun p =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
            (Arg.var err, Arg.imm 1, Arg.var p.1, ()) fun _ => .ret (Arg.imm 1, ())) .nil)
        fun Js =>
          .let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var emin, Arg.var bl, ()) } fun p =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var e, Arg.var p.1, ()) } fun c =>
              .jnz (Arg.var c.1) (.jump Js.1 (Arg.var emin, ()))
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var e, Arg.var bl, ()) } fun p2 =>
                  .jump Js.1 (Arg.var p2.1, ()))) m := by
  subst hblEq
  have hblBvI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by omega)
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, BiPool.At pool st ⋆ MagSlot err ⋆ R, hwf, fperm% hm, fun mz hmz => ?_⟩
  dsimp only
  have hsubI : (emin - BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
      -arfExpBound - (natBitLen z.natAbs : Int) := by
    rw [bv64_toInt_sub_small
      (by rw [heminI, hblBvI]; unfold arfExpBound; omega)
      (by rw [heminI, hblBvI]; unfold arfExpBound; omega), heminI, hblBvI]
  fjoin_vars (inv := fun topE m1 =>
    e.toInt + (natBitLen z.natAbs : Int) ≤ topE.toInt ∧
    (BiPool.At pool st ⋆ ArfAt st res (.finite 0) ⋆ MagSlot err ⋆ R) m1)
  · rintro ⟨htopGe, hm1⟩
    fcall! hMagUi2Exp; fsteps_straight
    refine hQ _ _ ?_ (by fperm)
    apply arfRatErrCovers_zero_of_abs_le
    refine magLe_trans ?_ ‹magLe _ _›
    simp only [magLe]
    exact Rat.le_trans (Rat.le_of_lt (dyadicVal_lt_two_pow_bl e.toInt))
      (dyadicVal_mono_exp (by omega) htopGe)
  · fguard_split hltSub hgeSub
    · rw [bv_slt_true_iff, hsubI] at hltSub
      fsteps_straight; exact hJ _ _ ⟨by rw [heminI]; omega, fperm% hmz⟩
    · rw [bv_slt_false_iff, hsubI] at hgeSub
      have haddI : (e + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
          e.toInt + (natBitLen z.natAbs : Int) := by
        rw [bv64_toInt_add_small (a := e) (c := BitVec.ofNat 64 (natBitLen z.natAbs))
          (by rw [hblBvI]; unfold arfExpBound at *; omega)
          (by rw [hblBvI]; unfold arfExpBound at *; omega), hblBvI]
      fsteps_straight; exact hJ _ _ ⟨by rw [haddI]; omega, fperm% hmz⟩

private theorem arf_round_shift_underflow_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pool res err e emin bl totSh : BitVec 64} {st2 : PoolState} {z : Int}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hwf2 : st2.Wf) (hblLt : natBitLen z.natAbs < 2 ^ 34)
    (hblEq : bl = BitVec.ofNat 64 (natBitLen z.natAbs))
    (_htotLt : totSh.toNat < 2 ^ 35) (heminI : emin.toInt = -arfExpBound)
    (hm2 : (BiPool.At pool st2 ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m2)
    (hUnder : ∀ er m', ArfRatErrCovers (dyadicVal z e.toInt) (.finite 0) er →
      (BiPool.At pool st2 ⋆ ArfAt st2 res (.finite 0) ⋆ MagAt err er ⋆ R) m' → Q (1#64, ()) m')
    {kNormal : Expr Val Cont [i64]}
    (hNormal : -arfExpBound - (totSh.toNat : Int) ≤ e.toInt → wp Γ Q X kNormal m2) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var emin, Arg.var totSh, ()) }
        fun p =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                  args := (Arg.var e, Arg.var p.1, ()) } fun c =>
            .jnz (Arg.var c.1)
              (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var res, ()) fun _ =>
                .group (sig := [[i64]]) (fun _ => .cons (fun p =>
                    Expr.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
                      (Arg.var err, Arg.imm 1, Arg.var p.1, ()) fun _ => .ret (Arg.imm 1, ()))
                    .nil)
                  fun Js =>
                    .let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var emin, Arg.var bl, ()) } fun p =>
                      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                              args := (Arg.var e, Arg.var p.1, ()) } fun c =>
                        .jnz (Arg.var c.1) (.jump Js.1 (Arg.var emin, ()))
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var e, Arg.var bl, ()) } fun p2 =>
                            .jump Js.1 (Arg.var p2.1, ())))
              kNormal) m2 := by
  have htotI : totSh.toInt = (totSh.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
  have heminSub : (emin - totSh).toInt = -arfExpBound - (totSh.toNat : Int) := by
    rw [bv64_toInt_sub_small
      (by rw [heminI, htotI]; unfold arfExpBound; omega)
      (by rw [heminI, htotI]; unfold arfExpBound; omega), heminI, htotI]
  fguard_split heLt heGe
  · rw [bv_slt_true_iff, heminSub] at heLt
    exact arf_round_underflow_wp hZero hMagUi2Exp hwf2 hblLt hblEq heminI (by omega) hm2 hUnder
  · rw [bv_slt_false_iff, heminSub] at heGe; exact hNormal heGe

private theorem arf_round_add_exp_bounds {e totSh : BitVec 64}
    (_htotLt : totSh.toNat < 2 ^ 35)
    (heLe : e.toInt ≤ arfExpBound - (totSh.toNat : Int))
    (heGe : -arfExpBound - (totSh.toNat : Int) ≤ e.toInt) :
    (e + totSh).toInt = e.toInt + (totSh.toNat : Int) ∧
    -arfExpBound ≤ (e + totSh).toInt ∧ (e + totSh).toInt ≤ arfExpBound := by
  have htotI : totSh.toInt = (totSh.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
  have haddE : (e + totSh).toInt = e.toInt + (totSh.toNat : Int) := by
    rw [bv64_toInt_add_small (a := e) (c := totSh)
      (by rw [htotI]; unfold arfExpBound at *; omega)
      (by rw [htotI]; unfold arfExpBound at *; omega), htotI]
  exact ⟨haddE, by omega, by omega⟩

private theorem arf_round_err_exp_toInt {e shBv totSh : BitVec 64} {shN : Nat}
    (hshBvI : shBv.toInt = (shN : Int))
    (htotCases : totSh.toNat = shN ∨ totSh.toNat = shN + 1)
    (_htotLt : totSh.toNat < 2 ^ 35)
    (heLe : e.toInt ≤ arfExpBound - (totSh.toNat : Int))
    (heGe : -arfExpBound - (totSh.toNat : Int) ≤ e.toInt) :
    (e + shBv - 1#64).toInt = e.toInt + (shN : Int) - 1 := by
  have h1 : (e + shBv).toInt = e.toInt + (shN : Int) := by
    rw [bv64_toInt_add_small (a := e) (c := shBv)
      (by rw [hshBvI]; unfold arfExpBound at *; rcases htotCases with h | h <;> omega)
      (by rw [hshBvI]; unfold arfExpBound at *; rcases htotCases with h | h <;> omega), hshBvI]
  have h1I : (1#64 : BitVec 64).toInt = 1 := rfl
  rw [bv64_toInt_sub_small (a := e + shBv) (c := 1#64)
    (by rw [h1, h1I]; unfold arfExpBound at *; rcases htotCases with h | h <;> omega)
    (by rw [h1, h1I]; unfold arfExpBound at *; rcases htotCases with h | h <;> omega), h1, h1I]

theorem arf_set_round_fmpz_err_wp (Γ : Env)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec) :
    ∀ xs m Q X, arfSetRoundFmpzErrSpec xs m Q X →
      Func.wp Γ arf_set_round_fmpz_err.body xs m Q X := by
  rintro ⟨pool, res, err, zH, e, prec, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hbud, hm, hQ⟩
  dsimp only [Func.wp, arf_set_round_fmpz_err, arf_set_round_fmpz_err_body]
  fguard_split hoom => exact absurd hoom (BigInt.Denotes.ne_zero hden)
  fguard_split hz1 hzNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hz1
    fcall! hZero; fcall! hMagZero; fsteps_straight
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (Nat.le_add_right _ _)).1 rfl (by rw [hz0, dyadicVal_zero_mant]; exact arfRatErrCovers_refl 0)
      (arfZero_limbsLe_conv (by fperm) _) (by fperm)
  have hzNe : z ≠ 0 := fun h0 => hzNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := arf_denotes_bitlen_lt hden
  have hblPos : 1 ≤ natBitLen z.natAbs := natBitLen_pos (Int.natAbs_pos.mpr hzNe)
  have hblBvN : (BitVec.ofNat 64 (natBitLen z.natAbs)).toNat = natBitLen z.natAbs :=
    arf_bv64_ofNat_toNat hblLt
  fjoin_vars (inv := fun prec' m1 =>
    m = m1 ∧ prec'.toNat = max 1 prec.toNat ∧ 1 ≤ prec'.toNat)
  · rintro ⟨rfl, hprecEq, hprec1⟩
    refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, ArfSlot res ⋆ MagSlot err ⋆ R, hwf, hden, fperm% hm, ?_⟩
    dsimp only
    refine wp_let_emin fun eminP heminI => ?_
    rcases eminP with ⟨emin, ⟨⟩⟩; dsimp only at heminI ⊢
    fguard_split hblLe hblGt
    · have hblLeP : natBitLen z.natAbs ≤ max 1 prec.toNat := by
        rw [hblBvN, hprecEq] at hblLe; exact hblLe
      fguard_split heGt heLeMax
      · refine wp_join0 (fun m1 => ∃ vr : ArfVal, (vr = .negInf ∨ vr = .posInf) ∧
            (BiPool.At pool st ⋆ ArfAt st res vr ⋆ MagSlot err ⋆ R) m1) ?_ ?_
        · intro _ m1 ⟨vr, hvr, hm1⟩; dsimp only [Blocks.get_here]
          fcall! hMagInf; fsteps_straight
          refine (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
            (Nat.le_add_right _ _)).1 rfl (arfRatErrCovers_inf _ _)
            (arfWord_to_limbsLe_conv (by fperm) (by rcases hvr with rfl | rfl <;> simp) _)
            (by fperm)
        · intro Ji hJi
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨st, z, ArfSlot res ⋆ MagSlot err ⋆ R, hwf, hden, fperm% hm, ?_⟩
          dsimp only
          fguard_split _ _
          · fcall! hNegInf; fsteps_straight; exact hJi _ ⟨.negInf, Or.inl rfl, by fperm⟩
          · fcall! hPosInf; fsteps_straight; exact hJi _ ⟨.posInf, Or.inr rfl, by fperm⟩
      · have heHi : e.toInt ≤ arfExpBound := (bv_slt_false_iff _ _).mp heLeMax
        fguard_split heLt heGeMin
        · have heLtMin : e.toInt < -arfExpBound := by
            rw [bv_slt_true_iff, heminI] at heLt; exact heLt
          exact arf_round_underflow_wp hZero hMagUi2Exp hwf hblLt rfl heminI heLtMin hm
            fun er m' hcov hm' =>
            (hQ 1#64 st (.finite 0) er m' (Or.inr rfl) hwf (PoolState.Extends.refl st)
              (Nat.le_add_right _ _)).1 rfl hcov
              (arfZero_limbsLe_conv (R := BiPool.At pool st ⋆ MagAt err er ⋆ R) (fperm% hm') _) hm'
        · have heLo : -arfExpBound ≤ e.toInt := by
            rw [bv_slt_false_iff, heminI] at heGeMin; exact heGeMin
          have hwfE : ArfWord.Wf st zH e 0#64 (.finite (dyadicVal z e.toInt)) :=
            ⟨rfl, z, hden, fun h => absurd h hzNe, heLo, heHi, rfl⟩
          obtain ⟨hok0, hok1, hok2, hm1c⟩ := arfSlot_store_triple_conv (m0 := zH) (e0 := e)
            (s0 := 0#64) (fperm% hm : (ArfSlot res ⋆ (BiPool.At pool st ⋆ MagSlot err ⋆ R)) m)
          fsteps_straight; refine ⟨hok0, hok1, hok2, ?_⟩; dsimp only [lift2, Arg.val]
          refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
          refine ⟨BiPool.At pool st ⋆ cell64 res zH ⋆ cell64 (res + 8#64) e ⋆
              cell64 (res + 16#64) 0#64 ⋆ R, fperm!% hm1c, fun m2 hm2 => ?_⟩
          dsimp only; fsteps_straight
          have hldRes2 : loadVal m2 i64 res = some zH := loadVal_cell64 (fperm% hm2)
          have hm2p := arfAt_pack hwfE (fperm% hm2 :
            (cell64 res zH ⋆ cell64 (res + 8#64) e ⋆ cell64 (res + 16#64) 0#64 ⋆
              (BiPool.At pool st ⋆ MagAt err (some 0) ⋆ R)) m2)
          have hlimLe : biLimbs z ≤ min (biLimbs z) ((max 1 prec.toNat + 63) / 64) :=
            Nat.le_min.mpr ⟨Nat.le_refl _, biLimbs_le_of_natBitLen hblLeP⟩
          exact (hQ 1#64 st (.finite (dyadicVal z e.toInt)) (some 0) m2 (Or.inr rfl) hwf
            (PoolState.Extends.refl st) (Nat.le_add_right _ _)).1 rfl (arfRatErrCovers_refl _)
            (arfLimbsLe_of_denotes hldRes2 hden hlimLe) (fperm% hm2p)
    · -- `bl > prec'`: shift right by `sh = bl - prec'` using `ARF_RND_NEAR`
      have hblGtP : max 1 prec.toNat < natBitLen z.natAbs := by
        rw [hblBvN, hprecEq] at hblGt; exact hblGt
      let shN := natBitLen z.natAbs - max 1 prec.toNat
      have hshPos : 1 ≤ shN := by omega
      have hshBvN : (BitVec.ofNat 64 (natBitLen z.natAbs) - prec').toNat = shN := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hblBvN, hprecEq]; omega), hblBvN, hprecEq]
      have hshBvI : (BitVec.ofNat 64 (natBitLen z.natAbs) - prec').toInt = (shN : Int) := by
        rw [bv64_toInt_eq_toNat_of_lt (by rw [hshBvN]; omega), hshBvN]
      refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, ArfSlot res ⋆ MagSlot err ⋆ R, hwf, hden,
        fun _ _ _ => by omega, fperm% hm,
        fun q inx st1 m1 hwf1 hExt1 hlen1 _ hqSpec hm1 => ?_⟩
      dsimp only [lift2, Arg.val] at hqSpec ⊢
      fguard_split hq0, hqNz =>
        have hqEqOom : q = biOom := hq0
        simp only [hqEqOom, ↓reduceIte] at hlen1
        exact (hQ 0#64 st1 .nan none m1 (Or.inl rfl) hwf1 hExt1 (by omega)).2 rfl (fperm% hm1)
      have hqNeOom : q ≠ biOom := hqNz
      simp only [hqNeOom, ↓reduceIte] at hlen1
      obtain ⟨zq, hdenQ, hqLimbs, hqEx, _, _, _, hqNearImp⟩ := hqSpec.resolve_left hqNz
      have hqNear := hqNearImp rfl
      rw [hshBvN] at hqEx hqNear
      have hzqNe : zq ≠ 0 := arf_round_near_ne_zero (by omega) hblGtP hqNear.1 hqNear.2
      -- Optional carry re-normalization `if (bitlen(q) > prec')`
      fjoin_vars (inv := fun qF totSh m2 =>
        ∃ (st2 : PoolState) (zqF : Int),
          st2.Wf ∧ st.Extends st2 ∧ st2.len ≤ st.len + 2 * (biLimbs z + 1) ∧
          BigInt.Denotes st2 qF zqF ∧ zqF ≠ 0 ∧
          natBitLen zqF.natAbs ≤ max 1 prec.toNat ∧
          biLimbs zqF ≤ biLimbs z ∧
          (totSh.toNat = shN ∨ totSh.toNat = shN + 1) ∧
          dyadicVal zqF (e.toInt + (totSh.toNat : Int)) =
            dyadicVal zq (e.toInt + (shN : Int)) ∧
          (BiPool.At pool st2 ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m2)
      · rintro ⟨st2, zqF, hwf2, hExt2, hlen2, hdenQF, hzqFNe, hblQF, hlimQF, htotCases, hdyEq, hm2⟩
        have htotLt : totSh.toNat < 2 ^ 35 := by rcases htotCases with h | h <;> omega
        have htotI : totSh.toInt = (totSh.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
        have hemaxSub : (288230376151711744#64 - totSh).toInt =
            arfExpBound - (totSh.toNat : Int) := by
          have hbI : (288230376151711744#64 : BitVec 64).toInt = arfExpBound := rfl
          rw [bv64_toInt_sub_small
            (by rw [hbI, htotI]; unfold arfExpBound; omega)
            (by rw [hbI, htotI]; unfold arfExpBound; omega), hbI, htotI]
        fguard_split heGt heLe
        · refine wp_join0 (fun m3 => ∃ vr : ArfVal, (vr = .negInf ∨ vr = .posInf) ∧
              (BiPool.At pool st2 ⋆ ArfAt st2 res vr ⋆ MagSlot err ⋆ R) m3) ?_ ?_
          · intro _ m3 ⟨vr, hvr, hm3⟩; dsimp only [Blocks.get_here]
            fcall! hMagInf; fsteps_straight
            refine (hQ 1#64 st2 vr none _ (Or.inr rfl) hwf2 hExt2 hlen2).1 rfl
              (arfRatErrCovers_inf _ _) (arfWord_to_limbsLe_conv (by fperm) (by
                rcases hvr with rfl | rfl <;> simp) _) (by fperm)
          · intro Ji hJi
            refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zqF, ArfSlot res ⋆ MagSlot err ⋆ R, hwf2, hdenQF, fperm% hm2, ?_⟩
            dsimp only
            fguard_split _ _
            · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, BiPool.At pool st2 ⋆ MagSlot err ⋆ R, hwf2, fperm% hm2,
                fun m3 hm3 => by
                  dsimp only; fsteps_straight; exact hJi m3 ⟨.negInf, Or.inl rfl, fperm% hm3⟩⟩
            · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, BiPool.At pool st2 ⋆ MagSlot err ⋆ R, hwf2, fperm% hm2,
                fun m3 hm3 => by
                  dsimp only; fsteps_straight; exact hJi m3 ⟨.posInf, Or.inr rfl, fperm% hm3⟩⟩
        · rw [bv_slt_false_iff, hemaxSub] at heLe
          refine arf_round_shift_underflow_check_wp hZero hMagUi2Exp hwf2 hblLt rfl htotLt
            heminI hm2 (fun er m' hcov hm' =>
              (hQ 1#64 st2 (.finite 0) er m' (Or.inr rfl) hwf2 hExt2 hlen2).1 rfl hcov
                (arfZero_limbsLe_conv (R := BiPool.At pool st2 ⋆ MagAt err er ⋆ R)
                  (fperm% hm') _) hm')
            fun heGe => ?_
          obtain ⟨haddE, haddLo, haddHi⟩ := arf_round_add_exp_bounds htotLt heLe heGe
          have hwfRes : ArfWord.Wf st2 qF (e + totSh) 0#64
              (.finite (dyadicVal zq (e.toInt + (shN : Int)))) :=
            ⟨rfl, zqF, hdenQF, fun h => absurd h hzqFNe, haddLo, haddHi, by rw [haddE, hdyEq]⟩
          obtain ⟨hok0, hok1, hok2, hm3c⟩ := arfSlot_store_triple_conv
            (m0 := qF) (e0 := e + totSh) (s0 := 0#64)
            (fperm% hm2 : (ArfSlot res ⋆ (BiPool.At pool st2 ⋆ MagSlot err ⋆ R)) m2)
          fsteps_straight; refine ⟨hok0, hok1, hok2, ?_⟩; dsimp only [lift2, Arg.val]
          have hlimRes : biLimbs zqF ≤ min (biLimbs z) ((max 1 prec.toNat + 63) / 64) :=
            Nat.le_min.mpr ⟨hlimQF, biLimbs_le_of_natBitLen hblQF⟩
          refine wp_join0 (fun m4 => ∃ er : Option Rat,
              ArfRatErrCovers (dyadicVal z e.toInt)
                (.finite (dyadicVal zq (e.toInt + (shN : Int)))) er ∧
              (BiPool.At pool st2 ⋆ cell64 res qF ⋆ cell64 (res + 8#64) (e + totSh) ⋆
                cell64 (res + 16#64) 0#64 ⋆ MagAt err er ⋆ R) m4) ?_ ?_
          · intro _ m4 ⟨er, hcov, hm4⟩; dsimp only [Blocks.get_here]; fsteps_straight
            have hldR : loadVal m4 i64 res = some qF := loadVal_cell64 (fperm% hm4)
            have hm4p := arfAt_pack hwfRes (fperm% hm4 :
              (cell64 res qF ⋆ cell64 (res + 8#64) (e + totSh) ⋆ cell64 (res + 16#64) 0#64 ⋆
                (BiPool.At pool st2 ⋆ MagAt err er ⋆ R)) m4)
            exact (hQ 1#64 st2 _ er m4 (Or.inr rfl) hwf2 hExt2 hlen2).1 rfl hcov
              (arfLimbsLe_of_denotes hldR hdenQF hlimRes) (fperm% hm4p)
          · intro Je hJe
            fguard_split hinx0 hinxNz
            · fcall! hMagZero using hm3c; fsteps_straight
              have hzEq := hqEx hinx0
              have hdyZ : dyadicVal z e.toInt = dyadicVal zq (e.toInt + (shN : Int)) := by
                rw [hzEq]
                have h1 := dyadicVal_shift_int zq shN (e.toInt + (shN : Int))
                simpa [Int.add_sub_cancel] using h1
              exact hJe _ ⟨some 0, hdyZ ▸ arfRatErrCovers_refl _, by fperm⟩
            · have herrExp := arf_round_err_exp_toInt hshBvI htotCases htotLt heLe heGe
              fsteps_straight; fcall! hMagUi2Exp using hm3c; fsteps_straight
              refine hJe _ ⟨_, ?_, by fperm⟩
              refine arfRatErrCovers_near_half_ulp hshPos hqNear.1 hqNear.2 ?_
              have hml := ‹magLe _ _›
              rwa [show ((1 : BitVec 64).toNat : Int) = 1 from rfl, herrExp] at hml
      · -- Carry re-normalization `if (bitlen(q) > prec')`
        fcall! hBitlen
        have hblQLt : natBitLen zq.natAbs < 2 ^ 34 := arf_denotes_bitlen_lt hdenQ
        have hblQN : (BitVec.ofNat 64 (natBitLen zq.natAbs)).toNat = natBitLen zq.natAbs :=
          arf_bv64_ofNat_toNat hblQLt
        fguard_split hqGt hqLe
        · have hqGtP : max 1 prec.toNat < natBitLen zq.natAbs := by
            rw [hblQN, hprecEq] at hqGt; exact hqGt
          obtain ⟨_, h2td, hblTd, htdNe⟩ :=
            arf_round_carry_pow2 (by omega) hblGtP hqNear.1 hqNear.2 hqGtP
          refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, zq, ArfSlot res ⋆ MagSlot err ⋆ R, hwf1, hdenQ,
            fun _ _ _ => by
              have hlimEq : st1.limbs.length = st.limbs.length := hExt1.2.2.1
              unfold PoolState.freeLimbs at hbud ⊢; omega,
            hm1, fun q2 _ st2 m2 hwf2 hExt2 hlen2 _ hq2Spec hm2 => ?_⟩
          dsimp only
          fguard_split hq20, hq2Nz =>
            have hq2EqOom : q2 = biOom := hq20
            simp only [hq2EqOom, ↓reduceIte] at hlen2
            exact (hQ 0#64 st2 .nan none m2 (Or.inl rfl) hwf2 (PoolState.Extends.trans hExt1 hExt2)
              (by omega)).2 rfl (fperm% hm2)
          have hq2NeOom : q2 ≠ biOom := hq2Nz
          simp only [hq2NeOom, ↓reduceIte] at hlen2
          obtain ⟨zq2, hdenQ2, hq2Limbs, _, _, htdEq, _, _⟩ := hq2Spec.resolve_left hq2Nz
          have hzq2Eq : zq2 = zq.tdiv 2 := by simpa using htdEq rfl
          subst hzq2Eq
          have htot1 : (BitVec.ofNat 64 (natBitLen z.natAbs) - prec' + 1#64).toNat = shN + 1 := by
            rw [BitVec.toNat_add, hshBvN, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          fsteps_straight
          refine hJ q2 (BitVec.ofNat 64 (natBitLen z.natAbs) - prec' + 1#64) m2
            ⟨st2, zq.tdiv 2, hwf2, PoolState.Extends.trans hExt1 hExt2,
              by omega, hdenQ2, htdNe, by omega,
              Nat.le_trans hq2Limbs hqLimbs, Or.inr htot1, ?_, fperm% hm2⟩
          rw [htot1]
          have hsh1 := dyadicVal_shift_int (zq.tdiv 2) 1 (e.toInt + ((shN + 1 : Nat) : Int))
          rw [show ((2 ^ 1 : Nat) : Int) = 2 by decide, Int.mul_comm, h2td,
            show e.toInt + ((shN + 1 : Nat) : Int) - ((1 : Nat) : Int) =
              e.toInt + (shN : Int) by omega] at hsh1
          exact hsh1.symm
        · have hqLeP : natBitLen zq.natAbs ≤ max 1 prec.toNat := by
            rw [hblQN, hprecEq] at hqLe; exact hqLe
          fsteps_straight
          exact hJ q (BitVec.ofNat 64 (natBitLen z.natAbs) - prec') m1
            ⟨st1, zq, hwf1, hExt1, by omega, hdenQ, hzqNe, hqLeP, hqLimbs,
              Or.inl hshBvN, by rw [hshBvN], fperm% hm1⟩
  · fguard_split hp0 hpNz
    · have hp0N : prec.toNat = 0 := bv64_eq_zero_toNat hp0
      fsteps_straight; exact hJ 1#64 m ⟨rfl, by simp [hp0N], by decide⟩
    · have hpPos : 1 ≤ prec.toNat := bv64_ne_zero_toNat_pos hpNz
      fsteps_straight; exact hJ prec m ⟨rfl, by omega, hpPos⟩

/-! ## 2. `arf_cmp_wp` (Fn 22) -/

private theorem arfSgnVal_bv64_toInt (v : ArfVal) :
    (BitVec.ofInt 64 (arfSgnVal v)).toInt = arfSgnVal v := by
  cases v with
  | finite q =>
    dsimp only [arfSgnVal]; split; · decide
    split <;> decide
  | posInf | negInf | nan => decide

private theorem arfSgnVal_neg_bv64 (v : ArfVal) :
    BitVec.signExtend 64 (0 : BitVec 32) - BitVec.ofInt 64 (arfSgnVal v) =
    BitVec.ofInt 64 (-arfSgnVal v) := by
  cases v with
  | finite q =>
    dsimp only [arfSgnVal]; split; · decide
    split <;> decide
  | posInf | negInf | nan => decide

private theorem arfCmpVal_antisymm (vx vy : ArfVal) : arfCmpVal vx vy = -arfCmpVal vy vx := by
  cases vx <;> cases vy <;> try rfl
  rename_i qx qy
  dsimp only [arfCmpVal]
  by_cases h1 : qx < qy
  · simp only [h1, rat_not_lt_of_gt h1, ↓reduceIte]
  · by_cases h2 : qy < qx <;> simp only [h1, h2, ↓reduceIte] <;> rfl

private theorem arfCmpVal_of_sgn_lt {vx vy : ArfVal} (hx : vx ≠ .nan) (hy : vy ≠ .nan)
    (h : arfSgnVal vx < arfSgnVal vy) : arfCmpVal vx vy = -1 := by
  cases vx with
  | nan => exact absurd rfl hx
  | negInf =>
    cases vy <;> first | exact absurd rfl hy | rfl | (dsimp only [arfSgnVal] at h; omega)
  | posInf =>
    cases vy with
    | nan => exact absurd rfl hy
    | posInf | negInf => dsimp only [arfSgnVal] at h; omega
    | finite qy =>
      dsimp only [arfSgnVal] at h; split at h
      · omega
      · split at h <;> omega
  | finite qx =>
    cases vy with
    | nan => exact absurd rfl hy
    | posInf => rfl
    | negInf =>
      dsimp only [arfSgnVal] at h; split at h
      · omega
      · split at h <;> omega
    | finite qy =>
      dsimp only [arfSgnVal, arfCmpVal] at h ⊢
      split at h
      · split at h
        · omega
        · split at h
          · simp only [rat_lt_trans ‹qx < 0› ‹0 < qy›, ↓reduceIte]
          · have hq := rat_eq_of_not_lt ‹¬ qy < 0› ‹¬ 0 < qy›
            subst hq; simp only [‹qx < 0›, ↓reduceIte]
      · split at h
        · split at h
          · omega
          · split at h <;> omega
        · split at h
          · omega
          · split at h
            · have hq := rat_eq_of_not_lt ‹¬ qx < 0› ‹¬ 0 < qx›
              subst hq; simp only [‹0 < qy›, ↓reduceIte]
            · omega

private theorem arfVal_eq_zero_of_sgn_zero {v : ArfVal} (hne : v ≠ .nan) (h : arfSgnVal v = 0) :
    v = .finite 0 := by
  cases v with
  | nan => exact absurd rfl hne
  | posInf | negInf => exact absurd h (by decide)
  | finite q =>
    dsimp only [arfSgnVal] at h
    split at h; · exact absurd h (by decide)
    split at h; · exact absurd h (by decide)
    exact congrArg ArfVal.finite (rat_eq_of_not_lt ‹_› ‹_›)

private theorem arf_cmp_shl_bounds {ae be : BitVec 64} {za zb : Int} {ba bb : Nat}
    (hzaNe : za ≠ 0) (haelo : -arfExpBound ≤ ae.toInt) (haehi : ae.toInt ≤ arfExpBound)
    (hbelo : -arfExpBound ≤ be.toInt) (hbehi : be.toInt ≤ arfExpBound)
    (hgt : be.toInt < ae.toInt)
    (heq : ae.toInt + (natBitLen za.natAbs : Int) = be.toInt + (natBitLen zb.natAbs : Int))
    (_hba : biLimbs za ≤ ba) (hbb : biLimbs zb ≤ bb) :
    (ae - be).toNat = natBitLen zb.natAbs - natBitLen za.natAbs ∧
    arfShlLimbs (biLimbs za) (ae - be).toNat ≤ max ba bb + 1 := by
  have hshN : (ae - be).toNat = natBitLen zb.natAbs - natBitLen za.natAbs := by
    have hi := bv64_toInt_sub_small (a := ae) (c := be)
      (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
    have := (ae - be).toInt_eq_toNat_cond; omega
  refine ⟨hshN, ?_⟩
  rw [hshN]; unfold arfShlLimbs
  have := natBitLen_gt_64_mul_biLimbs_pred hzaNe; have := natBitLen_le_64_mul_biLimbs zb
  split <;> omega

theorem arf_cmp_wp (Γ : Env)
    (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, arfCmpSpec xs m Q X → Func.wp Γ arf_cmp.body xs m Q X := by
  rintro ⟨pool, x, y, ⟨⟩⟩ m Q X
    ⟨st, vx, vy, bx, by_, R, hwf, hbx, hby, hmaxLim, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, arf_cmp, arf_cmp_body]
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2, hdropX⟩ := arfAt_load_triple
    (fperm% hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ ArfAt st y vy ⋆ R)) m)
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2, hdropY⟩ := arfAt_load_triple
    (fperm% hm : (ArfAt st y vy ⋆ (BiPool.At pool st ⋆ ArfAt st x vx ⋆ R)) m)
  clear hdropX hdropY
  have hlen0 : st.len ≤ st.len + max bx by_ + 2 :=
    Nat.le_trans (Nat.le_add_right st.len _) (Nat.le_add_right _ 2)
  have hQ0 : arfCmpVal vx vy = 0 → Q (BitVec.signExtend 64 (0 : BitVec 32), ()) m := fun h0 => by
    rw [h0] at hQ; rw [show BitVec.signExtend 64 (0 : BitVec 32) = BitVec.ofInt 64 0 by decide]
    exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ hnan; dsimp only [Blocks.get_here]; fsteps_straight
    exact hQ0 (by rcases hnan with rfl | rfl <;> (try rfl) <;> cases vx <;> rfl)
  · intro Jnan hJnan
    fsteps_straight; refine ⟨xsp, hldx2, ?_⟩
    fguard_split hxNan, hxNNan => exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxNan))
    refine ⟨ysp, hldy2, ?_⟩
    fguard_split hyNan, hyNNan => exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyNan))
    have hxNotNan : vx ≠ .nan := fun h => hxNNan ((arfWord_wf_nan_iff hwfX).mpr h)
    have hyNotNan : vy ≠ .nan := fun h => hyNNan ((arfWord_wf_nan_iff hwfY).mpr h)
    fcall! hSgn; fcall! hSgn
    have hsxI := arfSgnVal_bv64_toInt vx; have hsyI := arfSgnVal_bv64_toInt vy
    fguard_split hslt hsge
    · rw [bv_slt_true_iff, hsxI, hsyI] at hslt
      fsteps_straight; rw [arfCmpVal_of_sgn_lt hxNotNan hyNotNan hslt] at hQ
      rw [show BitVec.signExtend 64 (-1 : BitVec 32) = BitVec.ofInt 64 (-1) by decide]
      exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
    fguard_split hsgt hsle
    · rw [bv_slt_true_iff, hsxI, hsyI] at hsgt
      have hcmp : arfCmpVal vx vy = 1 := by
        rw [arfCmpVal_antisymm, arfCmpVal_of_sgn_lt hyNotNan hxNotNan hsgt]; decide
      fsteps_straight; rw [hcmp] at hQ
      exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
    have hsEq : arfSgnVal vx = arfSgnVal vy := by
      rw [bv_slt_false_iff, hsxI, hsyI] at hsge hsle; omega
    fguard_split hs0 hsNz
    · have hsx0 : arfSgnVal vx = 0 := by have := congrArg BitVec.toInt hs0; rwa [hsxI] at this
      have hvx0 := arfVal_eq_zero_of_sgn_zero hxNotNan hsx0
      have hvy0 := arfVal_eq_zero_of_sgn_zero hyNotNan (hsEq.symm.trans hsx0)
      fsteps_straight; exact hQ0 (by rw [hvx0, hvy0]; rfl)
    have hsxNe0 : arfSgnVal vx ≠ 0 := fun h => hsNz (by rw [h]; rfl)
    refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
    · intro _ hinf; dsimp only [Blocks.get_here]; fsteps_straight
      refine ⟨xsp, hldx2, ysp, hldy2, ?_⟩
      fguard_split hspEq hspNe
      · exact hQ0 (by
          cases vx <;> cases vy <;>
            simp [ArfWord.Wf, arfCmpVal] at hwfX hwfY hspEq hinf hxNotNan hyNotNan ⊢ <;>
            try (rw [hwfX.1, hwfY.1] at hspEq; exact absurd hspEq (by decide))
          · rcases hinf with h | h
            · exact absurd hwfX.1 h
            · exact absurd hwfY.1 h)
      · refine ⟨xsp, hldx2, ?_⟩
        fguard_split hxNFin hxFin
        · have hcmp : arfCmpVal vx vy = arfSgnVal vx := by
            cases vx <;> cases vy <;>
              simp [ArfWord.Wf, arfSgnVal, arfCmpVal]
                at hwfX hwfY hxNFin hspNe hsEq hxNotNan hyNotNan ⊢
            all_goals try exact absurd hwfX.1 hxNFin
            all_goals try (rw [hwfX.1, hwfY.1] at hspNe; exact absurd rfl hspNe)
          rw [hcmp] at hQ
          exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
        · have hcmp : arfCmpVal vx vy = -arfSgnVal vx := by
            rw [hsEq]
            cases vx <;> cases vy <;>
              simp [ArfWord.Wf, arfSgnVal, arfCmpVal] at hwfX hwfY hxFin hinf hxNotNan hyNotNan ⊢
            all_goals try exact absurd (hxFin.symm.trans hwfX.1) (by decide)
            · rcases hinf with h | h
              · exact absurd hwfX.1 h
              · exact absurd hwfY.1 h
          rw [hcmp] at hQ
          change Q (BitVec.signExtend 64 (0 : BitVec 32) - BitVec.ofInt 64 (arfSgnVal vx), ()) m
          rw [arfSgnVal_neg_bv64]
          exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
    · intro Jinf hJinf
      refine ⟨xsp, hldx2, ?_⟩; fguard_split hxNF, hxF => exact hJinf (Or.inl hxNF)
      refine ⟨ysp, hldy2, ?_⟩; fguard_split hyNF, hyF => exact hJinf (Or.inr hyNF)
      obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
      obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
      obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
      obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
      have hzxNe : zx ≠ 0 := by intro h0; subst h0; simp [arfSgnVal, dyadicVal_zero_mant] at hsxNe0
      have hzyNe : zy ≠ 0 := by
        intro h0; subst h0; simp [arfSgnVal, dyadicVal_zero_mant] at hsEq; exact hsxNe0 hsEq
      have hblxLt := arf_denotes_bitlen_lt hdx
      have hblyLt := arf_denotes_bitlen_lt hdy
      refine ⟨xm, hldx0, ?_⟩; fcall! hBitlen
      refine ⟨ym, hldy0, ?_⟩; fcall! hBitlen
      refine ⟨xe, hldx1, ye, hldy1, ?_⟩
      have hmxI := arf_exp_add_bl_toInt hxlo hxhi hblxLt
      have hmyI := arf_exp_add_bl_toInt hylo hyhi hblyLt
      fguard_split hmxLt hmxGe
      · dsimp only [lift2, Arg.val] at hmxLt; rw [bv_slt_true_iff, hmxI, hmyI] at hmxLt
        have hcmp := arf_cmp_same_sign_exp_lt hzxNe hzyNe hsEq hmxLt
        fjoin_vars (inv := fun rc ml => m = ml ∧
          BitVec.signExtend 64 rc = BitVec.ofInt 64 (arfCmpVal (.finite (dyadicVal zx xe.toInt))
            (.finite (dyadicVal zy ye.toInt))))
        · rintro ⟨rfl, hrc⟩; fsteps_straight; rw [hrc]
          exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
        · fguard_split hsPos hsNeg
          · rw [bv_slt_true_iff, hsxI, bv64_zero_toInt] at hsPos; fsteps_straight
            exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hsPos]⟩
          · rw [bv_slt_false_iff, hsxI, bv64_zero_toInt] at hsNeg; fsteps_straight
            have hnot : ¬ 0 < arfSgnVal (.finite (dyadicVal zx xe.toInt)) := by omega
            exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hnot]⟩
      fguard_split hmxGt hmxLe
      · dsimp only [lift2, Arg.val] at hmxGt; rw [bv_slt_true_iff, hmxI, hmyI] at hmxGt
        have hcmpS := arf_cmp_same_sign_exp_lt hzyNe hzxNe hsEq.symm hmxGt
        have hcmp : arfCmpVal (.finite (dyadicVal zx xe.toInt))
            (.finite (dyadicVal zy ye.toInt)) =
            if 0 < arfSgnVal (.finite (dyadicVal zx xe.toInt)) then 1 else -1 := by
          rw [arfCmpVal_antisymm, hcmpS, ← hsEq]; split <;> simp
        fjoin_vars (inv := fun rc ml => m = ml ∧
          BitVec.signExtend 64 rc = BitVec.ofInt 64 (arfCmpVal (.finite (dyadicVal zx xe.toInt))
            (.finite (dyadicVal zy ye.toInt))))
        · rintro ⟨rfl, hrc⟩; fsteps_straight; rw [hrc]
          exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
        · fguard_split hsPos hsNeg
          · rw [bv_slt_true_iff, hsxI, bv64_zero_toInt] at hsPos; fsteps_straight
            exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hsPos]⟩
          · rw [bv_slt_false_iff, hsxI, bv64_zero_toInt] at hsNeg; fsteps_straight
            have hnot : ¬ 0 < arfSgnVal (.finite (dyadicVal zx xe.toInt)) := by omega
            exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hnot]⟩
      have hmxEq : xe.toInt + (natBitLen zx.natAbs : Int) =
          ye.toInt + (natBitLen zy.natAbs : Int) := by
        dsimp only [lift2, Arg.val] at hmxGe hmxLe
        rw [bv_slt_false_iff, hmxI, hmyI] at hmxGe hmxLe; omega
      have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
      have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
      refine ⟨xe, hldx1, ye, hldy1, ?_⟩
      fguard_split heEq heNe
      · subst heEq; refine ⟨xm, hldx0, ym, hldy0, ?_⟩; fcall! hBiCmp; fsteps_straight
        rw [cmpInt64_eq_arfCmpVal_same_exp]
        exact hQ st m hwf (PoolState.Extends.refl st) hlen0 hm
      refine ⟨xe, hldx1, ye, hldy1, ?_⟩
      fguard_split heGt heLt
      · rw [bv_slt_true_iff] at heGt
        obtain ⟨hshN, hnoutLe⟩ :=
          arf_cmp_shl_bounds hzxNe hxlo hxhi hylo hyhi heGt hmxEq hbxLe hbyLe
        obtain ⟨ym0, ye0, ysp0, hwfY0, hmYu⟩ := arfAt_unpack
          (fperm% hm : (ArfAt st y _ ⋆ (BiPool.At pool st ⋆ ArfAt st x _ ⋆ R)) m)
        have hymEq : ym0 = ym :=
          Option.some.inj ((loadVal_cell64 (a := y) (by fperm hmYu)).symm.trans hldy0)
        rcases hymEq.symm with rfl
        refine ⟨xe, hldx1, ye, hldy1, xm, hldx0, ?_⟩
        refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨st, zx, cell64 y ym ⋆ cell64 (y + 8#64) ye0 ⋆ cell64 (y + 16#64) ysp0 ⋆
            ArfAt st x _ ⋆ R, hwf, hdx, fun _ _ _ _ => ⟨by omega, by omega⟩, fperm% hmYu,
          fun xm2 st1 m1 hwf1 hExt1 hlen1 hnonOom _ hres hm1 => ?_⟩
        dsimp only
        have hxm2Nz : xm2 ≠ 0#64 :=
          hnonOom hzxNe (fun h => heNe (by
            have h' := congrArg (· + ye) h
            rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h')) (by omega) (by omega)
        fguard_split h0 => exact absurd h0 hxm2Nz
        have hldy0' : loadVal m1 i64 y = some ym := loadVal_cell64 (fperm% hm1)
        fsep_apply [ArfAt.mono hExt1] at hm1
        have hm1p := arfAt_pack (ArfWord.Wf.mono hExt1 hwfY0) (fperm% hm1 :
          (cell64 y ym ⋆ cell64 (y + 8#64) ye0 ⋆ cell64 (y + 16#64) ysp0 ⋆
            (BiPool.At pool st1 ⋆ ArfAt st1 x _ ⋆ R)) m1)
        refine ⟨ym, hldy0', ?_⟩
        refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, zx * ((2 ^ (xe - ye).toNat : Nat) : Int), zy,
          ArfAt st1 x _ ⋆ ArfAt st1 y _ ⋆ R, hwf1, hres.resolve_left hxm2Nz,
          BigInt.Denotes.mono hExt1 hdy, fperm% hm1p, ?_⟩
        dsimp only; fsteps_straight
        have hshEq : dyadicVal zx xe.toInt =
            dyadicVal (zx * ((2 ^ (xe - ye).toNat : Nat) : Int)) ye.toInt := by
          have h1 := dyadicVal_shift_int zx (xe - ye).toNat xe.toInt
          rw [show xe.toInt - ((xe - ye).toNat : Int) = ye.toInt by omega] at h1
          exact h1.symm
        rw [cmpInt64_eq_arfCmpVal_same_exp _ _ ye.toInt, ← hshEq]
        exact hQ st1 m1 hwf1 hExt1 (by
          have hne : xm2 ≠ biOom := hxm2Nz; simp only [hne, ↓reduceIte] at hlen1; omega)
          (fperm% hm1p)
      · rw [bv_slt_false_iff] at heLt
        have hyeGt : xe.toInt < ye.toInt := by
          have : xe.toInt ≠ ye.toInt := fun h => heNe (BitVec.eq_of_toInt_eq h); omega
        obtain ⟨hshN, hnoutLe⟩ :=
          arf_cmp_shl_bounds hzyNe hylo hyhi hxlo hxhi hyeGt hmxEq.symm hbyLe hbxLe
        rw [Nat.max_comm] at hnoutLe
        obtain ⟨xm0, xe0, xsp0, hwfX0, hmXu⟩ := arfAt_unpack
          (fperm% hm : (ArfAt st x _ ⋆ (BiPool.At pool st ⋆ ArfAt st y _ ⋆ R)) m)
        have hxmEq : xm0 = xm :=
          Option.some.inj ((loadVal_cell64 (a := x) (by fperm hmXu)).symm.trans hldx0)
        rcases hxmEq.symm with rfl
        refine ⟨ye, hldy1, xe, hldx1, ym, hldy0, ?_⟩
        refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨st, zy, cell64 x xm ⋆ cell64 (x + 8#64) xe0 ⋆ cell64 (x + 16#64) xsp0 ⋆
            ArfAt st y _ ⋆ R, hwf, hdy, fun _ _ _ _ => ⟨by omega, by omega⟩, fperm% hmXu,
          fun ym2 st1 m1 hwf1 hExt1 hlen1 hnonOom _ hres hm1 => ?_⟩
        dsimp only
        have hym2Nz : ym2 ≠ 0#64 :=
          hnonOom hzyNe (fun h => heNe (by
            have h' := congrArg (· + xe) h
            rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'; exact h'.symm))
            (by omega) (by omega)
        fguard_split h0 => exact absurd h0 hym2Nz
        have hldx0' : loadVal m1 i64 x = some xm := loadVal_cell64 (fperm% hm1)
        fsep_apply [ArfAt.mono hExt1] at hm1
        have hm1p := arfAt_pack (ArfWord.Wf.mono hExt1 hwfX0) (fperm% hm1 :
          (cell64 x xm ⋆ cell64 (x + 8#64) xe0 ⋆ cell64 (x + 16#64) xsp0 ⋆
            (BiPool.At pool st1 ⋆ ArfAt st1 y _ ⋆ R)) m1)
        refine ⟨xm, hldx0', ?_⟩
        refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, zx, zy * ((2 ^ (ye - xe).toNat : Nat) : Int),
          ArfAt st1 x _ ⋆ ArfAt st1 y _ ⋆ R, hwf1, BigInt.Denotes.mono hExt1 hdx,
          hres.resolve_left hym2Nz, fperm% hm1p, ?_⟩
        dsimp only; fsteps_straight
        have hshEq : dyadicVal zy ye.toInt =
            dyadicVal (zy * ((2 ^ (ye - xe).toNat : Nat) : Int)) xe.toInt := by
          have h1 := dyadicVal_shift_int zy (ye - xe).toNat ye.toInt
          rw [show ye.toInt - ((ye - xe).toNat : Int) = xe.toInt by omega] at h1
          exact h1.symm
        rw [cmpInt64_eq_arfCmpVal_same_exp _ _ xe.toInt, ← hshEq]
        exact hQ st1 m1 hwf1 hExt1 (by
          have hne : ym2 ≠ biOom := hym2Nz; simp only [hne, ↓reduceIte] at hlen1; omega)
          (fperm% hm1p)

/-! ## 3. `arf_get_mag_wp`, `arf_get_mag_lower_wp`, `arf_cmp_abs_mag_wp`, `arf_get_si_floor_wp` -/

theorem arf_get_mag_wp (Γ : Env)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfGetMagSpec xs m Q X → Func.wp Γ arf_get_mag.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_get_mag, arf_get_mag_body]
  obtain ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2, hdrop⟩ := arfAt_load_triple
    (fperm% hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ MagSlot res ⋆ R)) m)
  clear hdrop
  fsteps_straight; refine ⟨xsp, hld2, ?_⟩
  fguard_split hnf hf
  · fcall! hMagInf; fsteps_straight; exact hQ none _ (magLe_none _) (by fperm)
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hf
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  refine ⟨xm, hld0, ?_⟩
  fguard_split hm1 hmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    fcall! hMagZero; fsteps_straight
    refine hQ (some 0) _ ?_ (by fperm)
    rw [hz0, dyadicVal_zero_mant]; exact Rat.le_refl
  have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hblLt := arf_denotes_bitlen_lt hden
  have hblPos : 1 ≤ natBitLen z.natAbs := natBitLen_pos (Int.natAbs_pos.mpr hzNe)
  refine ⟨xm, hld0, ?_⟩; fcall! hBitlen
  refine ⟨xm, hld0, ?_⟩; fcall! hTop64
  rename_i top sticky htopZ htopNz
  obtain ⟨h63, hst01, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨hmLo, hmHi, hleAbs, hremLt, hnremEq⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  refine ⟨xe, hld1, ?_⟩
  have hmBvN : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  have heI := arf_exp_add_bl_toInt helo hehi hblLt
  have hremIff := arf_top64_rem_ne_zero_iff top sticky
  rw [wp_let_add_eq]; dsimp only [lift2, Arg.val]
  let magInv (mv ev : BitVec 64) (m1 : Mem 64) : Prop :=
    m = m1 ∧ magLimbMin ≤ mv.toNat ∧ mv.toNat < magLimbTop ∧
    -magExpBound ≤ ev.toInt ∧ ev.toInt ≤ magExpBound + 2 ^ 35 ∧
    (dyadicVal z xe.toInt).abs ≤ dyadicVal (mv.toNat : Int) (ev.toInt - 30)
  fjoin_vars (inv := fun mv ev m1 => magInv mv ev m1)
  · rintro ⟨rfl, hml, hmh, hel, heh, hleM⟩
    fguard_split heGt heLeMax
    · fcall! hMagInf; fsteps_straight; exact hQ none _ (magLe_none _) (by fperm)
    have heMax : ev.toInt ≤ magExpBound := (bv_slt_false_iff _ _).mp heLeMax
    fguard_split heLt =>
      exfalso; rw [bv_slt_true_iff] at heLt
      change ev.toInt < (0 - 288230376151711744 : BitVec 64).toInt at heLt
      rw [bv64_val_neg_bound_toInt] at heLt; omega
    obtain ⟨hwfM, hvalM⟩ := magWord_wf_val_of_norm hml hmh hel heMax
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit mv ev hwfM
      (fperm% hm : (MagSlot res ⋆ (BiPool.At pool st ⋆ ArfAt st x _ ⋆ R)) m)
    fsteps_straight; refine ⟨hok0, hok1, ?_⟩; dsimp only [lift2, Arg.val]
    exact hQ _ _ (by rw [hvalM]; exact hleM) (fperm% hm')
  · fguard_split hremNz hrem0
    · dsimp only [lift2, Arg.val] at hremNz ⊢
      have hrem : top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64 := hremIff.mp hremNz
      have hm1N : ((top >>> (34 : Nat)) + 1#64).toNat = top.toNat / 2 ^ 34 + 1 := by
        rw [BitVec.toNat_add, hmBvN, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold magLimbTop at hmHi; omega)]
      have hJout := hJ
      rw [wp_let_add_eq]; dsimp only [lift2, Arg.val]
      fjoin_vars (inv := fun mv ev m1 => magInv mv ev m1)
      · intro hinv; fsteps_straight; exact hJout _ _ m1 hinv
      · have h34 : (34#64 : BitVec 64).toNat % 64 = 34 := rfl
        fguard_split hcarry hnoCarry
        · have htopEq : top.toNat / 2 ^ 34 + 1 = magLimbTop := by
            rw [h34, hm1N] at hcarry; unfold magLimbTop at hmHi ⊢; omega
          have he1I : ((xe + BitVec.ofNat 64 (natBitLen z.natAbs)) + 1#64).toInt =
              xe.toInt + (natBitLen z.natAbs : Int) + 1 := by
            have h1I : (1#64 : BitVec 64).toInt = 1 := rfl
            rw [bv64_toInt_add_small (a := xe + BitVec.ofNat 64 (natBitLen z.natAbs)) (c := 1#64)
              (by rw [heI, h1I]; unfold arfExpBound at *; omega)
              (by rw [heI, h1I]; unfold arfExpBound at *; omega), heI, h1I]
          fsteps_straight
          refine hJ (536870912 : BitVec 64) _ m ⟨rfl, by decide, by decide,
            by rw [he1I]; unfold magExpBound arfExpBound at *; omega,
            by rw [he1I]; unfold magExpBound arfExpBound at *; omega, ?_⟩
          rw [he1I, show (536870912 : BitVec 64).toNat = magLimbMin by decide,
            ← mag_add_carry_shift, ← htopEq]
          exact Rat.le_of_lt (hremLt hrem)
        · have hm1Lt : top.toNat / 2 ^ 34 + 1 < magLimbTop := by
            rw [h34, hm1N] at hnoCarry; exact hnoCarry
          fsteps_straight
          refine hJ ((top >>> (34 : Nat)) + 1#64)
            (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) m
            ⟨rfl, by rw [hm1N]; omega, by rw [hm1N]; exact hm1Lt,
              by rw [heI]; unfold magExpBound arfExpBound at *; omega,
              by rw [heI]; unfold magExpBound arfExpBound at *; omega, ?_⟩
          rw [hm1N, heI]; exact Rat.le_of_lt (hremLt hrem)
    · dsimp only [lift2, Arg.val] at hrem0 ⊢
      have hnrem : ¬ (top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) :=
        fun h => absurd hrem0 (hremIff.mpr h)
      fsteps_straight
      refine hJ (top >>> (34 : Nat)) (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) m
        ⟨rfl, by rw [hmBvN]; exact hmLo, by rw [hmBvN]; exact hmHi,
          by rw [heI]; unfold magExpBound arfExpBound at *; omega,
          by rw [heI]; unfold magExpBound arfExpBound at *; omega, ?_⟩
      rw [hmBvN, heI, hnremEq hnrem]; exact Rat.le_refl

private theorem arfCmpAbs_lt {a b : Rat} (h : a < b) :
    (BitVec.ofInt 64 (-1) = BitVec.ofInt 64 (-1) ↔ a < b) ∧
    (BitVec.ofInt 64 (-1) = 0#64 ↔ a = b) ∧
    (BitVec.ofInt 64 (-1) = 1#64 ↔ b < a) :=
  ⟨iff_of_true rfl h, iff_of_false (by decide) (Rat.ne_of_lt h),
    iff_of_false (by decide) (rat_not_lt_of_gt h)⟩

private theorem arfCmpAbs_gt {a b : Rat} (h : b < a) :
    (1#64 = BitVec.ofInt 64 (-1) ↔ a < b) ∧
    (1#64 = 0#64 ↔ a = b) ∧
    (1#64 = 1#64 ↔ b < a) :=
  ⟨iff_of_false (by decide) (rat_not_lt_of_gt h), iff_of_false (by decide) (Rat.ne_of_gt h),
    iff_of_true rfl h⟩

private theorem arfCmpAbs_eq {a b : Rat} (h : a = b) :
    (0#64 = BitVec.ofInt 64 (-1) ↔ a < b) ∧
    (0#64 = 0#64 ↔ a = b) ∧
    (0#64 = 1#64 ↔ b < a) := by
  subst h
  exact ⟨iff_of_false (by decide) Rat.lt_irrefl, iff_of_true rfl rfl,
    iff_of_false (by decide) Rat.lt_irrefl⟩

theorem arf_cmp_abs_mag_wp (Γ : Env)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfCmpAbsMagSpec xs m Q X → Func.wp Γ arf_cmp_abs_mag.body xs m Q X := by
  rintro ⟨pool, x, mp, ⟨⟩⟩ m Q X ⟨st, vx, vm, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_cmp_abs_mag, arf_cmp_abs_mag_body]
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2, hdrop1⟩ := arfAt_load_triple
    (fperm% hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ MagAt mp vm ⋆ R)) m)
  obtain ⟨mman, mexp, hwfM, hvalM, hldm0, hldm1, hdrop2⟩ := magAt_load_pair_conv
    (fperm% hm : (MagAt mp vm ⋆ (BiPool.At pool st ⋆ ArfAt st x vx ⋆ R)) m)
  clear hdrop1 hdrop2
  fsteps_straight; refine ⟨xsp, hldx2, ?_⟩
  fguard_split hnan hnnan
  · have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    exact hQ _ (fun _ _ h => nomatch h)
  refine ⟨mman, hldm0, ?_⟩
  fguard_split hmInf hmNInf
  · have hvmN : vm = none := hvalM.symm.trans ((magWord_val_is_inf_iff hwfM).mpr hmInf)
    subst hvmN
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; fsteps_straight
      exact hQ 0#64 (fun _ _ _ h => nomatch h)
    · intro Ji hJi
      refine ⟨xsp, hldx2, ?_⟩; fguard_split _ => exact hJi trivial
      refine ⟨xsp, hldx2, ?_⟩; fguard_split _ => exact hJi trivial
      fsteps_straight; exact hQ _ (fun _ _ _ h => nomatch h)
  refine ⟨xsp, hldx2, ?_⟩
  fguard_split hxNF hxF
  · exact hQ 1#64 (fun q _ h => by subst h; exact absurd hwfX.1 hxNF)
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  refine ⟨xm, hldx0, ?_⟩
  fguard_split hx0 hxNz
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    fjoin_vars (inv := fun rc32 ml => m = ml ∧
      ∀ r, vm = some r →
        (BitVec.signExtend 64 rc32 = BitVec.ofInt 64 (-1) ↔ (dyadicVal z xe.toInt).abs < r) ∧
        (BitVec.signExtend 64 rc32 = 0#64 ↔ (dyadicVal z xe.toInt).abs = r) ∧
        (BitVec.signExtend 64 rc32 = 1#64 ↔ r < (dyadicVal z xe.toInt).abs))
    · rintro ⟨rfl, hrc⟩; fsteps_straight
      exact hQ (BitVec.signExtend 64 rc32) (fun q' r' hq hr => by cases hq; exact hrc r' hr)
    · fsteps_straight; refine ⟨mman, hldm0, ?_⟩
      fguard_split hm0 hmNz
      · have hv0 : vm = some 0 := hvalM.symm.trans ((magWord_val_is_zero_iff hwfM).mpr hm0)
        refine hJ (0 : BitVec 32) m ⟨rfl, fun r hr => ?_⟩
        have hr0 : r = 0 := Option.some.inj (hr.symm.trans hv0)
        rw [hz0, dyadicVal_zero_mant, hr0, Rat.abs_zero]
        exact arfCmpAbs_eq rfl
      · refine hJ (-(1 : BitVec 32)) m ⟨rfl, fun r hr => ?_⟩
        have hrNn : 0 ≤ r := magVal_nonneg hwfM (hvalM.trans hr)
        have hrNe : r ≠ 0 := fun h0 =>
          hmNz ((magWord_val_is_zero_iff hwfM).mp (hvalM.trans (hr.trans (by rw [h0]))))
        have hrPos : 0 < r := Rat.lt_of_le_of_ne hrNn (Ne.symm hrNe)
        rw [hz0, dyadicVal_zero_mant, Rat.abs_zero,
          show BitVec.signExtend 64 (-(1 : BitVec 32)) = BitVec.ofInt 64 (-1) by decide]
        exact arfCmpAbs_lt hrPos
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hxAbsPos : 0 < (dyadicVal z xe.toInt).abs := by
    rw [dyadicVal_abs]; exact dyadicVal_pos (by have := Int.natAbs_pos.mpr hzNe; omega) _
  refine ⟨mman, hldm0, ?_⟩
  fguard_split hm0 hmNz
  · have hv0 : vm = some 0 := hvalM.symm.trans ((magWord_val_is_zero_iff hwfM).mpr hm0)
    refine hQ 1#64 (fun q' r' hq hr => ?_)
    cases hq; have hr0 : r' = 0 := Option.some.inj (hr.symm.trans hv0); subst hr0
    exact arfCmpAbs_gt hxAbsPos
  rcases hwfM with ⟨h0, _⟩ | ⟨hi, _⟩ | ⟨hmlo, hmhi, hmelo, hmehi⟩
  · exact absurd h0 hmNz
  · exact absurd hi hmNInf
  have hvmEq : vm = some (dyadicVal (mman.toNat : Int) (mexp.toInt - 30)) := by
    rw [← hvalM]; unfold MagWord.val
    have hneInf : mman ≠ magInfMan := hmNInf
    have hne0 : mman ≠ 0#64 := hmNz
    simp [hneInf, hne0]
  have hblLt := arf_denotes_bitlen_lt hden
  have hmxI := arf_exp_add_bl_toInt helo hehi hblLt
  refine ⟨xm, hldx0, ?_⟩; fcall! hBitlen
  refine ⟨xe, hldx1, mexp, hldm1, ?_⟩
  fguard_split hmxLt hmxGe
  · dsimp only [lift2, Arg.val] at hmxLt; rw [bv_slt_true_iff, hmxI] at hmxLt
    have hlt : (dyadicVal z xe.toInt).abs < dyadicVal (mman.toNat : Int) (mexp.toInt - 30) := by
      have h1 := dyadicVal_lt_two_pow_bl (z := z) xe.toInt
      have h2 := dyadicVal_mono_exp (m := 1) (by omega) (show xe.toInt +
        (natBitLen z.natAbs : Int) ≤ mexp.toInt - 1 by omega)
      have h3 : dyadicVal 1 (mexp.toInt - 1) = dyadicVal (magLimbMin : Int) (mexp.toInt - 30) := by
        have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
        rw [ht, show mexp.toInt - 30 = (mexp.toInt - 1) - (29 : Nat) by omega]
        exact (dyadicVal_shift_left 1 29 (mexp.toInt - 1)).symm
      have h4 := dyadicVal_mono_mant (m1 := (magLimbMin : Int)) (m2 := (mman.toNat : Int))
        (by omega) (mexp.toInt - 30)
      exact rat_lt_of_lt_of_le (rat_lt_of_lt_of_le h1 (h3 ▸ h2)) h4
    fsteps_straight
    rw [show BitVec.signExtend 64 (-(1 : BitVec 32)) = BitVec.ofInt 64 (-1) by decide]
    refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    exact arfCmpAbs_lt hlt
  refine ⟨mexp, hldm1, ?_⟩
  fguard_split hmxGt hmxLe
  · dsimp only [lift2, Arg.val] at hmxGt; rw [bv_slt_true_iff, hmxI] at hmxGt
    have hgt : dyadicVal (mman.toNat : Int) (mexp.toInt - 30) < (dyadicVal z xe.toInt).abs := by
      have h1 : dyadicVal (mman.toNat : Int) (mexp.toInt - 30) <
          dyadicVal (magLimbTop : Int) (mexp.toInt - 30) := by
        rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
        exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
          (Rat.zpow_pos (by decide))
      have h2 : dyadicVal (magLimbTop : Int) (mexp.toInt - 30) = dyadicVal 1 mexp.toInt := by
        have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
        rw [ht, show mexp.toInt - 30 = mexp.toInt - (30 : Nat) by omega]
        exact dyadicVal_shift_left 1 30 mexp.toInt
      have h3 := dyadicVal_mono_exp (m := 1) (by omega)
        (show mexp.toInt ≤ xe.toInt + (natBitLen z.natAbs : Int) - 1 by omega)
      have h4 := dyadicVal_ge_two_pow_bl_pred hzNe xe.toInt
      exact rat_lt_of_lt_of_le (rat_lt_of_lt_of_le (h2 ▸ h1) h3) h4
    fsteps_straight
    refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    exact arfCmpAbs_gt hgt
  have hmxEq : xe.toInt + (natBitLen z.natAbs : Int) = mexp.toInt := by
    dsimp only [lift2, Arg.val] at hmxGe hmxLe; rw [bv_slt_false_iff, hmxI] at hmxGe hmxLe; omega
  refine ⟨xm, hldx0, ?_⟩; fcall! hTop64
  rename_i top sticky _ htopNz
  obtain ⟨h63, _, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨_, _, hleAbs, hremLt, hnremEq⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  rw [hmxEq] at hleAbs hremLt hnremEq
  have hx30N : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  have h34 : (34#64 : BitVec 64).toNat % 64 = 34 := rfl
  refine ⟨mman, hldm0, ?_⟩
  fguard_split hx30Lt hx30Ge
  · dsimp only [lift2, Arg.val] at hx30Lt; rw [h34, hx30N] at hx30Lt
    have hlt : (dyadicVal z xe.toInt).abs < dyadicVal (mman.toNat : Int) (mexp.toInt - 30) := by
      have h1 : (dyadicVal z xe.toInt).abs <
          dyadicVal ((top.toNat / 2 ^ 34 + 1 : Nat) : Int) (mexp.toInt - 30) := by
        by_cases hr : top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64
        · exact hremLt hr
        · rw [hnremEq hr, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
          exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
            (Rat.zpow_pos (by decide))
      have h2 := dyadicVal_mono_mant (m1 := ((top.toNat / 2 ^ 34 + 1 : Nat) : Int))
        (m2 := (mman.toNat : Int)) (by omega) (mexp.toInt - 30)
      exact rat_lt_of_lt_of_le h1 h2
    fsteps_straight
    rw [show BitVec.signExtend 64 (-(1 : BitVec 32)) = BitVec.ofInt 64 (-1) by decide]
    refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    exact arfCmpAbs_lt hlt
  refine ⟨mman, hldm0, ?_⟩
  fguard_split hx30Gt hx30Le
  · dsimp only [lift2, Arg.val] at hx30Gt; rw [h34, hx30N] at hx30Gt
    have hgt : dyadicVal (mman.toNat : Int) (mexp.toInt - 30) < (dyadicVal z xe.toInt).abs := by
      have h1 : dyadicVal (mman.toNat : Int) (mexp.toInt - 30) <
          dyadicVal (top.toNat / 2 ^ 34 : Int) (mexp.toInt - 30) := by
        rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
        exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
          (Rat.zpow_pos (by decide))
      exact rat_lt_of_lt_of_le h1 hleAbs
    fsteps_straight
    refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    exact arfCmpAbs_gt hgt
  have hx30Eq : top.toNat / 2 ^ 34 = mman.toNat := by
    dsimp only [lift2, Arg.val] at hx30Ge hx30Le; rw [h34, hx30N] at hx30Ge hx30Le; omega
  rw [hx30Eq] at hleAbs hnremEq
  rw [wp_let_and_eq, wp_let_or_eq]; dsimp only [lift2, Arg.val]
  fjoin_vars (inv := fun rc32 ml => m = ml ∧
    ∀ q' r', ArfVal.finite (dyadicVal z xe.toInt) = .finite q' → vm = some r' →
      (BitVec.signExtend 64 rc32 = BitVec.ofInt 64 (-1) ↔ q'.abs < r') ∧
      (BitVec.signExtend 64 rc32 = 0#64 ↔ q'.abs = r') ∧
      (BitVec.signExtend 64 rc32 = 1#64 ↔ r' < q'.abs))
  · rintro ⟨rfl, hrc⟩; fsteps_straight; exact hQ (BitVec.signExtend 64 rc32) hrc
  · have hremIff := arf_top64_rem_ne_zero_iff top sticky
    fguard_split hremNz hrem0
    · have hgt := arf_top30_mag_gt_of_rem hzNe hmxEq hx30Eq h63 hsm hbg (hremIff.mp hremNz)
      fsteps_straight; refine hJ (1 : BitVec 32) m ⟨rfl, fun q' r' hq hr => ?_⟩
      cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
      exact arfCmpAbs_gt hgt
    · have hnrem : ¬ (top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) :=
        fun h => absurd hrem0 (hremIff.mpr h)
      fsteps_straight; refine hJ (0 : BitVec 32) m ⟨rfl, fun q' r' hq hr => ?_⟩
      cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
      exact arfCmpAbs_eq (hnremEq hnrem)

/-! ## Shared `ArbCtx`, `AllocTrack`, & `mag_add` & `MagAt` / `ArfAt` Helpers -/

theorem arbCtx_unpack {ctx : BitVec 64} {st : PoolState} {scr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxAt ctx st scr cap ⋆ R) m) :
    ∃ poolPtr : BitVec 64, cap < 2 ^ 58 ∧
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scr ⋆
       cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
       BiPool.At poolPtr st ⋆ region scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨poolPtr, hcap, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At poolPtr st ⋆ region scr cap) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨poolPtr, hcap, fperm% h0⟩

theorem arbCtx_pack {ctx poolPtr scr : BitVec 64} {st : PoolState} {cap : Nat}
    (hcap : cap < 2 ^ 58) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At poolPtr st ⋆ region scr cap ⋆ R) m) :
    (ArbCtxAt ctx st scr cap ⋆ R) m := by
  have h0 : ((cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At poolPtr st ⋆ region scr cap) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨poolPtr, hcap, hm1⟩, hm2⟩

theorem arbCtx_restore_hdr {ctx poolPtr s0 sCur cCur : BitVec 64} {st : PoolState}
    {c0 : Nat} (hc0 : c0 < 2 ^ 58) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr st ⋆ region s0 c0 ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) ∧
    (ArbCtxAt ctx st s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨hok1, hm1⟩ := store_cell64 s0 (fperm% hm :
    (cell64 (ctx + 8#64) sCur ⋆ (cell64 ctx poolPtr ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr st ⋆ region s0 c0 ⋆ R)) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 (BitVec.ofNat 64 c0) (fperm% hm1 :
    (cell64 (ctx + 16#64) cCur ⋆ (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) s0 ⋆
      BiPool.At poolPtr st ⋆ region s0 c0 ⋆ R)) (storeMem m i64 (ctx + 8#64) s0))
  exact ⟨hok1, hok2, arbCtx_pack hc0 (fperm% hm2)⟩

theorem magAt_load_pair_ops {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64,
      MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp ∧
      (MagSlot p ⋆ R) m :=
  magAt_load_pair_conv hm

theorem region_merge_step {p : BitVec 64} {a b : Nat} (hfit : a + b ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p a ⋆ region (p + BitVec.ofNat 64 a) b ⋆ R) m) :
    (region p (a + b) ⋆ R) m := by
  have h0 : ((region p a ⋆ region (p + BitVec.ofNat 64 a) b) ⋆ R) m := fperm% hm
  rwa [region_merge_eq rfl hfit] at h0

theorem arfAt_to_region24_sep {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) :
    (region p 24 ⋆ R) m :=
  sep_mono (fun _ h => arfSlot_to_region24 (arfAt_to_slot h)) hm

theorem arfSlot_to_region24_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ R) m) : (region p 24 ⋆ R) m :=
  sep_mono (fun _ h => arfSlot_to_region24 h) hm

theorem magAt_to_region16_sep {p : BitVec 64} {v : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagAt p v ⋆ R) m) :
    (region p 16 ⋆ R) m :=
  sep_mono (fun _ h => magSlot_to_region16 (magAt_to_slot h)) hm

theorem magSlot_to_region16_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagSlot p ⋆ R) m) : (region p 16 ⋆ R) m :=
  sep_mono (fun _ h => magSlot_to_region16 h) hm

/-- Linear invariant for any sequence of `arb_ctx_alloc` calls followed by a NULL check. -/
@[expose] def AllocTrack (ctx poolPtr s0 : BitVec 64) (c0 used : Nat) (ok : Bool)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ u : Nat, u ≤ c0 ∧ (ok = true → u = used) ∧
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (s0 + BitVec.ofNat 64 u) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (c0 - u)) ⋆
      region s0 u ⋆ region (s0 + BitVec.ofNat 64 u) (c0 - u) ⋆ R) m

theorem allocTrack_init {ctx poolPtr s0 : BitVec 64} {c0 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) s0 ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 c0) ⋆ region s0 c0 ⋆ R) m) :
    AllocTrack ctx poolPtr s0 c0 0 true R m := by
  refine ⟨0, Nat.zero_le c0, fun _ => rfl, ?_⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  simp only [BitVec.add_zero, Nat.sub_zero, region_zero]
  exact fperm% hm

theorem allocTrack_to_fail {ctx poolPtr s0 : BitVec 64} {c0 used : Nat} {ok : Bool}
    {R : Mem 64 → Prop} {m : Mem 64} (hc0 : c0 < 2 ^ 58)
    (ht : AllocTrack ctx poolPtr s0 c0 used ok R m) :
    ∃ sCur cCur : BitVec 64,
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        region s0 c0 ⋆ R) m := by
  obtain ⟨u, hle, _, hm⟩ := ht
  have hmg := region_merge_step (a := u) (b := c0 - u) (by omega)
    (fperm% hm : (region s0 u ⋆ region (s0 + BitVec.ofNat 64 u) (c0 - u) ⋆ _) m)
  rw [show u + (c0 - u) = c0 by omega] at hmg
  exact ⟨s0 + BitVec.ofNat 64 u, BitVec.ofNat 64 (c0 - u), fperm% hmg⟩

/-- Execute one `arb_ctx_alloc(ctx, sz)` step (8-byte aligned `sz`) linearly on `AllocTrack`. -/
theorem allocTrack_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr s0 : BitVec 64} {c0 used sz : Nat} {ok : Bool}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hc0 : c0 < 2 ^ 58) (hs0Pos : 0 < s0.toNat) (hs0Fit : s0.toNat + c0 < 2 ^ 64)
    (hszPos : 0 < sz) (hszMod : sz % 8 = 0) (hszLt : sz < 2 ^ 58)
    (ht : AllocTrack ctx poolPtr s0 c0 used ok R m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (p : BitVec 64) (ok' : Bool) (m' : Mem 64),
      (ok' = true → ok = true ∧ p = s0 + BitVec.ofNat 64 used ∧ p ≠ 0#64) →
      (ok' = false → ok = false ∨ p = 0#64) →
      AllocTrack ctx poolPtr s0 c0 (used + sz) ok' R m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, Arg.imm (BitVec.ofNat 64 sz), ()) k) m := by
  obtain ⟨u, hle, huEq, hm⟩ := ht
  have halEq : (let req := if (BitVec.ofNat 64 sz).toNat = 0 then 8 else (BitVec.ofNat 64 sz).toNat
      ((req + 7) / 8) * 8) = sz := by
    dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show sz ≠ 0 by omega, ↓reduceIte]; omega
  have hsPos : 0 < (s0 + BitVec.ofNat 64 u).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hsFit : (s0 + BitVec.ofNat 64 u).toNat + (c0 - u) < 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u, c0 - u, region s0 u ⋆ R,
    by omega, hsPos, hsFit, fperm% hm, fun p m' hp => ?_⟩
  dsimp only; rw [halEq] at hp
  rcases hp with ⟨rfl, hm'⟩ | ⟨rfl, hpNz, hszLe, hm'⟩
  · exact hk 0#64 false m' (fun h => by cases h) (fun _ => Or.inr rfl)
      ⟨u, hle, (fun h => by cases h), fperm% hm'⟩
  · have hmg := region_merge_step (a := u) (b := sz) (by omega)
      (fperm% hm' : (region s0 u ⋆ region (s0 + BitVec.ofNat 64 u) sz ⋆ _) m')
    have hpAdd : s0 + BitVec.ofNat 64 u + BitVec.ofNat 64 sz =
        s0 + BitVec.ofNat 64 (u + sz) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcapSub : c0 - u - sz = c0 - (u + sz) := by omega
    rw [hpAdd, hcapSub] at hmg
    exact hk (s0 + BitVec.ofNat 64 u) ok m'
      (fun hT => ⟨hT, by rw [huEq hT], hpNz⟩)
      (fun hF => Or.inl hF)
      ⟨u + sz, by omega, fun hT => by rw [huEq hT], fperm% hmg⟩

theorem wp_mag_add_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hm : (MagSlot z ⋆ MagAt x vx ⋆ MagAt y vy ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ vz m', magLe (magAddOpt vx vy) vz → (MagAt z vz ⋆ MagAt x vx ⋆ MagAt y vy ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwx, hvx, hldx0, hldx1, _⟩ :=
    magAt_load_pair_ops (fperm% hm : (MagAt x vx ⋆ _) m)
  obtain ⟨ym, ye, hwy, hvy, hldy0, hldy1, _⟩ :=
    magAt_load_pair_ops (fperm% hm : (MagAt y vy ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ym, ye, MagAt x vx ⋆ MagAt y vy ⋆ R, hldx0, hldx1, hldy0, hldy1, hwx, hwy,
    fperm% hm, fun vz m' hle hm' => hk vz m' (by rwa [hvx, hvy] at hle) (fperm% hm')⟩

theorem wp_mag_add_inplace {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z y : BitVec 64} {vz vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hm : (MagAt z vz ⋆ MagAt y vy ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ vz' m', magLe (magAddOpt vz vy) vz' → (MagAt z vz' ⋆ MagAt y vy ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var z, Arg.var z, Arg.var y, ()) k) m := by
  obtain ⟨zm, ze, hwz, hvz, hldz0, hldz1, hslotZ⟩ :=
    magAt_load_pair_ops (fperm% hm : (MagAt z vz ⋆ _) m)
  obtain ⟨ym, ye, hwy, hvy, hldy0, hldy1, _⟩ :=
    magAt_load_pair_ops (fperm% hm : (MagAt y vy ⋆ _) m)
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨zm, ze, ym, ye, MagAt y vy ⋆ R, hldz0, hldz1, hldy0, hldy1, hwz, hwy,
    fperm% hslotZ, fun vz' m' hle hm' => hk vz' m' (by rwa [hvz, hvy] at hle) (fperm% hm')⟩


/-! ## 4. Rigorous Error-Bounded Arithmetic (`arf_{add,sub,mul,div,set_fmpq,sqrt}_err`) -/

private theorem arf_region_split_112 (scrPtr : BitVec 64) :
    region scrPtr 112 =
      (region scrPtr 24 ⋆ region (scrPtr + 24#64) 24 ⋆ region (scrPtr + 48#64) 16 ⋆
        region (scrPtr + 64#64) 16 ⋆ region (scrPtr + 80#64) 16 ⋆ region (scrPtr + 96#64) 16) := by
  have h1 := region_split (a := scrPtr) (n1 := 24) (n2 := 88) (by decide)
  have h2 := region_split (a := scrPtr + 24#64) (n1 := 24) (n2 := 64) (by decide)
  have h3 := region_split (a := scrPtr + 48#64) (n1 := 16) (n2 := 48) (by decide)
  have h4 := region_split (a := scrPtr + 64#64) (n1 := 16) (n2 := 32) (by decide)
  have h5 := region_split (a := scrPtr + 80#64) (n1 := 16) (n2 := 16) (by decide)
  change region scrPtr (24 + 88) = _; rw [h1]
  change region scrPtr 24 ⋆ region (scrPtr + 24#64) (24 + 64) = _; rw [h2]
  simp only [BitVec.add_assoc]
  change region scrPtr 24 ⋆ (region (scrPtr + 24#64) 24 ⋆ region (scrPtr + 48#64) (16 + 48)) = _
  rw [h3]; simp only [BitVec.add_assoc]
  change region scrPtr 24 ⋆ (region (scrPtr + 24#64) 24 ⋆
    (region (scrPtr + 48#64) 16 ⋆ region (scrPtr + 64#64) (16 + 32))) = _
  rw [h4]; simp only [BitVec.add_assoc]
  change region scrPtr 24 ⋆ (region (scrPtr + 24#64) 24 ⋆
    (region (scrPtr + 48#64) 16 ⋆ (region (scrPtr + 64#64) 16 ⋆
      region (scrPtr + 80#64) (16 + 16)))) = _
  rw [h5]; simp only [BitVec.add_assoc]; ac_rfl

private theorem arf_add_collapse6 {scrPtr : BitVec 64} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h112 : 112 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      region (scrPtr + 112#64) (scrCap - 112) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  fsep_apply! [arfSlot_to_region24, magSlot_to_region16] at hm
  have h7 : ((region scrPtr 24 ⋆ region (scrPtr + 24#64) 24 ⋆ region (scrPtr + 48#64) 16 ⋆
      region (scrPtr + 64#64) 16 ⋆ region (scrPtr + 80#64) 16 ⋆ region (scrPtr + 96#64) 16) ⋆
      (region (scrPtr + 112#64) (scrCap - 112) ⋆ P)) m := fperm% hm
  rw [← arf_region_split_112 scrPtr] at h7
  have h8 := region_merge_step (a := 112) (b := scrCap - 112) (by omega) (fperm% h7)
  rwa [show 112 + (scrCap - 112) = scrCap by omega] at h8

private theorem arf_add_carve6 {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 112 ⋆ P) m) :
    (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ P) m := by
  rw [arf_region_split_112 scrPtr] at hm
  fsep_apply! [region24_to_arfSlot, region16_to_magSlot] at hm
  exact fperm% hm

private theorem arf_add_align_sum_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {poolPtr : BitVec 64} {st2 : PoolState} {za zb : Int} {am ae bm be py : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec) (hBiAdd : Γ.Has "bi_add" biAddSpec)
    (hwf2 : st2.Wf) (hda : BigInt.Denotes st2 am za) (hdb : BigInt.Denotes st2 bm zb)
    (hlimA : biLimbs za ≤ 1024) (hlimB : biLimbs zb ≤ 1024)
    (haelo : -arfExpBound ≤ ae.toInt) (haehi : ae.toInt ≤ arfExpBound)
    (hbelo : -arfExpBound ≤ be.toInt) (hbehi : be.toInt ≤ arfExpBound)
    (hbeLeAe : be.toInt ≤ ae.toInt) (hshBound : (ae.toInt - be.toInt).toNat ≤ 131076)
    (hfree : 6150 ≤ st2.freeLimbs) (hscr : 8192 ≤ st2.scratch.length)
    (hm : (BiPool.At poolPtr st2 ⋆ R) m)
    (hldB0 : ∀ {st' : PoolState} {m' : Mem 64}, (BiPool.At poolPtr st' ⋆ R) m' →
      loadVal m' i64 py = some bm)
    (hldB1 : ∀ {st' : PoolState} {m' : Mem 64}, (BiPool.At poolPtr st' ⋆ R) m' →
      loadVal m' i64 (py + 8#64) = some be)
    {kFail : Expr Val Cont rs}
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st2.Extends stF → stF.len ≤ st2.len →
      (BiPool.At poolPtr stF ⋆ R) mF → wp Γ Q X kFail mF)
    {kOk : Tup Val [i64] → BitVec 64 → Expr Val Cont rs}
    (hOk : ∀ (sm : BitVec 64) (st3 : PoolState) (zsm : Int) (m3 : Mem 64),
      st3.Wf → st2.Extends st3 → st3.len ≤ st2.len + 6150 →
      BigInt.Denotes st3 sm zsm → biLimbs zsm ≤ 3074 →
      dyadicVal zsm be.toInt = dyadicVal za ae.toInt + dyadicVal zb be.toInt →
      (BiPool.At poolPtr st3 ⋆ R) m3 → wp Γ Q X (kOk (sm, ()) be) m3) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
        (Arg.var poolPtr, Arg.var am, Arg.var (ae - be), ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun c =>
          .jnz (Arg.var c.1) kFail
            (.load i64 (Arg.var py) fun pbm =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_add"
                (Arg.var poolPtr, Arg.var p.1, Arg.var pbm, ()) fun psm =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var py, Arg.imm 8, ()) }
                  fun py8 => .load i64 (Arg.var py8.1) fun pbe => kOk psm pbe)) m := by
  have hshN : (ae - be).toNat = (ae.toInt - be.toInt).toNat := by
    have hi := bv64_toInt_sub_small (a := ae) (c := be)
      (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
    have := (ae - be).toInt_eq_toNat_cond; unfold arfExpBound at *; omega
  have hnoutLe : arfShlLimbs (biLimbs za) (ae - be).toNat ≤ 3073 := by
    unfold arfShlLimbs; split <;> omega
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, za, R, hwf2, hda, fun _ _ _ _ => ⟨by unfold biMaxLimbs; omega, by omega⟩, hm,
    fun xs st2a m8a hwf2a hExt2a hlen2a _ _ hxsSpec hm8a => ?_⟩
  dsimp only; fguard_split hxs0, hxsNz =>
    exact hFail st2a m8a hwf2a hExt2a (by simp only [hxs0, biOom, ↓reduceIte] at hlen2a; omega) hm8a
  have hdenXs := hxsSpec.resolve_left hxsNz
  have hlimXs : biLimbs (za * ((2 ^ (ae - be).toNat : Nat) : Int)) ≤ 3073 :=
    Nat.le_trans (biLimbs_mul_two_pow_le za _) hnoutLe
  have hxsNeOom : xs ≠ biOom := hxsNz
  simp only [hxsNeOom, ↓reduceIte] at hlen2a
  refine ⟨bm, hldB0 hm8a, ?_⟩
  refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st2a, za * ((2 ^ (ae - be).toNat : Nat) : Int), zb, R, hwf2a, hdenXs,
    BigInt.Denotes.mono hExt2a hdb, by unfold biOpLimbLimit; omega, by unfold biOpLimbLimit; omega,
    by have := hExt2a.2.2.1; unfold PoolState.freeLimbs at hfree ⊢; omega,
    by rw [hExt2a.2.2.2.1]; omega, hm8a, fun sm st3 m9 hwf3 hExt3 hlen3 _ hdenSm hm9 => ?_⟩
  dsimp only; fsteps_straight; refine ⟨be, hldB1 hm9, ?_⟩
  refine hOk sm st3 (za * ((2 ^ (ae - be).toNat : Nat) : Int) + zb) m9 hwf3
    (PoolState.Extends.trans hExt2a hExt3) (by omega) hdenSm
    (Nat.le_trans (biLimbs_add_le _ _) (by omega)) ?_ hm9
  rw [← dyadicVal_add_same_exp]
  have hsh := dyadicVal_shift_int za (ae - be).toNat ae.toInt
  rw [show ae.toInt - ((ae - be).toNat : Int) = be.toInt by omega] at hsh; rw [hsh]

private theorem arf_add_align_sum_right_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {poolPtr : BitVec 64} {st2 : PoolState} {za zb : Int} {am ae bm be px : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec) (hBiAdd : Γ.Has "bi_add" biAddSpec)
    (hwf2 : st2.Wf) (hda : BigInt.Denotes st2 am za) (hdb : BigInt.Denotes st2 bm zb)
    (hlimA : biLimbs za ≤ 1024) (hlimB : biLimbs zb ≤ 1024)
    (haelo : -arfExpBound ≤ ae.toInt) (haehi : ae.toInt ≤ arfExpBound)
    (hbelo : -arfExpBound ≤ be.toInt) (hbehi : be.toInt ≤ arfExpBound)
    (haeLtBe : ae.toInt < be.toInt) (hshBound : (be.toInt - ae.toInt).toNat ≤ 65536)
    (hfree : 6150 ≤ st2.freeLimbs) (hscr : 8192 ≤ st2.scratch.length)
    (hm : (BiPool.At poolPtr st2 ⋆ R) m)
    (hldA0 : ∀ {st' : PoolState} {m' : Mem 64}, (BiPool.At poolPtr st' ⋆ R) m' →
      loadVal m' i64 px = some am)
    (hldA1 : ∀ {st' : PoolState} {m' : Mem 64}, (BiPool.At poolPtr st' ⋆ R) m' →
      loadVal m' i64 (px + 8#64) = some ae)
    {kFail : Expr Val Cont rs}
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st2.Extends stF → stF.len ≤ st2.len →
      (BiPool.At poolPtr stF ⋆ R) mF → wp Γ Q X kFail mF)
    {kOk : Tup Val [i64] → BitVec 64 → Expr Val Cont rs}
    (hOk : ∀ (sm : BitVec 64) (st3 : PoolState) (zsm : Int) (m3 : Mem 64),
      st3.Wf → st2.Extends st3 → st3.len ≤ st2.len + 6150 →
      BigInt.Denotes st3 sm zsm → biLimbs zsm ≤ 3074 →
      dyadicVal zsm ae.toInt = dyadicVal za ae.toInt + dyadicVal zb be.toInt →
      (BiPool.At poolPtr st3 ⋆ R) m3 → wp Γ Q X (kOk (sm, ()) ae) m3) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
        (Arg.var poolPtr, Arg.var bm, Arg.var (be - ae), ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun c =>
          .jnz (Arg.var c.1) kFail
            (.load i64 (Arg.var px) fun pam =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_add"
                (Arg.var poolPtr, Arg.var pam, Arg.var p.1, ()) fun psm =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var px, Arg.imm 8, ()) } fun px8 =>
                  .load i64 (Arg.var px8.1) fun pae => kOk psm pae)) m := by
  have hshN : (be - ae).toNat = (be.toInt - ae.toInt).toNat := by
    have hi := bv64_toInt_sub_small (a := be) (c := ae)
      (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
    have := (be - ae).toInt_eq_toNat_cond; unfold arfExpBound at *; omega
  have hnoutLe : arfShlLimbs (biLimbs zb) (be - ae).toNat ≤ 2049 := by
    unfold arfShlLimbs; split <;> omega
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, zb, R, hwf2, hdb, fun _ _ _ _ => ⟨by unfold biMaxLimbs; omega, by omega⟩, hm,
    fun ys st2a m8a hwf2a hExt2a hlen2a _ _ hysSpec hm8a => ?_⟩
  dsimp only; fguard_split hys0, hysNz =>
    exact hFail st2a m8a hwf2a hExt2a (by simp only [hys0, biOom, ↓reduceIte] at hlen2a; omega) hm8a
  have hdenYs := hysSpec.resolve_left hysNz
  have hlimYs : biLimbs (zb * ((2 ^ (be - ae).toNat : Nat) : Int)) ≤ 2049 :=
    Nat.le_trans (biLimbs_mul_two_pow_le zb _) hnoutLe
  have hysNeOom : ys ≠ biOom := hysNz
  simp only [hysNeOom, ↓reduceIte] at hlen2a
  refine ⟨am, hldA0 hm8a, ?_⟩
  refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st2a, za, zb * ((2 ^ (be - ae).toNat : Nat) : Int), R, hwf2a,
    BigInt.Denotes.mono hExt2a hda, hdenYs, by unfold biOpLimbLimit; omega,
    by unfold biOpLimbLimit; omega,
    by have := hExt2a.2.2.1; unfold PoolState.freeLimbs at hfree ⊢; omega,
    by rw [hExt2a.2.2.2.1]; omega, hm8a, fun sm st3 m9 hwf3 hExt3 hlen3 _ hdenSm hm9 => ?_⟩
  dsimp only; fsteps_straight; refine ⟨ae, hldA1 hm9, ?_⟩
  refine hOk sm st3 (za + zb * ((2 ^ (be - ae).toNat : Nat) : Int)) m9 hwf3
    (PoolState.Extends.trans hExt2a hExt3) (by omega) hdenSm
    (Nat.le_trans (biLimbs_add_le _ _) (by omega)) ?_ hm9
  rw [← dyadicVal_add_same_exp]
  have hsh := dyadicVal_shift_int zb (be - ae).toNat be.toInt
  rw [show be.toInt - ((be - ae).toNat : Int) = ae.toInt by omega] at hsh; rw [hsh]

private theorem arf_add_drop6 {scrPtr : BitVec 64} {scrCap : Nat}
    {x1m x1e x1sp y1m y1e y1sp : BitVec 64} {st1 st2 : PoolState} {vx1 vy1 : ArfVal}
    {vex vey : Option Rat} {P : Mem 64 → Prop} {m : Mem 64}
    (h112 : 112 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hwfX1 : ArfWord.Wf st1 x1m x1e x1sp vx1) (hwfY1 : ArfWord.Wf st2 y1m y1e y1sp vy1)
    (hm : (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆
      MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      region (scrPtr + 112#64) (scrCap - 112) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  have h1 := arfAt_pack (m := m) hwfX1 (fperm% hm)
  have h2 := arfAt_pack (m := m) hwfY1 (fperm% h1)
  fsep_apply! [arfAt_to_slot, magAt_to_slot] at h2
  exact arf_add_collapse6 h112 hcap (fperm% h2)

private theorem arf_add_zero_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err x y zm ze prec : BitVec 64}
    {st : PoolState} {scrCap bx by_ : Nat} {z : Int} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hwf : st.Wf) (hcap58 : scrCap < 2 ^ 58) (hden : BigInt.Denotes st zm z)
    (hlim : biLimbs z ≤ max bx by_) (hfree : arfAddCost bx by_ ≤ st.freeLimbs)
    (hmU : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
      region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m)
    (hSum : ∀ qx qy : Rat, vx = .finite qx → vy = .finite qy → qx + qy = dyadicVal z ze.toInt)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → st'.len ≤ st.len + arfAddCost bx by_ →
      (rc = 1#64 → (∀ qx qy : Rat, vx = .finite qx → vy = .finite qy → True →
          ArfRatErrCovers (qx + qy) vr er) →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfAt st' x vx ⋆ ArfAt st' y vy ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfAt st' x vx ⋆ ArfAt st' y vy ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "arf_set_round_fmpz_err"
      (Arg.var poolPtr, Arg.var res, Arg.var err, Arg.var zm, Arg.var ze, Arg.var prec, ())
      fun p => .ret (Arg.var p.1, ())) m := by
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
    hwf, hden, by unfold arfAddCost at hfree; omega, fperm% hmU,
    fun rc st' vr er m' _ hwf' hExt' hlen' => ⟨fun h1 hcov _ hm' => by
      subst h1; dsimp only; fsteps_straight
      have h := arbCtx_pack (m := m') hcap58 (fperm% hm')
      fsep_apply [ArfAt.mono hExt' (p := x), ArfAt.mono hExt' (p := y)] at h
      exact (hQ 1#64 st' vr er m' (Or.inr rfl) hwf' hExt' (by unfold arfAddCost; omega)).1 rfl
        (fun qx' qy' hqx hqy _ => by rw [hSum qx' qy' hqx hqy]; exact hcov) (fperm% h),
    fun h0 hm' => by
      subst h0; dsimp only; fsteps_straight
      have h := arbCtx_pack (m := m') hcap58 (fperm% hm')
      fsep_apply [ArfAt.mono hExt' (p := x), ArfAt.mono hExt' (p := y)] at h
      exact (hQ 0#64 st' vr er m' (Or.inl rfl) hwf' hExt'
        (by unfold arfAddCost; omega)).2 rfl (fperm% h)⟩⟩

private theorem arf_add_ok6_true {p1 p2 p3 p4 p5 p6 : BitVec 64} {ok1 ok2 ok3 ok4 ok5 ok6 : Bool}
    (hp1Nz : p1 ≠ 0#64) (hp2Nz : p2 ≠ 0#64) (hp3Nz : p3 ≠ 0#64)
    (hp4Nz : p4 ≠ 0#64) (hp5Nz : p5 ≠ 0#64) (hp6Nz : p6 ≠ 0#64)
    (h1F : ok1 = false → true = false ∨ p1 = 0#64)
    (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64)
    (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64)
    (h4F : ok4 = false → ok3 = false ∨ p4 = 0#64)
    (h5F : ok5 = false → ok4 = false ∨ p5 = 0#64)
    (h6F : ok6 = false → ok5 = false ∨ p6 = 0#64) : ok6 = true := by
  cases h6 : ok6
  · exfalso
    rcases h6F h6 with h5 | h0; rotate_left; exact hp6Nz h0
    rcases h5F h5 with h4 | h0; rotate_left; exact hp5Nz h0
    rcases h4F h4 with h3 | h0; rotate_left; exact hp4Nz h0
    rcases h3F h3 with h2 | h0; rotate_left; exact hp3Nz h0
    rcases h2F h2 with h1 | h0; rotate_left; exact hp2Nz h0
    rcases h1F h1 with h0 | h0; cases h0; exact hp1Nz h0
  · rfl

private theorem arf_add_err_combine_swap {qx qy qx1 qy1 za zb : Rat} {vr : ArfVal}
    {ex ey ez ym e1 e2 e3 : Option Rat} {swapped : Bool}
    (hx : ArfRatErrCovers qx (.finite qx1) ex) (hy : ArfRatErrCovers qy (.finite qy1) ey)
    (hz : ArfRatErrCovers za vr ez) (hym : magLe (some zb.abs) ym)
    (h1 : magLe (magAddOpt ex ey) e1) (h2 : magLe (magAddOpt e1 ez) e2)
    (h3 : magLe (magAddOpt e2 ym) e3)
    (hpair : if swapped then za = qy1 ∧ zb = qx1 else za = qx1 ∧ zb = qy1) :
    ArfRatErrCovers (qx + qy) vr e3 := by
  cases swapped
  · obtain ⟨rfl, rfl⟩ := hpair; exact arfRatErrCovers_combine4_gap hx hy hz hym h1 h2 h3
  · obtain ⟨rfl, rfl⟩ := hpair; rw [Rat.add_comm]
    have h1' : magLe (magAddOpt ey ex) e1 := by
      cases ex <;> cases ey <;> simp only [magAddOpt] at h1 ⊢
      · exact h1
      · exact h1
      · exact h1
      · rwa [Rat.add_comm]
    exact arfRatErrCovers_combine4_gap hy hx hz hym h1' h2 h3

private theorem arf_add_drop6_at {scrPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx1 vy1 : ArfVal} {vex vey vez vym : Option Rat}
    {P : Mem 64 → Prop} {m : Mem 64} (h112 : 112 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (ArfAt st scrPtr vx1 ⋆ ArfAt st (scrPtr + 24#64) vy1 ⋆
      MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
      MagAt (scrPtr + 80#64) vez ⋆ MagAt (scrPtr + 96#64) vym ⋆
      region (scrPtr + 112#64) (scrCap - 112) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  fsep_apply! [arfAt_to_slot, magAt_to_slot] at hm
  exact arf_add_collapse6 h112 hcap (fperm% hm)

private theorem arf_add_drop1_collapse6 {scrPtr : BitVec 64} {scrCap : Nat}
    {st1 st2 : PoolState} {x1m x1e x1sp : BitVec 64} {vx1 : ArfVal} {vex : Option Rat}
    {P : Mem 64 → Prop} {m : Mem 64} (h112 : 112 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hExt : st1.Extends st2) (hwfX1 : ArfWord.Wf st1 x1m x1e x1sp vx1)
    (hm : (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      ArfSlot (scrPtr + 24#64) ⋆ MagAt (scrPtr + 48#64) vex ⋆ MagSlot (scrPtr + 64#64) ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      region (scrPtr + 112#64) (scrCap - 112) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  have h1 := arfAt_pack (m := m) (ArfWord.Wf.mono hExt hwfX1) (fperm% hm)
  fsep_apply! [arfAt_to_slot, magAt_to_slot] at h1
  exact arf_add_collapse6 h112 hcap (fperm% h1)

private theorem arf_add_ok6_nz {p1 p2 p3 p4 p5 p6 s0 : BitVec 64}
    {ok1 ok2 ok3 ok4 ok5 ok6 : Bool}
    (h1T : ok1 = true → true = true ∧ p1 = s0 + BitVec.ofNat 64 0 ∧ p1 ≠ 0#64)
    (h2T : ok2 = true → ok1 = true ∧ p2 = s0 + BitVec.ofNat 64 24 ∧ p2 ≠ 0#64)
    (h3T : ok3 = true → ok2 = true ∧ p3 = s0 + BitVec.ofNat 64 48 ∧ p3 ≠ 0#64)
    (h4T : ok4 = true → ok3 = true ∧ p4 = s0 + BitVec.ofNat 64 64 ∧ p4 ≠ 0#64)
    (h5T : ok5 = true → ok4 = true ∧ p5 = s0 + BitVec.ofNat 64 80 ∧ p5 ≠ 0#64)
    (h6T : ok6 = true → ok5 = true ∧ p6 = s0 + BitVec.ofNat 64 96 ∧ p6 ≠ 0#64) :
    (p1 = 0#64 → ok6 = false) ∧ (p2 = 0#64 → ok6 = false) ∧ (p3 = 0#64 → ok6 = false) ∧
    (p4 = 0#64 → ok6 = false) ∧ (p5 = 0#64 → ok6 = false) ∧ (p6 = 0#64 → ok6 = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> cases h : ok6 <;> try rfl
  · exact absurd h0 (h1T (h2T (h3T (h4T (h5T (h6T h).1).1).1).1).1).2.2
  · exact absurd h0 (h2T (h3T (h4T (h5T (h6T h).1).1).1).1).2.2
  · exact absurd h0 (h3T (h4T (h5T (h6T h).1).1).1).2.2
  · exact absurd h0 (h4T (h5T (h6T h).1).1).2.2
  · exact absurd h0 (h5T (h6T h).1).2.2
  · exact absurd h0 (h6T h).2.2

private theorem arf_add_swap_loads {x1P y1P x1m x1e x1sp y1m y1e y1sp px py am ae bm be : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hpair : (px = x1P ∧ py = y1P ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e) ∨
             (px = y1P ∧ py = x1P ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e))
    (hm : (cell64 x1P x1m ⋆ cell64 (x1P + 8#64) x1e ⋆ cell64 (x1P + 16#64) x1sp ⋆
      cell64 y1P y1m ⋆ cell64 (y1P + 8#64) y1e ⋆ cell64 (y1P + 16#64) y1sp ⋆ P) m) :
    loadVal m i64 px = some am ∧ loadVal m i64 (px + 8#64) = some ae ∧
    loadVal m i64 py = some bm ∧ loadVal m i64 (py + 8#64) = some be := by
  rcases hpair with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    exact ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩

private theorem arf_add_restore_repack {ctx poolPtr scrPtr sCur cCur x y xm xe xsp ym ye ysp :
      BitVec 64}
    {scrCap : Nat} {st stF : PoolState} {vx vy : ArfVal} {P : Mem 64 → Prop} {m : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hExt : st.Extends stF)
    (hwfX : ArfWord.Wf st xm xe xsp vx) (hwfY : ArfWord.Wf st ym ye ysp vy)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆
      cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (ArbCtxAt ctx stF scrPtr scrCap ⋆ ArfAt stF x vx ⋆ ArfAt stF y vy ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  obtain ⟨h1, h2, hctx⟩ := arbCtx_restore_hdr (m := m) hcap58 (fperm% hm)
  have hx := arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfX) (fperm% hctx)
  have hy := arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfY) (fperm% hx)
  exact ⟨h1, h2, fperm% hy⟩

private theorem arf_add_large_gap_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err px py am ae be prec' : BitVec 64}
    {x1m x1e x1sp y1m y1e y1sp : BitVec 64} {scrCap : Nat}
    {st1 st2 : PoolState} {za zb : Int} {qx1 qy1 : Rat}
    {vex vey : Option Rat} {H : Mem 64 → Prop} {m8 : Mem 64}
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h112Le : 112 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf2 : st2.Wf) (hExt2 : st1.Extends st2)
    (hwfX1 : ArfWord.Wf st1 x1m x1e x1sp (.finite qx1))
    (hwfY1 : ArfWord.Wf st2 y1m y1e y1sp (.finite qy1))
    (hda : BigInt.Denotes st2 am za) (hfree2 : 2 * (biLimbs za + 1) ≤ st2.freeLimbs)
    (hpair : (px = scrPtr ∧ py = scrPtr + 24#64 ∧
        dyadicVal za ae.toInt = qx1 ∧ dyadicVal zb be.toInt = qy1) ∨
      (px = scrPtr + 24#64 ∧ py = scrPtr ∧
        dyadicVal za ae.toInt = qy1 ∧ dyadicVal zb be.toInt = qx1))
    (hm8 : (BiPool.At poolPtr st2 ⋆
      cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆
      MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆ region (scrPtr + 112#64) (scrCap - 112) ⋆ H) m8)
    (hFail : ∀ st3 m9, st3.Wf → st2.Extends st3 → st3.len ≤ st2.len + 2 * (biLimbs za + 1) →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st3 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m9 →
      storeOk m9 i64 (ctx + 8#64) ∧
      storeOk (storeMem m9 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem m9 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    (hOk : ∀ st3 vr ve3 m13, st3.Wf → st2.Extends st3 → st3.len ≤ st2.len + 2 * (biLimbs za + 1) →
      (∃ vez vym ve1 ve2, ArfRatErrCovers (dyadicVal za ae.toInt) vr vez ∧
        magLe (some (dyadicVal zb be.toInt).abs) vym ∧ magLe (magAddOpt vex vey) ve1 ∧
        magLe (magAddOpt ve1 vez) ve2 ∧ magLe (magAddOpt ve2 vym) ve3) →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st3 ⋆ ArfAt st3 res vr ⋆ MagAt err ve3 ⋆ H) m13 →
      storeOk m13 i64 (ctx + 8#64) ∧
      storeOk (storeMem m13 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (1#64, ()) (storeMem (storeMem m13 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap))) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "arf_set_round_fmpz_err"
      (Arg.var poolPtr, Arg.var res, Arg.var (scrPtr + 80#64),
        Arg.var am, Arg.var ae, Arg.var prec', ()) fun p =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var p.1, Arg.imm 0, ()) } fun c =>
        .jnz (Arg.var c.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
            fun p8 => .store (Arg.var (t := i64) scrPtr) (Arg.var p8.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var ctx, Arg.imm 16, ()) }
                fun p16 => .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p16.1)
                  (.ret (Arg.imm 0, ()))))
          (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
            (Arg.var poolPtr, Arg.var (scrPtr + 96#64), Arg.var py, ()) fun _ =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
              (Arg.var err, Arg.var (scrPtr + 48#64), Arg.var (scrPtr + 64#64), ()) fun _ =>
              Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                (Arg.var err, Arg.var err, Arg.var (scrPtr + 80#64), ()) fun _ =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                  (Arg.var err, Arg.var err, Arg.var (scrPtr + 96#64), ()) fun _ =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ctx, Arg.imm 8, ()) } fun p8 =>
                    .store (Arg.var (t := i64) scrPtr) (Arg.var p8.1)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var ctx, Arg.imm 16, ()) } fun p16 =>
                        .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p16.1)
                          (.ret (Arg.imm 1, ()))))) m8 := by
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, za, _, hwf2, hda, hfree2, fperm% hm8,
    fun rc3 st3 vr vez m9 _ hwf3 hExt3 hlen3 => ?_⟩
  constructor
  · intro h1 hcovZ _ hm9; subst h1; dsimp only; fguard
    have hpyAt : (BiPool.At poolPtr st3 ⋆ MagSlot (scrPtr + 96#64) ⋆
        ArfAt st3 py (.finite (dyadicVal zb be.toInt)) ⋆
        (ArfAt st3 px (.finite (dyadicVal za ae.toInt)) ⋆ MagAt (scrPtr + 48#64) vex ⋆
          MagAt (scrPtr + 64#64) vey ⋆ MagAt (scrPtr + 80#64) vez ⋆ ArfAt st3 res vr ⋆
          MagSlot err ⋆ region (scrPtr + 112#64) (scrCap - 112) ⋆ H)) m9 := by
      have h1 := arfAt_pack (m := m9)
        (ArfWord.Wf.mono (PoolState.Extends.trans hExt2 hExt3) hwfX1) (fperm% hm9)
      have h2 := arfAt_pack (m := m9) (ArfWord.Wf.mono hExt3 hwfY1) (fperm% h1)
      rcases hpair with ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha, hb⟩ <;>
        rw [ha, hb] <;> exact fperm% h2
    refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, .finite (dyadicVal zb be.toInt), _, hwf3, hpyAt, fun vym m10 hleYm hm10 => ?_⟩
    dsimp only
    refine wp_mag_add_at hMagAdd (by fperm hm10) fun ve1 m11 hleE1 hm11 => ?_
    refine wp_mag_add_inplace hMagAdd (by fperm hm11) fun ve2 m12 hleE2 hm12 => ?_
    refine wp_mag_add_inplace hMagAdd (by fperm hm12) fun ve3 m13 hleE3 hm13 => ?_
    have h13c : (region scrPtr scrCap ⋆ BiPool.At poolPtr st3 ⋆ ArfAt st3 res vr ⋆
        MagAt err ve3 ⋆ H) m13 := by
      rcases hpair with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
        exact fperm% (arf_add_drop6_at (m := m13) h112Le hcap58 (fperm% hm13))
    fsteps_straight
    exact hOk st3 vr ve3 m13 hwf3 hExt3 hlen3 ⟨vez, vym, ve1, ve2, hcovZ, hleYm, hleE1, hleE2,
      hleE3⟩ h13c
  · intro h0 hm9; subst h0; dsimp only; fguard; fsteps_straight
    have h4 := arf_add_drop6 (m := m9) h112Le hcap58 hwfX1 hwfY1 (fperm% hm9)
    exact hFail st3 m9 hwf3 hExt3 hlen3 (fperm% h4)

private theorem arf_add_small_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err sm se prec' : BitVec 64}
    {x1m x1e x1sp y1m y1e y1sp : BitVec 64} {scrCap : Nat}
    {st1 st2 st3 : PoolState} {zsm : Int} {qx1 qy1 : Rat}
    {vex vey : Option Rat} {H : Mem 64 → Prop} {m9 : Mem 64}
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h112Le : 112 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf3 : st3.Wf) (hwfX1 : ArfWord.Wf st1 x1m x1e x1sp (.finite qx1))
    (hwfY1 : ArfWord.Wf st2 y1m y1e y1sp (.finite qy1))
    (hdenSm : BigInt.Denotes st3 sm zsm) (hfree3 : 2 * (biLimbs zsm + 1) ≤ st3.freeLimbs)
    (hm9 : (BiPool.At poolPtr st3 ⋆
      cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆
      MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆ region (scrPtr + 112#64) (scrCap - 112) ⋆ H) m9)
    (hOk : ∀ st4 vr ve2 m12, st4.Wf → st3.Extends st4 → st4.len ≤ st3.len + 2 * (biLimbs zsm + 1) →
      (∃ vez ve1, ArfRatErrCovers (dyadicVal zsm se.toInt) vr vez ∧
        magLe (magAddOpt vex vey) ve1 ∧ magLe (magAddOpt ve1 vez) ve2) →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfAt st4 res vr ⋆ MagAt err ve2 ⋆ H) m12 →
      storeOk m12 i64 (ctx + 8#64) ∧
      storeOk (storeMem m12 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (1#64, ()) (storeMem (storeMem m12 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    (hFail : ∀ st4 m10, st4.Wf → st3.Extends st4 → st4.len ≤ st3.len + 2 * (biLimbs zsm + 1) →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m10 →
      storeOk m10 i64 (ctx + 8#64) ∧
      storeOk (storeMem m10 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem m10 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap))) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "arf_set_round_fmpz_err"
      (Arg.var poolPtr, Arg.var res, Arg.var (scrPtr + 80#64),
        Arg.var sm, Arg.var se, Arg.var prec', ()) fun p =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
          .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
            fun p8 => .store (Arg.var (t := i64) scrPtr) (Arg.var p8.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var ctx, Arg.imm 16, ()) } fun p16 =>
                .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p16.1)
                  (.ret (Arg.var p.1, ())))) .nil)
        fun Js =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var p.1, Arg.imm 0, ()) } fun c =>
            .jnz (Arg.var c.1)
              (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                (Arg.var err, Arg.var (scrPtr + 48#64), Arg.var (scrPtr + 64#64), ()) fun _ =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                  (Arg.var err, Arg.var err, Arg.var (scrPtr + 80#64), ()) fun _ =>
                  .jump Js.1 ())
              (.jump Js.1 ())) m9 := by
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, zsm, _, hwf3, hdenSm, hfree3, fperm% hm9,
    fun ok st4 vr vez m10 _ hwf4 hExt4 hlen4 => ?_⟩
  constructor
  · intro h1 hcovZ _ hm10; subst h1; dsimp only
    refine wp_join0 (fun m12 => ∃ ve2 ve1,
        magLe (magAddOpt vex vey) ve1 ∧ magLe (magAddOpt ve1 vez) ve2 ∧
        (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfAt st4 res vr ⋆
          MagAt err ve2 ⋆ H) m12) ?_ ?_
    · intro _ m12 ⟨ve2, ve1, hle1, hle2, hm12⟩; dsimp only [Blocks.get_here]; fsteps_straight
      exact hOk st4 vr ve2 m12 hwf4 hExt4 hlen4 ⟨vez, ve1, hcovZ, hle1, hle2⟩ hm12
    intro Jret hJret; fguard
    refine wp_mag_add_at hMagAdd (by fperm hm10) fun ve1 m11 hleE1 hm11 => ?_
    refine wp_mag_add_inplace hMagAdd (by fperm hm11) fun ve2 m12 hleE2 hm12 => ?_
    fsep_apply [magAt_to_slot (p := scrPtr + 80#64)] at hm12
    have h5 := arf_add_drop6 (m := m12) h112Le hcap58 hwfX1 hwfY1 (fperm% hm12)
    fsteps_straight; exact hJret m12 ⟨ve2, ve1, hleE1, hleE2, fperm% h5⟩
  · intro h0 hm10; subst h0; dsimp only
    refine wp_join0 (fun m10' =>
        (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m10') ?_ ?_
    · intro _ m10' hm10'; dsimp only [Blocks.get_here]; fsteps_straight
      exact hFail st4 m10' hwf4 hExt4 hlen4 hm10'
    intro Jret hJret; fguard
    have h4 := arf_add_drop6 (m := m10) h112Le hcap58 hwfX1 hwfY1 (fperm% hm10)
    fsteps_straight; exact hJret m10 (fperm% h4)

private theorem arf_add_alloc6_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr scrPtr : BitVec 64} {scrCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R) m)
    {kFail : Expr Val Cont rs}
    (hFail : ∀ sCur cCur m6,
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        region scrPtr scrCap ⋆ R) m6 → wp Γ Q X kFail m6)
    {kOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hOk : ∀ m6, 112 ≤ scrCap →
      (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆
        region (scrPtr + 112#64) (scrCap - 112) ⋆ R) m6 →
      wp Γ Q X (kOk (scrPtr, ()) (scrPtr + 24#64, ()) (scrPtr + 48#64, ())
        (scrPtr + 64#64, ()) (scrPtr + 80#64, ()) (scrPtr + 96#64, ())) m6) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, Arg.imm 24, ()) fun p1 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
        (Arg.var ctx, Arg.imm 24, ()) fun p2 =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
          (Arg.var ctx, Arg.imm 16, ()) fun p3 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
            (Arg.var ctx, Arg.imm 16, ()) fun p4 =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
              (Arg.var ctx, Arg.imm 16, ()) fun p5 =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
                (Arg.var ctx, Arg.imm 16, ()) fun p6 =>
                .group (sig := [[]]) (fun _ => .cons (fun _ => kFail) .nil) fun Js =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var p1.1, Arg.imm 0, ()) } fun c1 =>
                    .jnz (Arg.var c1.1) (.jump Js.1 ())
                      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                               args := (Arg.var p2.1, Arg.imm 0, ()) } fun c2 =>
                        .jnz (Arg.var c2.1) (.jump Js.1 ())
                          (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                   args := (Arg.var p3.1, Arg.imm 0, ()) } fun c3 =>
                            .jnz (Arg.var c3.1) (.jump Js.1 ())
                              (.let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                       args := (Arg.var p4.1, Arg.imm 0, ()) } fun c4 =>
                                .jnz (Arg.var c4.1) (.jump Js.1 ())
                                  (.let_ { sig := [i64, i64],
                                           code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                           args := (Arg.var p5.1, Arg.imm 0, ()) } fun c5 =>
                                    .jnz (Arg.var c5.1) (.jump Js.1 ())
                                      (.let_ { sig := [i64, i64],
                                               code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                               args := (Arg.var p6.1, Arg.imm 0, ()) } fun c6 =>
                                        .jnz (Arg.var c6.1) (.jump Js.1 ())
                                          (kOk p1 p2 p3 p4 p5 p6))))))) m := by
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := R) hm
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24)
    (by decide) (by decide) (by decide) ht0 fun p1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24)
    (by decide) (by decide) (by decide) ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16)
    (by decide) (by decide) (by decide) ht2 fun p3 ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16)
    (by decide) (by decide) (by decide) ht3 fun p4 ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16)
    (by decide) (by decide) (by decide) ht4 fun p5 ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16)
    (by decide) (by decide) (by decide) ht5 fun p6 ok6 m6 h6T h6F ht6 => ?_
  refine wp_join0_same (ok6 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht6
    exact hFail sCur cCur m6 hmF
  intro Jaf hJaf
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ := arf_add_ok6_nz h1T h2T h3T h4T h5T h6T
  fguard_split hp10, hp1Nz => exact hJaf (hn1 hp10)
  fguard_split hp20, hp2Nz => exact hJaf (hn2 hp20)
  fguard_split hp30, hp3Nz => exact hJaf (hn3 hp30)
  fguard_split hp40, hp4Nz => exact hJaf (hn4 hp40)
  fguard_split hp50, hp5Nz => exact hJaf (hn5 hp50)
  fguard_split hp60, hp6Nz => exact hJaf (hn6 hp60)
  have hok6T : ok6 = true :=
    arf_add_ok6_true hp1Nz hp2Nz hp3Nz hp4Nz hp5Nz hp6Nz h1F h2F h3F h4F h5F h6F
  obtain ⟨hok5T, hp6Eq, _⟩ := h6T hok6T; obtain ⟨hok4T, hp5Eq, _⟩ := h5T hok5T
  obtain ⟨hok3T, hp4Eq, _⟩ := h4T hok4T; obtain ⟨hok2T, hp3Eq, _⟩ := h3T hok3T
  obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T; obtain ⟨_, hp1Eq, _⟩ := h1T hok1T
  obtain ⟨u6, h112Le, hu6Eq, hm6⟩ := ht6
  have hu6 : u6 = 112 := hu6Eq hok6T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add, Nat.reduceAdd] at hp2Eq hp3Eq hp4Eq hp5Eq hp6Eq
  subst hu6; rcases hp1Eq.symm with rfl
  subst hp2Eq; subst hp3Eq; subst hp4Eq; subst hp5Eq; subst hp6Eq
  have hcarve := arf_add_carve6 (fperm% hm6 : (region scrPtr 112 ⋆ _) m6)
  exact hOk m6 h112Le (fperm% hcarve)

private theorem arf_add_free_after1 {st st1 : PoolState} {bx by_ lx ly : Nat}
    (hExt1 : st.Extends st1) (hfree : arfAddCost bx by_ ≤ st.freeLimbs)
    (hbx : lx ≤ bx) (hby : ly ≤ by_) (hlen1 : st1.len ≤ st.len + 2 * (lx + 1)) :
    2 * (ly + 1) ≤ st1.freeLimbs := by
  have := hExt1.2.2.1; unfold PoolState.freeLimbs at hfree ⊢; unfold arfAddCost at hfree; omega

private theorem arf_add_free_after2 {st st1 st2 : PoolState} {bx by_ lx ly : Nat}
    (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hfree : arfAddCost bx by_ ≤ st.freeLimbs)
    (hbx : lx ≤ bx) (hby : ly ≤ by_)
    (hlen1 : st1.len ≤ st.len + 2 * (lx + 1)) (hlen2 : st2.len ≤ st1.len + 2 * (ly + 1)) :
    6150 ≤ st2.freeLimbs ∧ ∀ la, la ≤ 1024 → 2 * (la + 1) ≤ st2.freeLimbs := by
  have := hExt1.2.2.1; have := hExt2.2.2.1
  unfold PoolState.freeLimbs at hfree ⊢; unfold arfAddCost at hfree
  exact ⟨by omega, fun la hla => by omega⟩

private theorem arf_add_free_after3 {st st1 st2 st3 : PoolState} {bx by_ lx ly lz : Nat}
    (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hfree : arfAddCost bx by_ ≤ st.freeLimbs)
    (hbx : lx ≤ bx) (hby : ly ≤ by_) (hlz : lz ≤ 3074)
    (hlen1 : st1.len ≤ st.len + 2 * (lx + 1)) (hlen2 : st2.len ≤ st1.len + 2 * (ly + 1))
    (hlen3 : st3.len ≤ st2.len + 6150) :
    2 * (lz + 1) ≤ st3.freeLimbs := by
  have := hExt1.2.2.1; have := hExt2.2.2.1; have := hExt3.2.2.1
  unfold PoolState.freeLimbs at hfree ⊢; unfold arfAddCost at hfree; omega

private theorem arf_add_len_ok3 {s0 s1 s2 s3 bx by_ lx ly la : Nat}
    (hbx : lx ≤ bx) (hby : ly ≤ by_) (hla : la ≤ 1024)
    (h1 : s1 ≤ s0 + 2 * (lx + 1)) (h2 : s2 ≤ s1 + 2 * (ly + 1))
    (h3 : s3 ≤ s2 + 2 * (la + 1)) :
    s3 ≤ s0 + arfAddCost bx by_ := by
  unfold arfAddCost; omega

private theorem arf_add_len_ok4 {s0 s1 s2 s3 s4 bx by_ lx ly lz : Nat}
    (hbx : lx ≤ bx) (hby : ly ≤ by_) (hlz : lz ≤ 3074)
    (h1 : s1 ≤ s0 + 2 * (lx + 1)) (h2 : s2 ≤ s1 + 2 * (ly + 1))
    (h3 : s3 ≤ s2 + 6150) (h4 : s4 ≤ s3 + 2 * (lz + 1)) :
    s4 ≤ s0 + arfAddCost bx by_ := by
  unfold arfAddCost; omega

private theorem arf_add_gap_diff {mxv myv : BitVec 64} {ae be : BitVec 64} {ba bb : Nat}
    (haelo : -arfExpBound ≤ ae.toInt) (haehi : ae.toInt ≤ arfExpBound)
    (hbelo : -arfExpBound ≤ be.toInt) (hbehi : be.toInt ≤ arfExpBound)
    (hba : ba ≤ 65536) (hbb : bb ≤ 65536) (hmyLe : myv.toInt ≤ mxv.toInt)
    (hmxEq : mxv.toInt = ae.toInt + (ba : Int)) (hmyEq : myv.toInt = be.toInt + (bb : Int)) :
    (mxv - myv).toNat = (mxv.toInt - myv.toInt).toNat := by
  have hgapI : (mxv - myv).toInt = mxv.toInt - myv.toInt :=
    bv64_toInt_sub_small (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
  have := (mxv - myv).toInt_eq_toNat_cond; unfold arfExpBound at *; omega

private theorem arf_add_sh_bounds {ae be : BitVec 64} {ba bb : Nat} {mxv myv prec' : BitVec 64}
    (hba : ba ≤ 65536) (hbb : bb ≤ 65536) (hprecLe : prec'.toNat ≤ arbPrecMax)
    (hmyLe : myv.toInt ≤ mxv.toInt)
    (hmxEq : mxv.toInt = ae.toInt + (ba : Int)) (hmyEq : myv.toInt = be.toInt + (bb : Int))
    (hgapN : (mxv - myv).toNat = (mxv.toInt - myv.toInt).toNat)
    (hgapLe : (mxv - myv).toNat ≤ (prec' + (4 : BitVec 64)).toNat) :
    (ae.toInt - be.toInt).toNat ≤ 131076 ∧ (be.toInt - ae.toInt).toNat ≤ 65536 := by
  have hp4N : (prec' + (4 : BitVec 64)).toNat = prec'.toNat + 4 := by
    rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by unfold arbPrecMax at hprecLe; omega)]
  rw [hgapN, hp4N] at hgapLe; unfold arbPrecMax at hprecLe; omega

theorem arf_add_err_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hSet : Γ.Has "arf_set" arfSetSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec)
    (hBiAdd : Γ.Has "bi_add" biAddSpec) :
    ∀ xs m Q X, arfAddErrSpec xs m Q X → Func.wp Γ arf_add_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, hscrPos, hscrFit, hbx, hby,
      ⟨hprecMax, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_add_err, arf_add_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hmXYu⟩ := arfAt_unpack (fperm% hmXu : (ArfAt st y vy ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hmXYu)
  have hldx1 : loadVal m i64 (x + 8#64) = some xe := loadVal_cell64 (fperm% hmXYu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (fperm% hmXYu)
  have hldy0 : loadVal m i64 y = some ym := loadVal_cell64 (fperm% hmXYu)
  have hldy1 : loadVal m i64 (y + 8#64) = some ye := loadVal_cell64 (fperm% hmXYu)
  have hldy2 : loadVal m i64 (y + 16#64) = some ysp := loadVal_cell64 (fperm% hmXYu)
  fsteps_straight; refine ⟨poolPtr, loadVal_cell64 (fperm% hmXYu), ?_⟩
  have doNan : wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arf_nan" (Arg.var res, ()) fun _ =>
      Expr.call (as := [i64]) (bs := []) "mag_inf" (Arg.var err, ()) fun _ =>
        .ret (Arg.imm 1#64, ())) m := by
    refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxAt ctx st scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
      hwf, fperm% hm, fun m1 hm1 => ?_⟩
    dsimp only
    refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
    refine ⟨ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res .nan ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
      fperm% hm1, fun m2 hm2 => ?_⟩
    dsimp only; fsteps_straight
    exact (hQ 1#64 st .nan none m2 (Or.inr rfl) hwf (PoolState.Extends.refl st)
      (Nat.le_add_right _ _)).1 rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm2)
  -- 1. NaN check
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; exact doNan
  intro Jnan hJnan
  refine ⟨xsp, hldx2, ?_⟩
  fguard_split hxN => exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine ⟨ysp, hldy2, ?_⟩
  fguard_split hyN => exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  -- 2. Infinite check
  refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine wp_join0_same True ?_ ?_
      · intro _ _; dsimp only [Blocks.get_here]
        refine wp_join0 (fun m1 => ∃ vr : ArfVal,
            (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
              ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
        · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]
          refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
          refine ⟨ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆
              ArfAt st x vx ⋆ ArfAt st y vy ⋆ R,
            fperm% hm1, fun m2 hm2 => ?_⟩
          dsimp only; fsteps_straight
          exact (hQ 1#64 st vr none m2 (Or.inr rfl) hwf (PoolState.Extends.refl st)
            (Nat.le_add_right _ _)).1 rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm2)
        intro Jfin hJfin
        refine ⟨xsp, hldx2, ?_⟩; fguard_split _ _
        · refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨st, vx, ArbCtxAt ctx st scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st y vy ⋆ R,
            hwf, fperm% hm, fun m1 hm1 => by
              dsimp only; fsteps_straight; exact hJfin m1 ⟨vx, fperm% hm1⟩⟩
        · refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨st, vy, ArbCtxAt ctx st scrPtr scrCap ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ R,
            hwf, fperm% hm, fun m1 hm1 => by
              dsimp only; fsteps_straight; exact hJfin m1 ⟨vy, fperm% hm1⟩⟩
      intro J2 hJ2
      refine ⟨xsp, hldx2, ?_⟩; fguard_split _ _
      · refine ⟨ysp, hldy2, ?_⟩; fguard_split _ _
        · exact doNan
        · fsteps_straight; exact hJ2 trivial
      · fsteps_straight; exact hJ2 trivial
    intro J1 hJ1
    refine ⟨xsp, hldx2, ?_⟩; fguard_split _ _
    · refine ⟨ysp, hldy2, ?_⟩; fguard_split _ _
      · exact doNan
      · fsteps_straight; exact hJ1 trivial
    · fsteps_straight; exact hJ1 trivial
  intro Jinf hJinf
  refine ⟨xsp, hldx2, ?_⟩; fguard_split hxNF, hxF => exact hJinf (Or.inl hxNF)
  refine ⟨ysp, hldy2, ?_⟩; fguard_split hyNF, hyF => exact hJinf (Or.inr hyNF)
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩ := hwfY
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal zx xe.toInt)) :=
    ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩
  have hwfY : ArfWord.Wf st ym ye ysp (.finite (dyadicVal zy ye.toInt)) :=
    ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩
  have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
  have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
  -- 3. Zero shortcuts
  refine ⟨xm, hldx0, ?_⟩
  fguard_split hx0 hxNz
  · have hzx0 : zx = 0 := (BigInt.Denotes.eq_one_iff hdx).mp hx0
    refine ⟨ym, hldy0, ye, hldy1, ?_⟩
    exact arf_add_zero_wp hRound hwf hcap58 hdy (by omega) hfree (by fperm hmU)
      (fun _ _ hqx hqy => by cases hqx; cases hqy; rw [hzx0, dyadicVal_zero_mant, Rat.zero_add]) hQ
  refine ⟨ym, hldy0, ?_⟩
  fguard_split hy0 hyNz
  · have hzy0 : zy = 0 := (BigInt.Denotes.eq_one_iff hdy).mp hy0
    refine ⟨xm, hldx0, xe, hldx1, ?_⟩
    exact arf_add_zero_wp hRound hwf hcap58 hdx (by omega) hfree (by fperm hmU)
      (fun _ _ hqx hqy => by cases hqx; cases hqy; rw [hzy0, dyadicVal_zero_mant, Rat.add_zero]) hQ
  -- 4. Main path
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  let yCells := cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp
  fjoin_vars (inv := fun prec' m1 =>
    m = m1 ∧ prec'.toNat = max 1 prec.toNat ∧ prec'.toNat ≤ arbPrecMax); rotate_left
  · fguard_split hp0 hpNz
    · fsteps_straight
      exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide, by unfold arbPrecMax; decide⟩
    · fsteps_straight
      exact hJ prec m ⟨rfl, by have := bv64_ne_zero_toNat_pos hpNz; omega, hprecMax⟩
  rintro ⟨rfl, hprecEq, hprecLe⟩
  fsteps_straight; refine ⟨scrPtr, loadVal_cell64 (fperm% hmXYu),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (fperm% hmXYu), ?_⟩
  have hfailRet : ∀ (stF : PoolState) (sCur cCur : BitVec 64) (mF : Mem 64),
      stF.Wf → st.Extends stF → stF.len ≤ st.len + arfAddCost bx by_ →
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
        xCells ⋆ yCells ⋆ R) mF →
      storeOk mF i64 (ctx + 8#64) ∧
      storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun stF sCur cCur mF hwfF hExtF hlenF hmF => by
    obtain ⟨h1, h2, hctx⟩ := arf_add_restore_repack (m := mF) hcap58 hExtF hwfX hwfY
      (fperm% [xCells, yCells] hmF)
    exact ⟨h1, h2, (hQ 0#64 stF .nan none _ (Or.inl rfl) hwfF hExtF hlenF).2 rfl (fperm% hctx)⟩
  refine arf_add_alloc6_wp (m := m) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆
      xCells ⋆ yCells ⋆ R) hAlloc hcap58 hscrPos hscrFit (fperm% [xCells, yCells] hmXYu)
    (fun sCur cCur m6 hmF => by
      fsteps_straight; exact hfailRet st sCur cCur m6 hwf (PoolState.Extends.refl st)
        (Nat.le_add_right _ _) (fperm% hmF))
    fun m6 h112Le hm6 => ?_
  clear hm hmU hmXu hmXYu doNan hJnan hJinf
  dsimp only
  let x1P := scrPtr; let y1P := scrPtr + 24#64
  let exP := scrPtr + 48#64; let eyP := scrPtr + 64#64
  let ezP := scrPtr + 80#64; let ymP := scrPtr + 96#64
  let HdrTail := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆
    region (scrPtr + 112#64) (scrCap - 112) ⋆ xCells ⋆ yCells ⋆ R
  have hmSlots : (BiPool.At poolPtr st ⋆ ArfSlot x1P ⋆ ArfSlot y1P ⋆ MagSlot exP ⋆
      MagSlot eyP ⋆ MagSlot ezP ⋆ MagSlot ymP ⋆ ArfSlot res ⋆ MagSlot err ⋆ HdrTail) m6 :=
    fperm% [HdrTail, x1P, y1P, exP, eyP, ezP, ymP] hm6
  -- 5. Compute `p2 = min(prec' + 32, 65536)` and round `x1, y1`
  rw [wp_let_add_eq]; dsimp only [lift2, Arg.val]
  fjoin_vars (inv := fun p2 mP => m6 = mP ∧ 1 ≤ p2.toNat ∧ p2.toNat ≤ arbPrecMax); rotate_left
  · have hp32N : (prec' + 32#64).toNat = prec'.toNat + 32 := by
      rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by unfold arbPrecMax at hprecLe; omega)]
    fguard_split hgt hle
    · fsteps_straight; exact hJ 65536#64 m6 ⟨rfl, by decide, by unfold arbPrecMax; decide⟩
    · fsteps_straight; exact hJ (prec' + 32#64) m6 ⟨rfl, by omega, Nat.le_trans hle (by decide)⟩
  rintro ⟨rfl, hp2Pos, hp2Le⟩
  have hp2Lim : (max 1 p2.toNat + 63) / 64 ≤ 1024 := by unfold arbPrecMax at hp2Le; omega
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      stF.len ≤ st.len + arfAddCost bx by_ ∧
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆ BiPool.At poolPtr stF ⋆
        region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ yCells ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hlenF, hmF⟩; dsimp only [Blocks.get_here]; fsteps_straight
    exact hfailRet stF _ _ mF hwfF hExtF hlenF hmF
  intro JrFail hJrFail
  fsteps_straight
  refine ⟨xm, loadVal_cell64 (fperm% [HdrTail, xCells] hmSlots),
    xe, loadVal_cell64 (fperm% [HdrTail, xCells] hmSlots), ?_⟩
  refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, by unfold arfAddCost at hfree; omega,
    fperm% hmSlots, fun rc1 st1 vx1 vex m7 _ hwf1 hExt1 hlen1 => ?_⟩
  constructor
  · intro h1 hcovX hlimX1 hm7; subst h1; dsimp only; fguard
    obtain ⟨x1m, x1e, x1sp, hwfX1, hm7u⟩ :=
      arfAt_unpack (fperm% hm7 : (ArfAt st1 x1P vx1 ⋆ _) m7)
    have hldx10_7 : loadVal m7 i64 x1P = some x1m := loadVal_cell64 (fperm% hm7u)
    fsteps_straight
    refine ⟨ym, loadVal_cell64 (fperm% [HdrTail, yCells] hm7u),
      ye, loadVal_cell64 (fperm% [HdrTail, yCells] hm7u), ?_⟩
    refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, zy, _, hwf1, BigInt.Denotes.mono hExt1 hdy,
      arf_add_free_after1 hExt1 hfree hbxLe hbyLe hlen1,
      fperm% hm7u, fun rc2 st2 vy1 vey m8 _ hwf2 hExt2 hlen2 => ?_⟩
    constructor
    · intro h1 hcovY hlimY1 hm8; subst h1; dsimp only; fguard
      have hldx10 : loadVal m8 i64 x1P = some x1m := loadVal_cell64 (fperm% hm8)
      have hldx11 : loadVal m8 i64 (x1P + 8#64) = some x1e := loadVal_cell64 (fperm% hm8)
      have hldx12 : loadVal m8 i64 (x1P + 16#64) = some x1sp := loadVal_cell64 (fperm% hm8)
      obtain ⟨y1m, y1e, y1sp, hwfY1, hm8u⟩ :=
        arfAt_unpack (fperm% hm8 : (ArfAt st2 y1P vy1 ⋆ _) m8)
      have hldy10 : loadVal m8 i64 y1P = some y1m := loadVal_cell64 (fperm% hm8u)
      have hldy11 : loadVal m8 i64 (y1P + 8#64) = some y1e := loadVal_cell64 (fperm% hm8u)
      have hldy12 : loadVal m8 i64 (y1P + 16#64) = some y1sp := loadVal_cell64 (fperm% hm8u)
      let x1Cells := cell64 x1P x1m ⋆ cell64 (x1P + 8#64) x1e ⋆ cell64 (x1P + 16#64) x1sp
      let y1Cells := cell64 y1P y1m ⋆ cell64 (y1P + 8#64) y1e ⋆ cell64 (y1P + 16#64) y1sp
      have hm8p : (BiPool.At poolPtr st2 ⋆ x1Cells ⋆ y1Cells ⋆ MagAt exP vex ⋆ MagAt eyP vey ⋆
          MagSlot ezP ⋆ MagSlot ymP ⋆ ArfSlot res ⋆ MagSlot err ⋆ HdrTail) m8 :=
        fperm% [x1Cells, y1Cells, HdrTail, x1P, y1P, exP, eyP, ezP, ymP, xCells, yCells] hm8u
      clear hm6 hmSlots hm7 hm7u hm8 hm8u
      -- 6. Non-finite `x1` or `y1` -> `nan, inf`
      refine wp_join0_same (x1sp ≠ 0#64 ∨ y1sp ≠ 0#64) ?_ ?_
      · intro _ _; dsimp only [Blocks.get_here]
        refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, BiPool.At poolPtr st2 ⋆ x1Cells ⋆ y1Cells ⋆ MagAt exP vex ⋆ MagAt eyP vey ⋆
            MagSlot ezP ⋆ MagSlot ymP ⋆ MagSlot err ⋆ HdrTail,
          hwf2, fperm% hm8p, fun m8a hm8a => ?_⟩
        dsimp only
        refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
        refine ⟨BiPool.At poolPtr st2 ⋆ x1Cells ⋆ y1Cells ⋆ MagAt exP vex ⋆ MagAt eyP vey ⋆
            MagSlot ezP ⋆ MagSlot ymP ⋆ ArfAt st2 res .nan ⋆ HdrTail,
          fperm% hm8a, fun m8b hm8b => ?_⟩
        dsimp only
        have h4 := arf_add_drop6 (m := m8b) h112Le hcap58 hwfX1 hwfY1
          (fperm% [x1Cells, y1Cells, x1P, y1P, exP, eyP, ezP, ymP, HdrTail] hm8b)
        obtain ⟨hok1, hok2, hctxF⟩ := arf_add_restore_repack (m := m8b)
          (P := ArfAt st2 res .nan ⋆ MagAt err none ⋆ R) hcap58
          (PoolState.Extends.trans hExt1 hExt2) hwfX hwfY (fperm% [xCells, yCells] h4)
        fsteps_straight; refine ⟨hok1, hok2, ?_⟩; dsimp only [lift2, Arg.val]
        exact (hQ 1#64 st2 .nan none _ (Or.inr rfl) hwf2
          (PoolState.Extends.trans hExt1 hExt2) (by dsimp only; unfold arfAddCost; omega)).1 rfl
          (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hctxF)
      intro Jnf hJnf
      refine ⟨x1sp, hldx12, ?_⟩; fguard_split h1nf, h1f => exact hJnf (Or.inl h1nf)
      refine ⟨y1sp, hldy12, ?_⟩; fguard_split h2nf, h2f => exact hJnf (Or.inr h2nf)
      obtain ⟨qx1, rfl⟩ := (arfWord_wf_finite_iff hwfX1).mp h1f
      obtain ⟨qy1, rfl⟩ := (arfWord_wf_finite_iff hwfY1).mp h2f
      obtain ⟨hx1sp, zx1, hdx1, hzx1_0, hx1lo, hx1hi, rfl⟩ := hwfX1
      obtain ⟨hy1sp, zy1, hdy1, hzy1_0, hy1lo, hy1hi, rfl⟩ := hwfY1
      have hwfX1 : ArfWord.Wf st1 x1m x1e x1sp (.finite (dyadicVal zx1 x1e.toInt)) :=
        ⟨hx1sp, zx1, hdx1, hzx1_0, hx1lo, hx1hi, rfl⟩
      have hwfY1 : ArfWord.Wf st2 y1m y1e y1sp (.finite (dyadicVal zy1 y1e.toInt)) :=
        ⟨hy1sp, zy1, hdy1, hzy1_0, hy1lo, hy1hi, rfl⟩
      have hlimX1' : biLimbs zx1 ≤ 1024 := by
        have := arfLimbsLe_extract hlimX1 hldx10_7 hdx1; omega
      have hlimY1' : biLimbs zy1 ≤ 1024 := by
        have := arfLimbsLe_extract hlimY1 hldy10 hdy1; omega
      have hblx1Le : natBitLen zx1.natAbs ≤ 65536 := by
        have := natBitLen_le_64_mul_biLimbs zx1; omega
      have hbly1Le : natBitLen zy1.natAbs ≤ 65536 := by
        have := natBitLen_le_64_mul_biLimbs zy1; omega
      have hdx1_2 := BigInt.Denotes.mono hExt2 hdx1
      fsteps_straight; refine ⟨x1m, hldx10, ?_⟩; fcall! hBitlen
      fsteps_straight; refine ⟨y1m, hldy10, ?_⟩; fcall! hBitlen
      fsteps_straight; refine ⟨x1e, hldx11, y1e, hldy11, ?_⟩
      have hmxI := arf_exp_add_bl_toInt hx1lo hx1hi (Nat.lt_of_le_of_lt hblx1Le (by decide))
      have hmyI := arf_exp_add_bl_toInt hy1lo hy1hi (Nat.lt_of_le_of_lt hbly1Le (by decide))
      -- 7. Order `(px, py)` so `my <= mx`
      fsteps_straight
      fjoin_vars (inv := fun px py mxv myv m9 =>
        m8 = m9 ∧ myv.toInt ≤ mxv.toInt ∧
        ∃ (za zb : Int) (am ae bm be : BitVec 64),
          BigInt.Denotes st2 am za ∧ BigInt.Denotes st2 bm zb ∧
          biLimbs za ≤ 1024 ∧ biLimbs zb ≤ 1024 ∧
          -arfExpBound ≤ ae.toInt ∧ ae.toInt ≤ arfExpBound ∧
          -arfExpBound ≤ be.toInt ∧ be.toInt ≤ arfExpBound ∧
          mxv.toInt = ae.toInt + (natBitLen za.natAbs : Int) ∧
          myv.toInt = be.toInt + (natBitLen zb.natAbs : Int) ∧
          ((px = x1P ∧ py = y1P ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e ∧
            dyadicVal za ae.toInt = dyadicVal zx1 x1e.toInt ∧
            dyadicVal zb be.toInt = dyadicVal zy1 y1e.toInt) ∨
           (px = y1P ∧ py = x1P ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e ∧
            dyadicVal za ae.toInt = dyadicVal zy1 y1e.toInt ∧
            dyadicVal zb be.toInt = dyadicVal zx1 x1e.toInt))); rotate_left
      · fguard_split hlt hge
        · rw [bv_slt_true_iff] at hlt
          fsteps_straight; exact hJ y1P x1P _ _ m8 ⟨rfl, by omega, zy1, zx1, y1m, y1e, x1m, x1e,
            hdy1, hdx1_2, hlimY1', hlimX1', hy1lo, hy1hi, hx1lo, hx1hi, hmyI, hmxI,
            Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · rw [bv_slt_false_iff] at hge
          fsteps_straight; exact hJ x1P y1P _ _ m8 ⟨rfl, hge, zx1, zy1, x1m, x1e, y1m, y1e,
            hdx1_2, hdy1, hlimX1', hlimY1', hx1lo, hx1hi, hy1lo, hy1hi, hmxI, hmyI,
            Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rintro ⟨rfl, hmyLeMx, za, zb, am, ae, bm, be, hda, hdb, hlimA, hlimB,
        haelo, haehi, hbelo, hbehi, hmxEq, hmyEq, hpair⟩
      have hpairShort : (px = x1P ∧ py = y1P ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e) ∨
          (px = y1P ∧ py = x1P ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e) :=
        hpair.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
          (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      have hldAB : ∀ {P : Mem 64 → Prop} {mX : Mem 64}, (x1Cells ⋆ y1Cells ⋆ P) mX →
          loadVal mX i64 px = some am ∧ loadVal mX i64 (px + 8#64) = some ae ∧
          loadVal mX i64 py = some bm ∧ loadVal mX i64 (py + 8#64) = some be := fun {P} {mX} hmX =>
        arf_add_swap_loads (x1sp := x1sp) (y1sp := y1sp) (P := P) hpairShort
          (fperm% [x1Cells, y1Cells] hmX)
      have hblA : natBitLen za.natAbs ≤ 65536 :=
        Nat.le_trans (natBitLen_le_64_mul_biLimbs za) (Nat.mul_le_mul_left 64 hlimA)
      have hblB : natBitLen zb.natAbs ≤ 65536 :=
        Nat.le_trans (natBitLen_le_64_mul_biLimbs zb) (Nat.mul_le_mul_left 64 hlimB)
      have hgapN := arf_add_gap_diff haelo haehi hbelo hbehi hblA hblB hmyLeMx hmxEq hmyEq
      have ⟨hfree2, hfree2A⟩ := arf_add_free_after2 hExt1 hExt2 hfree hbxLe hbyLe hlen1 hlen2
      -- 8. Large gap vs small gap
      let HdrRest := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆ xCells ⋆ yCells ⋆ R
      fguard_split hgapGt hgapLe
      · obtain ⟨hla0, hla1, _, _⟩ := hldAB (mX := m8) (fperm% hm8p)
        fsteps_straight; refine ⟨am, hla0, ae, hla1, ?_⟩
        refine arf_add_large_gap_wp (H := HdrRest) (vex := vex) (vey := vey) (be := be)
          hRound hGetMag hMagAdd h112Le hcap58 hwf2 hExt2 hwfX1 hwfY1
          hda (hfree2A _ hlimA)
          (hpair.imp (fun h => ⟨h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
            (fun h => ⟨h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩))
          (fperm% [x1Cells, y1Cells, x1P, y1P, exP, eyP, ezP, ymP, HdrTail, HdrRest] hm8p)
          (fun st3 m9 hwf3 hExt3 hlen3 hm9 =>
            hfailRet st3 (scrPtr + 112#64) (BitVec.ofNat 64 (scrCap - 112)) m9 hwf3
              (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3))
              (arf_add_len_ok3 hbxLe hbyLe hlimA hlen1 hlen2 hlen3) (fperm% [HdrRest] hm9))
          (fun st3 vr ve3 m13 hwf3 hExt3 hlen3 ⟨vez, vym, ve1, ve2, hcovZ, hleYm, hleE1, hleE2,
              hleE3⟩ h13c => by
            have hExt13 := PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3)
            obtain ⟨hok1, hok2, hctxF⟩ := arf_add_restore_repack (m := m13)
              (P := ArfAt st3 res vr ⋆ MagAt err ve3 ⋆ R) hcap58 hExt13 hwfX hwfY
              (fperm% [HdrRest, xCells, yCells] h13c)
            refine ⟨hok1, hok2, (hQ 1#64 st3 vr ve3 _ (Or.inr rfl) hwf3 hExt13
              (arf_add_len_ok3 hbxLe hbyLe hlimA hlen1 hlen2 hlen3)).1 rfl
              (fun qx' qy' hqx hqy _ => ?_) (fperm% hctxF)⟩
            cases hqx; cases hqy
            rcases hpair with ⟨_, _, _, _, _, _, ha, hb⟩ | ⟨_, _, _, _, _, _, ha, hb⟩
            · exact arf_add_err_combine_swap (swapped := false)
                hcovX hcovY hcovZ hleYm hleE1 hleE2 hleE3 ⟨ha, hb⟩
            · exact arf_add_err_combine_swap (swapped := true)
                hcovX hcovY hcovZ hleYm hleE1 hleE2 hleE3 ⟨ha, hb⟩)
      -- Small gap: aligned shift + `bi_add` + final round + 2 `mag_add`s
      have ⟨hshL, hshR⟩ := arf_add_sh_bounds hblA hblB hprecLe hmyLeMx hmxEq hmyEq hgapN hgapLe
      let R8 := x1Cells ⋆ y1Cells ⋆ MagAt exP vex ⋆ MagAt eyP vey ⋆ MagSlot ezP ⋆ MagSlot ymP ⋆
        ArfSlot res ⋆ MagSlot err ⋆ HdrTail
      rw [wp_let_sext_eq]
      fjoin_vars (inv := fun sm se m9 =>
        ∃ (st3 : PoolState) (zsm : Int), st3.Wf ∧ st2.Extends st3 ∧ st3.len ≤ st2.len + 6150 ∧
          BigInt.Denotes st3 sm zsm ∧ biLimbs zsm ≤ 3074 ∧
          dyadicVal zsm se.toInt = dyadicVal zx1 x1e.toInt + dyadicVal zy1 y1e.toInt ∧
          (BiPool.At poolPtr st3 ⋆ R8) m9); rotate_left
      · obtain ⟨hla0, hla1, hlb0, hlb1⟩ := hldAB (mX := m8) (fperm% hm8p)
        have hscr2 : 8192 ≤ st2.scratch.length := by
          rw [hExt2.2.2.2.1, hExt1.2.2.2.1]; exact hscr
        have hsumPair : dyadicVal za ae.toInt + dyadicVal zb be.toInt =
            dyadicVal zx1 x1e.toInt + dyadicVal zy1 y1e.toInt := by
          rcases hpair with ⟨_, _, _, _, _, _, ha, hb⟩ | ⟨_, _, _, _, _, _, ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Rat.add_comm]
        have hdropFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st2.Extends stF →
            stF.len ≤ st2.len → (BiPool.At poolPtr stF ⋆ R8) mF →
            storeOk mF i64 (ctx + 8#64) ∧
            storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
            Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
              (BitVec.ofNat 64 scrCap)) := fun stF mF hwfF hExtF hlenF hmF => by
          have h4 := arf_add_drop6 (m := mF) h112Le hcap58 hwfX1 hwfY1
            (fperm% [R8, x1Cells, y1Cells, x1P, y1P, exP, eyP, ezP, ymP, HdrTail] hmF)
          exact hfailRet stF (scrPtr + 112#64) (BitVec.ofNat 64 (scrCap - 112)) mF hwfF
            (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExtF))
            (arf_add_len_ok3 hbxLe hbyLe (Nat.zero_le 1024) hlen1 hlen2
              (Nat.le_trans hlenF (Nat.le_add_right _ _))) (fperm% [xCells, yCells] h4)
        have hm8R : (BiPool.At poolPtr st2 ⋆ R8) m8 := fperm% [R8] hm8p
        have hldR8 : ∀ {st' : PoolState} {m' : Mem 64}, (BiPool.At poolPtr st' ⋆ R8) m' →
            loadVal m' i64 px = some am ∧ loadVal m' i64 (px + 8#64) = some ae ∧
            loadVal m' i64 py = some bm ∧ loadVal m' i64 (py + 8#64) = some be :=
          fun {st'} {m'} hm' => hldAB (P := BiPool.At poolPtr st' ⋆ MagAt exP vex ⋆
            MagAt eyP vey ⋆ MagSlot ezP ⋆ MagSlot ymP ⋆ ArfSlot res ⋆ MagSlot err ⋆ HdrTail)
            (mX := m') (fperm% [R8] hm')
        fsteps_straight; refine ⟨ae, hla1, be, hlb1, ?_⟩
        fguard_split hge hlt
        · rw [bv_sle_true_iff] at hge
          refine ⟨ae, hla1, be, hlb1, am, hla0, ?_⟩
          refine arf_add_align_sum_wp (R := R8) hShl hBiAdd hwf2 hda hdb hlimA hlimB
            haelo haehi hbelo hbehi hge hshL hfree2 hscr2 hm8R
            (fun hm' => (hldR8 hm').2.2.1) (fun hm' => (hldR8 hm').2.2.2)
            (fun stF mF hwfF hExtF hlenF hmF => by
              fsteps_straight; exact hdropFail stF mF hwfF hExtF hlenF hmF)
            (fun sm st3 zsm m3 hwf3 hExt3 hlen3 hdenSm hlimSm hsum hm3 => by
              fsteps_straight; exact hJ sm be m3 ⟨st3, zsm, hwf3, hExt3, hlen3, hdenSm, hlimSm,
                hsum.trans hsumPair, hm3⟩)
        · rw [bv_sle_false_iff] at hlt
          refine ⟨be, hlb1, ae, hla1, bm, hlb0, ?_⟩
          refine arf_add_align_sum_right_wp (R := R8) hShl hBiAdd hwf2 hda hdb hlimA hlimB
            haelo haehi hbelo hbehi hlt hshR hfree2 hscr2 hm8R
            (fun hm' => (hldR8 hm').1) (fun hm' => (hldR8 hm').2.1)
            (fun stF mF hwfF hExtF hlenF hmF => by
              fsteps_straight; exact hdropFail stF mF hwfF hExtF hlenF hmF)
            (fun sm st3 zsm m3 hwf3 hExt3 hlen3 hdenSm hlimSm hsum hm3 => by
              fsteps_straight; exact hJ sm ae m3 ⟨st3, zsm, hwf3, hExt3, hlen3, hdenSm, hlimSm,
                hsum.trans hsumPair, hm3⟩)
      rintro ⟨st3, zsm, hwf3, hExt3, hlen3, hdenSm, hlimSm, hsumEq, hm9⟩
      fguard_split h0 => exact absurd h0 (BigInt.Denotes.ne_zero hdenSm)
      refine arf_add_small_tail_wp (H := HdrRest) (vex := vex) (vey := vey)
        hRound hMagAdd h112Le hcap58 hwf3 hwfX1 hwfY1 hdenSm
        (arf_add_free_after3 hExt1 hExt2 hExt3 hfree hbxLe hbyLe hlimSm hlen1 hlen2 hlen3)
        (fperm% [R8, x1Cells, y1Cells, x1P, y1P, exP, eyP, ezP, ymP, HdrTail, HdrRest] hm9)
        (fun st4 vr ve2 m12 hwf4 hExt4 hlen4 ⟨vez, ve1, hcovZ, hle1, hle2⟩ hm12 => by
          have hExtAll := PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
            (PoolState.Extends.trans hExt3 hExt4))
          obtain ⟨hok1, hok2, hctxF⟩ := arf_add_restore_repack (m := m12)
            (P := ArfAt st4 res vr ⋆ MagAt err ve2 ⋆ R) hcap58 hExtAll hwfX hwfY
            (fperm% [HdrRest, xCells, yCells] hm12)
          refine ⟨hok1, hok2, (hQ 1#64 st4 vr ve2 _ (Or.inr rfl) hwf4 hExtAll
            (arf_add_len_ok4 hbxLe hbyLe hlimSm hlen1 hlen2 hlen3 hlen4)).1 rfl
            (fun qx' qy' hqx hqy _ => ?_) (fperm% hctxF)⟩
          cases hqx; cases hqy; rw [hsumEq] at hcovZ
          exact arfRatErrCovers_combine3 hcovX hcovY hcovZ hle1 hle2)
        (fun st4 m10 hwf4 hExt4 hlen4 hm10 =>
          hfailRet st4 (scrPtr + 112#64) (BitVec.ofNat 64 (scrCap - 112)) m10 hwf4
            (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
              (PoolState.Extends.trans hExt3 hExt4)))
            (arf_add_len_ok4 hbxLe hbyLe hlimSm hlen1 hlen2 hlen3 hlen4) (fperm% [HdrRest] hm10))
    · intro h0 hm8; subst h0; dsimp only; fguard; fsteps_straight
      have h4 := arf_add_drop1_collapse6 (m := m8) h112Le hcap58 hExt2 hwfX1 (fperm% hm8)
      exact hJrFail m8 ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2,
        arf_add_len_ok3 hbxLe hbyLe (Nat.zero_le 1024) hlen1 hlen2 (Nat.le_add_right _ _),
        fperm% [xCells, yCells] h4⟩
  · intro h0 hm7; subst h0; dsimp only; fguard; fsteps_straight
    have h4 := arf_add_collapse6 (m := m7) h112Le hcap58 (fperm% hm7)
    exact hJrFail m7 ⟨st1, hwf1, hExt1,
      arf_add_len_ok3 hbxLe hbyLe (Nat.zero_le 1024) hlen1 (Nat.le_add_right _ _)
        (Nat.le_add_right _ _), fperm% [xCells, yCells] h4⟩

end

end LeanQbe.T.Examples.Flint.Proofs
