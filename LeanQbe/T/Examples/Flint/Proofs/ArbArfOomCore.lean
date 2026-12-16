/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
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
# Unbudgeted OOM, Read-Snapshot, & Aliasing WP Proofs for `arf` Core (`Proofs/ArbArfOomCore.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `14` read-snapshot, aliasing-safe, and unbudgeted OOM `arf_*` contracts:
* Read-snapshot predicates & bounds: `arf_is_zero`, `arf_is_finite`, `arf_is_nan`, `arf_sgn`,
  `arf_get_mag`, `arf_get_mag_lower`, `arf_cmp_abs_mag`
* Aliasing-safe & OOM operations: `arf_set`, `arf_neg`, `arf_abs`, `arf_set_si`,
  `arf_set_round_fmpz_err`, `arf_cmp`, `arf_get_si_floor`.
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
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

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

/-! ## Private Shared Helpers -/

private def arfIsFinWordOom : ArfVal → BitVec 64
  | .finite _ => 1#64
  | _ => 0#64

private def ArfUnaryCells (res x xm xe xsp : BitVec 64) : Mem 64 → Prop :=
  if res = x then cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  else ArfSlot res ⋆ cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp

private theorem arfUnaryPre_to_cells {st : PoolState} {res x : BitVec 64} {vx : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfUnaryPre st res x vx ⋆ R) m) :
    ∃ xm xe xsp : BitVec 64,
      ArfWord.Wf st xm xe xsp vx ∧ (ArfUnaryCells res x xm xe xsp ⋆ R) m := by
  unfold ArfUnaryPre at hm; unfold ArfUnaryCells
  by_cases heq : res = x
  · simp only [heq, ↓reduceIte] at hm ⊢
    obtain ⟨xm, xe, xsp, hwf, hmu⟩ := arfAt_unpack hm
    exact ⟨xm, xe, xsp, hwf, fperm% hmu⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    obtain ⟨xm, xe, xsp, hwf, hmu⟩ := arfAt_unpack (fperm% hm : (ArfAt st x vx ⋆ _) m)
    exact ⟨xm, xe, xsp, hwf, fperm% hmu⟩

private theorem arfUnaryCells_loads {res x xm xe xsp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfUnaryCells res x xm xe xsp ⋆ R) m) :
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 (x + 16#64) = some xsp := by
  unfold ArfUnaryCells at hm
  by_cases heq : res = x
  · simp only [heq, ↓reduceIte] at hm
    exact ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm)⟩
  · simp only [heq, ↓reduceIte] at hm
    exact ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm)⟩

private theorem arfUnaryCells_to_slot_rest {st : PoolState} {res x xm xe xsp : BitVec 64}
    {vx : ArfVal} (hwf : ArfWord.Wf st xm xe xsp vx) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfUnaryCells res x xm xe xsp ⋆ R) m) :
    (ArfSlot res ⋆ ArfUnaryRest st res x vx ⋆ R) m := by
  unfold ArfUnaryCells at hm; unfold ArfUnaryRest
  by_cases heq : res = x
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have hp := arfAt_pack hwf (fperm% hm :
      (cell64 res xm ⋆ cell64 (res + 8#64) xe ⋆ cell64 (res + 16#64) xsp ⋆ R) m)
    have hs := sep_mono (P' := ArfSlot res) (fun _ h => arfAt_to_slot h) hp
    fperm hs
  · simp only [heq, ↓reduceIte] at hm ⊢
    have hp := arfAt_pack hwf (fperm% hm :
      (cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ (ArfSlot res ⋆ R)) m)
    fperm hp

private theorem arfUnaryCells_store_seq {st' : PoolState} {res x xm xe xsp nm newSpec : BitVec 64}
    {vx vr : ArfVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfUnaryCells res x xm xe xsp ⋆ R) m) :
    storeOk m i64 res ∧
    loadVal (storeMem m i64 res nm) i64 (x + 8#64) = some xe ∧
    storeOk (storeMem m i64 res nm) i64 (res + 8#64) ∧
    loadVal (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe) i64 (x + 16#64) = some xsp ∧
    storeOk (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe) i64 (res + 16#64) ∧
    (ArfWord.Wf st' nm xe newSpec vr → ArfWord.Wf st' xm xe xsp vx →
      (ArfAt st' res vr ⋆ ArfUnaryRest st' res x vx ⋆ R)
        (storeMem (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe)
          i64 (res + 16#64) newSpec)) := by
  unfold ArfUnaryCells at hm; unfold ArfUnaryRest
  by_cases heq : res = x
  · simp only [heq, ↓reduceIte] at hm ⊢
    obtain ⟨hok0, hm1⟩ := store_cell64 nm (fperm% hm : (cell64 x xm ⋆ _) m)
    have hld1 : loadVal (storeMem m i64 x nm) i64 (x + 8#64) = some xe :=
      loadVal_cell64 (fperm% hm1)
    obtain ⟨hok1, hm2⟩ := store_cell64 xe
      (fperm% hm1 : (cell64 (x + 8#64) xe ⋆ _) (storeMem m i64 x nm))
    have hld2 : loadVal (storeMem (storeMem m i64 x nm) i64 (x + 8#64) xe) i64 (x + 16#64) =
        some xsp := loadVal_cell64 (fperm% hm2)
    obtain ⟨hok2, hm3⟩ := store_cell64 newSpec
      (fperm% hm2 : (cell64 (x + 16#64) xsp ⋆ _)
        (storeMem (storeMem m i64 x nm) i64 (x + 8#64) xe))
    exact ⟨hok0, hld1, hok1, hld2, hok2, fun hwfR _ => by
      have hp := arfAt_pack hwfR (fperm% hm3 :
        (cell64 x nm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) newSpec ⋆ R)
          (storeMem (storeMem (storeMem m i64 x nm) i64 (x + 8#64) xe) i64 (x + 16#64) newSpec))
      fperm hp⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    obtain ⟨w0, w1, w2, hm0⟩ := arfSlot_unpack (fperm% hm : (ArfSlot res ⋆ _) m)
    obtain ⟨hok0, hm1⟩ := store_cell64 nm (fperm% hm0 : (cell64 res w0 ⋆ _) m)
    have hld1 : loadVal (storeMem m i64 res nm) i64 (x + 8#64) = some xe :=
      loadVal_cell64 (fperm% hm1)
    obtain ⟨hok1, hm2⟩ := store_cell64 xe
      (fperm% hm1 : (cell64 (res + 8#64) w1 ⋆ _) (storeMem m i64 res nm))
    have hld2 : loadVal (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe) i64 (x + 16#64) =
        some xsp := loadVal_cell64 (fperm% hm2)
    obtain ⟨hok2, hm3⟩ := store_cell64 newSpec
      (fperm% hm2 : (cell64 (res + 16#64) w2 ⋆ _)
        (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe))
    exact ⟨hok0, hld1, hok1, hld2, hok2, fun hwfR hwfX' => by
      have h1 := arfAt_pack hwfR (fperm% hm3 :
        (cell64 res nm ⋆ cell64 (res + 8#64) xe ⋆ cell64 (res + 16#64) newSpec ⋆
          (cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R))
          (storeMem (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe) i64 (res + 16#64)
            newSpec))
      have h2 := arfAt_pack hwfX' (fperm% h1 :
        (cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ (ArfAt st' res vr ⋆ R))
          (storeMem (storeMem (storeMem m i64 res nm) i64 (res + 8#64) xe) i64 (res + 16#64)
            newSpec))
      fperm h2⟩

private theorem rat_not_lt_of_gt_oom {a b : Rat} (h : a < b) : ¬ b < a :=
  fun h' => Rat.ne_of_lt h (Rat.le_antisymm (Rat.le_of_lt h) (Rat.le_of_lt h'))

private theorem oom_round_add_exp_bounds {e totSh : BitVec 64}
    (htotLt : totSh.toNat < 2 ^ 35)
    (heLe : e.toInt ≤ arfExpBound - (totSh.toNat : Int))
    (heGe : -arfExpBound - (totSh.toNat : Int) ≤ e.toInt) :
    (e + totSh).toInt = e.toInt + (totSh.toNat : Int) ∧
    -arfExpBound ≤ (e + totSh).toInt ∧ (e + totSh).toInt ≤ arfExpBound := by
  have htotI : totSh.toInt = (totSh.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
  have hadd : (e + totSh).toInt = e.toInt + (totSh.toNat : Int) := by
    rw [bv64_toInt_add_small (a := e) (c := totSh)
      (by rw [htotI]; unfold arfExpBound at heLe heGe; omega)
      (by rw [htotI]; unfold arfExpBound at heLe heGe; omega), htotI]
  exact ⟨hadd, by omega, by omega⟩

private theorem oom_round_err_exp_toInt {e shBv totSh : BitVec 64} {shN : Nat}
    (hshBvI : shBv.toInt = (shN : Int))
    (htotCases : totSh.toNat = shN ∨ totSh.toNat = shN + 1)
    (_htotLt : totSh.toNat < 2 ^ 35)
    (heLe : e.toInt ≤ arfExpBound - (totSh.toNat : Int))
    (heGe : -arfExpBound - (totSh.toNat : Int) ≤ e.toInt) :
    (e + shBv - BitVec.signExtend 64 (1 : BitVec 32)).toInt = e.toInt + (shN : Int) - 1 := by
  have h1 : (e + shBv).toInt = e.toInt + (shN : Int) := by
    rw [bv64_toInt_add_small
      (by rw [hshBvI]; unfold arfExpBound at heLe heGe; rcases htotCases with h | h <;> omega)
      (by rw [hshBvI]; unfold arfExpBound at heLe heGe; rcases htotCases with h | h <;> omega),
      hshBvI]
  rw [bv64_toInt_sub_small
    (by rw [h1, bv64_sext32_1_toInt]; unfold arfExpBound at heLe heGe
        rcases htotCases with h | h <;> omega)
    (by rw [h1, bv64_sext32_1_toInt]; unfold arfExpBound at heLe heGe
        rcases htotCases with h | h <;> omega), h1, bv64_sext32_1_toInt]

private theorem oom_wp_let_emin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ p : Tup Val [i64], p.1.toInt = -arfExpBound → wp Γ Q X (k p) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 0, Arg.imm 288230376151711744, ()) } k) m := by
  rw [wp_let_sub_eq]
  dsimp only [lift2, Arg.val]
  exact hk ((0 : BitVec 64) - 288230376151711744, ()) bv64_neg_arfExpBound_toInt

private theorem oom_round_underflow_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
  · fbranch hltSub hgeSub
    · rw [hsubI] at hltSub
      fsteps_straight; exact hJ _ _ ⟨by rw [heminI]; omega, fperm% hmz⟩
    · rw [hsubI] at hgeSub
      have haddI : (e + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
          e.toInt + (natBitLen z.natAbs : Int) := by
        rw [bv64_toInt_add_small (a := e) (c := BitVec.ofNat 64 (natBitLen z.natAbs))
          (by rw [hblBvI]; unfold arfExpBound at *; omega)
          (by rw [hblBvI]; unfold arfExpBound at *; omega), hblBvI]
      fsteps_straight; exact hJ _ _ ⟨by rw [haddI]; omega, fperm% hmz⟩

private theorem oom_round_shift_underflow_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
  fbranch heLt heGe
  · rw [heminSub] at heLt
    exact oom_round_underflow_wp hZero hMagUi2Exp hwf2 hblLt hblEq heminI (by omega) hm2 hUnder
  · rw [heminSub] at heGe; exact hNormal heGe

public section

/-! ## 1. Read-Snapshot Predicates & Sign (`arf_is_zero`, `is_finite`, `is_nan`, `sgn`) -/

theorem arf_is_zero_reads_wp (Γ : Env) :
    ∀ xs m Q X, arfIsZeroReadsSpec xs m Q X → Func.wp Γ arf_is_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mant, exp, spec, hwfX, hld0, _, hld2⟩, hQ⟩
  dsimp only [Func.wp, arf_is_zero, arf_is_zero_body]
  have hiff := arfWord_wf_finite_zero_iff hwfX
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = if vx = .finite 0 then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs0 hsNz
    · fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
      fbranch hm1 hmNe1
      · exact hJ 1#64 m ⟨rfl, by simp [hiff.mp ⟨hs0, hm1⟩]⟩
      · exact hJ 0#64 m ⟨rfl, by simp [show vx ≠ .finite 0 from fun h => hmNe1 (hiff.mpr h).2]⟩
    · exact hJ 0#64 m ⟨rfl, by simp [show vx ≠ .finite 0 from fun h => hsNz (hiff.mpr h).1]⟩

theorem arf_is_finite_reads_wp (Γ : Env) :
    ∀ xs m Q X, arfIsFiniteReadsSpec xs m Q X → Func.wp Γ arf_is_finite.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mant, exp, spec, hwfX, _, _, hld2⟩, hQ⟩
  dsimp only [Func.wp, arf_is_finite, arf_is_finite_body]
  have hiff := arfWord_wf_finite_iff hwfX
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = arfIsFinWordOom vx)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; cases vx <;> exact hQ
  · fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs0 hsNz
    · obtain ⟨q, rfl⟩ := hiff.mp hs0; exact hJ 1#64 m ⟨rfl, rfl⟩
    · cases vx with
      | finite q => exact absurd (hiff.mpr ⟨q, rfl⟩) hsNz
      | _ => exact hJ 0#64 m ⟨rfl, rfl⟩

theorem arf_is_nan_reads_wp (Γ : Env) :
    ∀ xs m Q X, arfIsNanReadsSpec xs m Q X → Func.wp Γ arf_is_nan.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, hwf, ⟨mant, exp, spec, hwfX, _, _, hld2⟩, hQ⟩
  dsimp only [Func.wp, arf_is_nan, arf_is_nan_body]
  have hiff := arfWord_wf_nan_iff hwfX
  fjoin_vars (inv := fun rc m1 => m = m1 ∧ rc = if vx = .nan then 1#64 else 0#64)
  · rintro ⟨rfl, rfl⟩; fsteps_straight; exact hQ
  · fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
    fbranch hs3 hsNe3
    · exact hJ 1#64 m ⟨rfl, by simp [hiff.mp hs3]⟩
    · exact hJ 0#64 m ⟨rfl, by simp [show vx ≠ .nan from fun h => hsNe3 (hiff.mpr h)]⟩

theorem arf_sgn_reads_wp (Γ : Env) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec) :
    ∀ xs m Q X, arfSgnReadsSpec xs m Q X → Func.wp Γ arf_sgn.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, ⟨mant, exp, spec, hwfX, hld0, _, hld2⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_sgn, arf_sgn_body]
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hs1 hsNe1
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
  intro J0 hJ0
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hs3 hsNe3; · fsteps_straight; exact hJ0 (Or.inl ((arfWord_wf_nan_iff hwfX).mp hs3))
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
  fbranch hm1 hmNe1
  · cases vx with
    | finite q =>
      fsteps_straight; exact hJ0 (Or.inr ((arfWord_wf_finite_zero_iff hwfX).mp ⟨hwfX.1, hm1⟩))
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
      refine ⟨st, z, R, hwf, hden, hm, ?_⟩; dsimp only
      fbranch hneg hpos
      · have hzLt : z < 0 := Classical.byContradiction fun h => by simp [h] at hneg
        have hqLt : dyadicVal z exp.toInt < 0 := (dyadicVal_lt_zero_iff z exp.toInt).mpr hzLt
        fsteps_straight; refine hJ (-(1 : BitVec 32)) m ⟨rfl, ?_⟩
        simp only [arfSgnVal, hqLt, ↓reduceIte]; decide
      · have hzGt : 0 < z := by
          have hnot : ¬ z < 0 := fun h => by simp [h] at hpos
          omega
        have hqGt : 0 < dyadicVal z exp.toInt := (dyadicVal_gt_zero_iff z exp.toInt).mpr hzGt
        have hqNlt : ¬ dyadicVal z exp.toInt < 0 := by grind
        fsteps_straight; refine hJ (1 : BitVec 32) m ⟨rfl, ?_⟩
        simp only [arfSgnVal, hqNlt, hqGt, ↓reduceIte]; decide

/-! ## 2. Aliasing-Safe `arf_set`, & Unbudgeted `arf_neg`, `arf_abs`, `arf_set_si` -/

theorem arf_set_alias_wp (Γ : Env) :
    ∀ xs m Q X, arfSetAliasSpec xs m Q X → Func.wp Γ arf_set.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_set, arf_set_body]
  obtain ⟨xm, xe, xsp, hwfX, hmC⟩ := arfUnaryPre_to_cells hm
  obtain ⟨hld0, _, _⟩ := arfUnaryCells_loads hmC
  obtain ⟨hok0, hld1, hok1, hld2, hok2, hfin⟩ :=
    arfUnaryCells_store_seq (st' := st) (nm := xm) (newSpec := xsp) (vr := vx) hmC
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; refine wp_st hok0 ?_
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; refine wp_st hok1 ?_
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight; refine wp_st hok2 ?_
  fsteps_straight; exact hQ _ (hfin hwfX hwfX)

theorem arf_neg_oom_wp (Γ : Env)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hBiNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, arfNegOomSpec xs m Q X → Func.wp Γ arf_neg.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_neg, arf_neg_body]
  obtain ⟨mant, exp, spec, hwfX, hmC⟩ :=
    arfUnaryPre_to_cells (fperm% hm : (ArfUnaryPre st res x vx ⋆ _) m)
  obtain ⟨hld0, hld1, hld2⟩ := arfUnaryCells_loads hmC
  have hslot := arfUnaryCells_to_slot_rest hwfX hmC
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hs1 hsNe1
  · cases vx with
    | posInf =>
      dsimp only [ArfVal.neg] at hQ
      refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x .posInf ⋆ R, hwf,
        fperm% hslot, fun m' hm' => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hm')⟩
    | _ => exact absurd (hs1.symm.trans hwfX.1) (by decide)
  fbranch hs2 hsNe2
  · cases vx with
    | negInf =>
      dsimp only [ArfVal.neg] at hQ
      refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x .negInf ⋆ R, hwf,
        fperm% hslot, fun m' hm' => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hm')⟩
    | _ => exact absurd (hs2.symm.trans hwfX.1) (by decide)
  fbranch hs3 hsNe3
  · cases vx with
    | nan =>
      dsimp only [ArfVal.neg] at hQ
      refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x .nan ⋆ R, hwf,
        fperm% hslot, fun m' hm' => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hm')⟩
    | _ => exact absurd (hs3.symm.trans hwfX.1) (by decide)
  cases vx with
  | posInf => exact absurd hwfX.1 hsNe1
  | negInf => exact absurd hwfX.1 hsNe2
  | nan => exact absurd hwfX.1 hsNe3
  | finite q =>
    obtain ⟨hsp0, z, hden, hz0, helo, hehi, rfl⟩ := hwfX
    have hwfX : ArfWord.Wf st mant exp spec (.finite (dyadicVal z exp.toInt)) :=
      ⟨hsp0, z, hden, hz0, helo, hehi, rfl⟩
    fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    fbranch hm1 hmNe1
    · have hzEq0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
      have hneg0 : ArfVal.neg (.finite (dyadicVal z exp.toInt)) = .finite 0 := by
        rw [hzEq0, dyadicVal_zero_mant]; rfl
      rw [hneg0] at hQ
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x (.finite (dyadicVal z exp.toInt)) ⋆ R,
        hwf, fperm% hslot, fun m' hm' => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
            (fperm% hm')⟩
    · fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
      refine wp_call_spec hBiNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, ArfUnaryCells res x mant exp spec ⋆ R, hwf, hden, fperm% hmC,
        fun nm st' m1 hwf' hExt' hres hm1 => ?_⟩
      dsimp only
      fbranch hoom hnmNz
      · fsteps_straight
        have hsr := arfUnaryCells_to_slot_rest (ArfWord.Wf.mono hExt' hwfX)
          (fperm% hm1 : (ArfUnaryCells res x mant exp spec ⋆ _) m1)
        exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% hsr)
      have hdenNeg := hres.resolve_left hnmNz
      have hwfNeg : ArfWord.Wf st' nm exp 0#64 (.finite (-dyadicVal z exp.toInt)) :=
        ⟨rfl, -z, hdenNeg, fun h => hz0 (by omega), helo, hehi, (dyadicVal_neg z exp.toInt).symm⟩
      obtain ⟨hok0, hldE1, hok1, _, hok2, hfin⟩ :=
        arfUnaryCells_store_seq (st' := st') (nm := nm) (newSpec := 0#64)
          (vr := .finite (-dyadicVal z exp.toInt))
          (fperm% hm1 : (ArfUnaryCells res x mant exp spec ⋆ _) m1)
      dsimp only [ArfVal.neg] at hQ; fsteps_straight; refine wp_st hok0 ?_
      fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; refine wp_st hok1 ?_
      fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
      have hresM := hfin hwfNeg (ArfWord.Wf.mono hExt' hwfX)
      exact (hQ 1#64 st' _ (Or.inr rfl) hwf' hExt').1 rfl (fperm% hresM)

theorem arf_abs_oom_wp (Γ : Env)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, arfAbsOomSpec xs m Q X → Func.wp Γ arf_abs.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_abs, arf_abs_body]
  obtain ⟨mant, exp, spec, hwfX, hmC⟩ :=
    arfUnaryPre_to_cells (fperm% hm : (ArfUnaryPre st res x vx ⋆ _) m)
  obtain ⟨hld0, hld1, hld2⟩ := arfUnaryCells_loads hmC
  have hslot := arfUnaryCells_to_slot_rest hwfX hmC
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  refine wp_join0_same (vx = .posInf ∨ vx = .negInf) ?_ ?_
  · intro _ hinf; dsimp only [Blocks.get_here]
    have habs : ArfVal.abs vx = .posInf := by rcases hinf with rfl | rfl <;> rfl
    rw [habs] at hQ
    refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
    refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x vx ⋆ R, hwf, fperm% hslot,
      fun m' hm' => by
        dsimp only; fsteps_straight
        exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (fperm% hm')⟩
  intro Jinf hJinf
  fbranch hs1 hsNe1
  · cases vx with
    | posInf => fsteps_straight; exact hJinf (Or.inl rfl)
    | _ => exact absurd (hs1.symm.trans hwfX.1) (by decide)
  fbranch hs2 hsNe2
  · cases vx with
    | negInf => fsteps_straight; exact hJinf (Or.inr rfl)
    | _ => exact absurd (hs2.symm.trans hwfX.1) (by decide)
  fbranch hs3 hsNe3
  · cases vx with
    | nan =>
      dsimp only [ArfVal.abs] at hQ
      refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x .nan ⋆ R, hwf,
        fperm% hslot, fun m' hm' => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hm')⟩
    | _ => exact absurd (hs3.symm.trans hwfX.1) (by decide)
  cases vx with
  | posInf => exact absurd hwfX.1 hsNe1
  | negInf => exact absurd hwfX.1 hsNe2
  | nan => exact absurd hwfX.1 hsNe3
  | finite q =>
    obtain ⟨hsp0, z, hden, hz0, helo, hehi, rfl⟩ := hwfX
    have hwfX : ArfWord.Wf st mant exp spec (.finite (dyadicVal z exp.toInt)) :=
      ⟨hsp0, z, hden, hz0, helo, hehi, rfl⟩
    fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    fbranch hm1 hmNe1
    · have hzEq0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
      have habs0 : ArfVal.abs (.finite (dyadicVal z exp.toInt)) = .finite 0 := by
        rw [hzEq0, dyadicVal_zero_mant]; rfl
      rw [habs0] at hQ
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, BiPool.At pool st ⋆ ArfUnaryRest st res x (.finite (dyadicVal z exp.toInt)) ⋆ R,
        hwf, fperm% hslot, fun m' hm' => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
            (fperm% hm')⟩
    · refine wp_join0 (fun m1 => ∃ (st' : PoolState) (rm : BitVec 64),
          st'.Wf ∧ st.Extends st' ∧ BigInt.Denotes st' rm (z.natAbs : Int) ∧
          loadVal m1 i64 (x + 8#64) = some exp ∧
          storeOk m1 i64 (res + 8#64) ∧
          storeOk (storeMem m1 i64 (res + 8#64) exp) i64 (res + 16#64) ∧
          (ArfWord.Wf st' rm exp 0#64 (ArfVal.abs (.finite (dyadicVal z exp.toInt))) →
            (BiPool.At pool st' ⋆ ArfAt st' res (ArfVal.abs (.finite (dyadicVal z exp.toInt))) ⋆
              ArfUnaryRest st' res x (.finite (dyadicVal z exp.toInt)) ⋆ R)
              (storeMem (storeMem m1 i64 (res + 8#64) exp) i64 (res + 16#64) 0#64))) ?_ ?_
      · intro _ m1 ⟨st', rm, hwf', hExt', hdenAbs, hldE1, hok1, hok2, hfin⟩
        dsimp only [Blocks.get_here]
        have hwfAbs : ArfWord.Wf st' rm exp 0#64 (ArfVal.abs (.finite (dyadicVal z exp.toInt))) :=
          ⟨rfl, (z.natAbs : Int), hdenAbs, fun h => hz0 (by omega), helo, hehi,
            dyadicVal_abs z exp.toInt⟩
        fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; refine wp_st hok1 ?_
        fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
        exact (hQ 1#64 st' _ (Or.inr rfl) hwf' hExt').1 rfl (hfin hwfAbs)
      intro Jm hJm
      fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, ArfUnaryCells res x mant exp spec ⋆ R, hwf, hden, fperm% hmC, ?_⟩
      dsimp only
      fbranch hneg hnn
      · have hzLt : z < 0 := Classical.byContradiction fun h => by simp [h] at hneg
        fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
        refine wp_call_spec hBiNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st, z, ArfUnaryCells res x mant exp spec ⋆ R, hwf, hden, fperm% hmC,
          fun nm st' m1 hwf' hExt' hres hm1 => ?_⟩
        dsimp only
        fbranch hoom hnmNz
        · fsteps_straight
          have hsr := arfUnaryCells_to_slot_rest (ArfWord.Wf.mono hExt' hwfX)
            (fperm% hm1 : (ArfUnaryCells res x mant exp spec ⋆ _) m1)
          exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% hsr)
        have hdenNeg := hres.resolve_left hnmNz
        obtain ⟨hok0, hldE1, hok1, _, hok2, hfin⟩ :=
          arfUnaryCells_store_seq (st' := st') (nm := nm) (newSpec := 0#64)
            (vr := ArfVal.abs (.finite (dyadicVal z exp.toInt)))
            (fperm% hm1 : (ArfUnaryCells res x mant exp spec ⋆ _) m1)
        fsteps_straight; refine wp_st hok0 ?_; fsteps_straight
        exact hJm _ ⟨st', nm, hwf', hExt',
          by rw [show (z.natAbs : Int) = -z by omega]; exact hdenNeg,
          hldE1, hok1, hok2, fun hwfA => by
            have h := hfin hwfA (ArfWord.Wf.mono hExt' hwfX); fperm h⟩
      · have hzNn : 0 ≤ z := by
          have hnot : ¬ z < 0 := fun h => by simp [h] at hnn
          omega
        obtain ⟨hok0, hldE1, hok1, _, hok2, hfin⟩ :=
          arfUnaryCells_store_seq (st' := st) (nm := mant) (newSpec := 0#64)
            (vr := ArfVal.abs (.finite (dyadicVal z exp.toInt))) hmC
        fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; refine wp_st hok0 ?_
        fsteps_straight
        exact hJm _ ⟨st, mant, hwf, PoolState.Extends.refl st,
          by rw [show (z.natAbs : Int) = z by omega]; exact hden,
          hldE1, hok1, hok2, fun hwfA => by have h := hfin hwfA hwfX; fperm h⟩

theorem arf_set_si_oom_wp (Γ : Env)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hFromI64Oom : Γ.Has "bi_from_i64" biFromI64OomSpec) :
    ∀ xs m Q X, arfSetSiOomSpec xs m Q X → Func.wp Γ arf_set_si.body xs m Q X := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_set_si, arf_set_si_body]
  fbranch hv0 hvNz
  · have hvI0 : v.toInt = 0 := by rw [hv0]; decide
    rw [hvI0] at hQ
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, BiPool.At pool st ⋆ R, hwf, fperm% hm, fun m' hm' => by
      dsimp only; fsteps_straight
      exact (hQ 1#64 st m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
        (fperm% hm')⟩
  · refine wp_call_spec hFromI64Oom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArfSlot res ⋆ R, hwf, fperm% hm,
      fun h st' m1 hwf' hExt' hres hm1 => ?_⟩
    dsimp only
    fbranch hoom hhNz
    · fsteps_straight; exact (hQ 0#64 st' m1 (Or.inl rfl) hwf' hExt').2 rfl (fperm% hm1)
    have hden := hres.resolve_left hhNz
    have hwfV : ArfWord.Wf st' h 0#64 0#64 (.finite (v.toInt : Rat)) :=
      ⟨rfl, v.toInt, hden, fun _ => rfl,
        by unfold arfExpBound; rw [bv64_zero_toInt]; omega,
        by unfold arfExpBound; rw [bv64_zero_toInt]; omega,
        by rw [bv64_zero_toInt, dyadicVal_zero_exp]⟩
    obtain ⟨hok0, hok1, hok2, hm2, _⟩ := arfSlot_store_triple hwfV
      (fperm% hm1 : (ArfSlot res ⋆ (BiPool.At pool st' ⋆ R)) m1)
    fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_
    fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
    exact (hQ 1#64 st' _ (Or.inr rfl) hwf' hExt').1 rfl (fperm% hm2)

/-! ## 3. Unbudgeted `arf_set_round_fmpz_err_oom_wp` & `arf_cmp_oom_wp` -/

theorem arf_set_round_fmpz_err_oom_wp (Γ : Env)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShrOom : Γ.Has "arf_bi_shr_rnd" arfBiShrRndOomSpec) :
    ∀ xs m Q X, arfSetRoundFmpzErrOomSpec xs m Q X →
      Func.wp Γ arf_set_round_fmpz_err.body xs m Q X := by
  rintro ⟨pool, res, err, zH, e, prec, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_set_round_fmpz_err, arf_set_round_fmpz_err_body]
  fbranch hoom _h; · exact absurd hoom (BigInt.Denotes.ne_zero hden)
  fbranch hz1 hzNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hz1
    fcall! hZero; fcall! hMagZero; fsteps_straight
    exact (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (by rw [hz0, dyadicVal_zero_mant]; exact arfRatErrCovers_refl 0) (by fperm)
  have hzNe : z ≠ 0 := fun h0 => hzNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at hnaMax; omega
  have hblPos : 1 ≤ natBitLen z.natAbs := natBitLen_pos (Int.natAbs_pos.mpr hzNe)
  have hblBvN : (BitVec.ofNat 64 (natBitLen z.natAbs)).toNat = natBitLen z.natAbs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fjoin_vars (inv := fun prec' m1 =>
    m = m1 ∧ prec'.toNat = max 1 prec.toNat ∧ 1 ≤ prec'.toNat); rotate_left
  · fbranch hp0 hpNz
    · fsteps_straight; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide, by decide⟩
    · fsteps_straight; exact hJ prec m ⟨rfl, by have := bv64_ne_zero_toNat_pos hpNz; omega,
        bv64_ne_zero_toNat_pos hpNz⟩
  rintro ⟨rfl, hprecEq, hprec1⟩
  refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, ArfSlot res ⋆ MagSlot err ⋆ R, hwf, hden, fperm% hm, ?_⟩
  dsimp only
  refine oom_wp_let_emin fun eminP heminI => ?_
  rcases eminP with ⟨emin, ⟨⟩⟩; dsimp only at heminI ⊢
  fbranch hblLe hblGt
  · fbranch heGt heLeMax
    · refine wp_join0 (fun m1 => ∃ vr : ArfVal,
          (BiPool.At pool st ⋆ ArfAt st res vr ⋆ MagSlot err ⋆ R) m1) ?_ ?_
      · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]
        fcall! hMagInf; fsteps_straight
        exact (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
          (arfRatErrCovers_inf _ _) (by fperm)
      intro Ji hJi
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, z, ArfSlot res ⋆ MagSlot err ⋆
        R, hwf, hden, fperm% hm, ?_⟩; dsimp only
      fbranch _h1 _h2
      · fcall! hNegInf; fsteps_straight; exact hJi _ ⟨.negInf, by fperm⟩
      · fcall! hPosInf; fsteps_straight; exact hJi _ ⟨.posInf, by fperm⟩
    · have heHi : e.toInt ≤ arfExpBound := heLeMax
      fbranch heLt heGeMin
      · exact oom_round_underflow_wp hZero hMagUi2Exp hwf hblLt rfl heminI
          (by rw [heminI] at heLt; exact heLt) hm fun er m' hcov hm' =>
          (hQ 1#64 st (.finite 0) er m' (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl hcov hm'
      · have heLo : -arfExpBound ≤ e.toInt := by rw [heminI] at heGeMin; exact heGeMin
        have hwfE : ArfWord.Wf st zH e 0#64 (.finite (dyadicVal z e.toInt)) :=
          ⟨rfl, z, hden, fun h => absurd h hzNe, heLo, heHi, rfl⟩
        obtain ⟨hok0, hok1, hok2, hm1, _⟩ := arfSlot_store_triple hwfE
          (fperm% hm : (ArfSlot res ⋆ _) m)
        fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st hok1 ?_
        fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
        refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
        refine ⟨BiPool.At pool st ⋆ ArfAt st res _ ⋆ R, fperm% hm1, fun m2 hm2 => by
          dsimp only; fsteps_straight
          exact (hQ 1#64 st _ (some 0) m2 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
            (arfRatErrCovers_refl _) (fperm% hm2)⟩
  · have hblGtP : max 1 prec.toNat < natBitLen z.natAbs := by
      rw [hblBvN, hprecEq] at hblGt; exact hblGt
    let shN := natBitLen z.natAbs - max 1 prec.toNat
    have hshPos : 1 ≤ shN := by omega
    have hshBvN : (BitVec.ofNat 64 (natBitLen z.natAbs) - prec').toNat = shN := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hblBvN, hprecEq]; omega), hblBvN, hprecEq]
    have hshBvI : (BitVec.ofNat 64 (natBitLen z.natAbs) - prec').toInt = (shN : Int) := by
      rw [bv64_toInt_eq_toNat_of_lt (by rw [hshBvN]; omega), hshBvN]
    refine wp_call_spec hShrOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, ArfSlot res ⋆ MagSlot err ⋆ R, hwf, hden, fperm% hm,
      fun q inx st1 m1 hwf1 hExt1 hqSpec hm1 => ?_⟩
    dsimp only [lift2, Arg.val] at hqSpec ⊢
    fbranch hq0 hqNz
    · fsteps_straight
      exact (hQ 0#64 st1 .nan none m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hm1)
    obtain ⟨zq, hdenQ, hqLimbs, hqEx, _, _, _, hqNearImp⟩ := hqSpec.resolve_left hqNz
    have hqNear := hqNearImp rfl; rw [hshBvN] at hqEx hqNear
    have hzqNe : zq ≠ 0 := arf_round_near_ne_zero (by omega) hblGtP hqNear.1 hqNear.2
    fjoin_vars (inv := fun qF totSh m2 => ∃ (st2 : PoolState) (zqF : Int),
      st2.Wf ∧ st.Extends st2 ∧ BigInt.Denotes st2 qF zqF ∧ zqF ≠ 0 ∧
      (totSh.toNat = shN ∨ totSh.toNat = shN + 1) ∧
      dyadicVal zqF (e.toInt + (totSh.toNat : Int)) = dyadicVal zq (e.toInt + (shN : Int)) ∧
      (BiPool.At pool st2 ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m2); rotate_left
    · fcall! hBitlen
      have hblQLt : natBitLen zq.natAbs < 2 ^ 34 := by
        have := natBitLen_le_64_mul_biLimbs zq; unfold biMaxLimbs at hnaMax; omega
      have hblQN : (BitVec.ofNat 64 (natBitLen zq.natAbs)).toNat = natBitLen zq.natAbs := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      fbranch hqGt hqLe
      · have hqGtP : max 1 prec.toNat < natBitLen zq.natAbs := by
          rw [hblQN, hprecEq] at hqGt; exact hqGt
        obtain ⟨_, h2td, _, htdNe⟩ :=
          arf_round_carry_pow2 (by omega) hblGtP hqNear.1 hqNear.2 hqGtP
        refine wp_call_spec hShrOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, zq, ArfSlot res ⋆ MagSlot err ⋆ R, hwf1, hdenQ, hm1,
          fun q2 _ st2 m2 hwf2 hExt2 hq2Spec hm2 => ?_⟩
        dsimp only
        fbranch hq20 hq2Nz
        · fsteps_straight
          exact (hQ 0#64 st2 .nan none m2 (Or.inl rfl) hwf2
            (PoolState.Extends.trans hExt1 hExt2)).2 rfl (fperm% hm2)
        obtain ⟨zq2, hdenQ2, _, _, _, htdEq, _, _⟩ := hq2Spec.resolve_left hq2Nz
        have hzq2Eq : zq2 = zq.tdiv 2 := by simpa using htdEq rfl
        subst hzq2Eq
        have htot1 : (BitVec.ofNat 64 (natBitLen z.natAbs) - prec' + 1#64).toNat = shN + 1 := by
          rw [BitVec.toNat_add, hshBvN, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        fsteps_straight
        refine hJ q2 (BitVec.ofNat 64 (natBitLen z.natAbs) - prec' + 1#64) m2
          ⟨st2, zq.tdiv 2, hwf2, PoolState.Extends.trans hExt1 hExt2, hdenQ2, htdNe,
            Or.inr htot1, ?_, fperm% hm2⟩
        rw [htot1]
        have hsh1 := dyadicVal_shift_int (zq.tdiv 2) 1 (e.toInt + ((shN + 1 : Nat) : Int))
        rw [show ((2 ^ 1 : Nat) : Int) = 2 by decide, Int.mul_comm, h2td,
          show e.toInt + ((shN + 1 : Nat) : Int) - ((1 : Nat) : Int) = e.toInt + (shN :
            Int) by omega]
          at hsh1
        exact hsh1.symm
      · fsteps_straight
        exact hJ q (BitVec.ofNat 64 (natBitLen z.natAbs) - prec') m1
          ⟨st1, zq, hwf1, hExt1, hdenQ, hzqNe, Or.inl hshBvN, by rw [hshBvN],
            fperm% hm1⟩
    rintro ⟨st2, zqF, hwf2, hExt2, hdenQF, hzqFNe, htotCases, hdyEq, hm2⟩
    have htotLt : totSh.toNat < 2 ^ 35 := by rcases htotCases with h | h <;> omega
    have htotI : totSh.toInt = (totSh.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
    have hemaxSub : ((288230376151711744 : BitVec 64) - totSh).toInt =
        arfExpBound - (totSh.toNat : Int) := by
      rw [bv64_toInt_sub_small
        (by rw [bv64_arfExpBound_toInt, htotI]; unfold arfExpBound; omega)
        (by rw [bv64_arfExpBound_toInt, htotI]; unfold arfExpBound; omega),
        bv64_arfExpBound_toInt, htotI]
    fbranch heGt heLe
    · refine wp_join0 (fun m3 => ∃ vr : ArfVal,
          (BiPool.At pool st2 ⋆ ArfAt st2 res vr ⋆ MagSlot err ⋆ R) m3) ?_ ?_
      · intro _ m3 ⟨vr, hm3⟩; dsimp only [Blocks.get_here]
        fcall! hMagInf; fsteps_straight
        exact (hQ 1#64 st2 vr none _ (Or.inr rfl) hwf2 hExt2).1 rfl
          (arfRatErrCovers_inf _ _) (by fperm)
      intro Ji hJi
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, zqF, ArfSlot res ⋆ MagSlot err ⋆ R, hwf2, hdenQF, fperm% hm2, ?_⟩
      dsimp only
      fbranch _h1 _h2
      · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, BiPool.At pool st2 ⋆ MagSlot err ⋆ R, hwf2, fperm% hm2,
          fun m3 hm3 => by dsimp only; fsteps_straight; exact hJi m3 ⟨.negInf, fperm% hm3⟩⟩
      · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, BiPool.At pool st2 ⋆ MagSlot err ⋆ R, hwf2, fperm% hm2,
          fun m3 hm3 => by dsimp only; fsteps_straight; exact hJi m3 ⟨.posInf, fperm% hm3⟩⟩
    · rw [hemaxSub] at heLe
      refine oom_round_shift_underflow_wp hZero hMagUi2Exp hwf2 hblLt rfl htotLt heminI hm2
        (fun er m' hcov hm' =>
          (hQ 1#64 st2 (.finite 0) er m' (Or.inr rfl) hwf2 hExt2).1 rfl hcov hm')
        fun heGe => ?_
      obtain ⟨haddE, haddLo, haddHi⟩ := oom_round_add_exp_bounds htotLt heLe heGe
      have hwfRes : ArfWord.Wf st2 qF (e + totSh) 0#64
          (.finite (dyadicVal zq (e.toInt + (shN : Int)))) :=
        ⟨rfl, zqF, hdenQF, fun h => absurd h hzqFNe, haddLo, haddHi, by rw [haddE, hdyEq]⟩
      obtain ⟨hok0, hok1, hok2, hm3, _⟩ := arfSlot_store_triple hwfRes
        (fperm% hm2 : (ArfSlot res ⋆ _) m2)
      fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st hok1 ?_
      fsteps_straight; refine wp_st_imm hok2 ?_; fsteps_straight
      refine wp_join0 (fun m4 => ∃ er : Option Rat,
          ArfRatErrCovers (dyadicVal z e.toInt)
            (.finite (dyadicVal zq (e.toInt + (shN : Int)))) er ∧
          (BiPool.At pool st2 ⋆ ArfAt st2 res (.finite (dyadicVal zq (e.toInt + (shN : Int)))) ⋆
            MagAt err er ⋆ R) m4) ?_ ?_
      · intro _ m4 ⟨er, hcov, hm4⟩; dsimp only [Blocks.get_here]; fsteps_straight
        exact (hQ 1#64 st2 _ er m4 (Or.inr rfl) hwf2 hExt2).1 rfl hcov hm4
      intro Je hJe
      fbranch hinx0 hinxNz
      · fcall! hMagZero; fsteps_straight
        have hdyZ : dyadicVal z e.toInt = dyadicVal zq (e.toInt + (shN : Int)) := by
          rw [hqEx hinx0]
          simpa [Int.add_sub_cancel] using dyadicVal_shift_int zq shN (e.toInt + (shN : Int))
        exact hJe _ ⟨some 0, hdyZ ▸ arfRatErrCovers_refl _, by fperm⟩
      · have herrExp := oom_round_err_exp_toInt hshBvI htotCases htotLt heLe heGe
        fsteps_straight; fcall! hMagUi2Exp; fsteps_straight
        refine hJe _ ⟨_, ?_, by fperm⟩
        refine arfRatErrCovers_near_half_ulp hshPos hqNear.1 hqNear.2 ?_
        have hml := ‹magLe _ _›
        rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl] at herrExp
        rwa [herrExp] at hml

private theorem arfCmpPair_extract {st : PoolState} {x y : BitVec 64} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfCmpPair st x y vx vy ⋆ R) m) :
    ArfReads st m x vx ∧ ArfReads st m y vy := by
  unfold ArfCmpPair at hm
  by_cases heq : x = y
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
    have h0 : (ArfAt st y vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    have hr := ArfReads.of_arfAt h0
    exact ⟨heq ▸ hr, hr⟩
  · simp only [heq, ↓reduceIte] at hm
    exact ⟨ArfReads.of_arfAt (fperm% hm), ArfReads.of_arfAt (fperm% hm)⟩

private theorem arfCmpPair_mono {st st' : PoolState} {x y : BitVec 64} {vx vy : ArfVal}
    {m : Mem 64} (hExt : st.Extends st') (hm : ArfCmpPair st x y vx vy m) :
    ArfCmpPair st' x y vx vy m := by
  unfold ArfCmpPair at hm ⊢
  by_cases heq : x = y
  · simp only [heq, ↓reduceIte] at hm ⊢; exact ⟨hm.1, ArfAt.mono hExt hm.2⟩
  · simp only [heq, ↓reduceIte] at hm ⊢
    have h1 := sep_mono (fun _ h => ArfAt.mono hExt h) hm
    rw [sep_comm] at h1 ⊢; exact sep_mono (fun _ h => ArfAt.mono hExt h) h1

theorem arf_cmp_oom_wp (Γ : Env)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShlOom : Γ.Has "arf_bi_shl" arfBiShlOomSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, arfCmpOomSpec xs m Q X → Func.wp Γ arf_cmp.body xs m Q X := by
  rintro ⟨pool, x, y, ⟨⟩⟩ m Q X ⟨st, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_cmp, arf_cmp_body]
  obtain ⟨hrx, hry⟩ := arfCmpPair_extract (fperm% hm : (ArfCmpPair st x y vx vy ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩ := hrx
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩ := hry
  have hrx' : ArfReads st m x vx := ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩
  have hry' : ArfReads st m y vy := ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ hnan; dsimp only [Blocks.get_here]; fsteps_straight
    exact hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  intro Jnan hJnan
  fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
  fbranch hxNan hxNNan; · exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxNan))
  fsteps_straight; refine wp_ld hldy2 ?_; fsteps_straight
  fbranch hyNan hyNNan; · exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyNan))
  have hxNotNan : vx ≠ .nan := fun h => hxNNan ((arfWord_wf_nan_iff hwfX).mpr h)
  have hyNotNan : vy ≠ .nan := fun h => hyNNan ((arfWord_wf_nan_iff hwfY).mpr h)
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, ArfCmpPair st x y vx vy ⋆ R, hwf, hrx', fperm% hm, ?_⟩; dsimp only
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, ArfCmpPair st x y vx vy ⋆ R, hwf, hry', fperm% hm, ?_⟩; dsimp only
  have hsgnI : ∀ v : ArfVal, (BitVec.ofInt 64 (arfSgnVal v)).toInt = arfSgnVal v := fun v => by
    cases v with
    | finite q =>
      dsimp only [arfSgnVal]
      by_cases h1 : q < 0
      · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < q <;> simp only [h2, ↓reduceIte] <;> decide
    | posInf => decide | negInf => decide | nan => decide
  have hsxI := hsgnI vx; have hsyI := hsgnI vy
  fbranch hslt hsge
  · rw [hsxI, hsyI] at hslt
    have hcmp : arfCmpVal vx vy = -1 := by
      cases vx <;> cases vy <;> simp [arfSgnVal, arfCmpVal] at hslt hxNotNan hyNotNan ⊢
      · split at hslt <;> split at hslt <;> simp_all <;> grind
      · (split at hslt <;> try split at hslt) <;> omega
      · (split at hslt <;> try split at hslt) <;> omega
    fsteps_straight
    exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr (by rw [hcmp]; decide)) hm
  fbranch hsgt hsle
  · rw [hsxI, hsyI] at hsgt
    have hcmp : arfCmpVal vx vy = 1 := by
      cases vx <;> cases vy <;> simp [arfSgnVal, arfCmpVal] at hsgt hxNotNan hyNotNan ⊢
      · split at hsgt <;> split at hsgt <;> simp_all <;> grind
      · (split at hsgt <;> try split at hsgt) <;> omega
      · (split at hsgt <;> try split at hsgt) <;> omega
    fsteps_straight
    exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr (by rw [hcmp]; decide)) hm
  have hsEq : arfSgnVal vx = arfSgnVal vy := by rw [hsxI, hsyI] at hsge hsle; omega
  fbranch hs0 hsNz
  · fsteps_straight; exact hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  have hsxNe0 : arfSgnVal vx ≠ 0 := fun h => hsNz (by rw [h]; rfl)
  refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
  · intro _ hinf; dsimp only [Blocks.get_here]
    fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight; refine wp_ld hldy2 ?_; fsteps_straight
    fbranch hspEq hspNe
    · fsteps_straight; exact hQ 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
    fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
    fbranch hxNFin hxFin
    · have hcmp : arfCmpVal vx vy = arfSgnVal vx := by
        cases vx <;> cases vy <;>
          simp [ArfWord.Wf, arfSgnVal, arfCmpVal] at hwfX hwfY hxNFin hspNe hsEq hxNotNan hyNotNan ⊢
        all_goals try exact absurd hwfX.1 hxNFin
        all_goals try (rw [hwfX.1, hwfY.1] at hspNe; exact absurd rfl hspNe)
      fsteps_straight; exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr (by rw [hcmp])) hm
    · have hcmp : arfCmpVal vx vy = -arfSgnVal vx := by
        rw [hsEq]
        cases vx <;> cases vy <;>
          simp [ArfWord.Wf, arfSgnVal, arfCmpVal] at hwfX hwfY hxFin hinf hxNotNan hyNotNan ⊢
        all_goals try exact absurd (hxFin.symm.trans hwfX.1) (by decide)
        · rcases hinf with h | h <;> first | exact absurd hwfX.1 h | exact absurd hwfY.1 h
      fsteps_straight
      rw [show (0#64 - BitVec.ofInt 64 (arfSgnVal vx)) = BitVec.ofInt 64 (-arfSgnVal vx) by
        cases vx with
        | finite q =>
          dsimp only [arfSgnVal]
          by_cases h1 : q < 0
          · simp only [h1, ↓reduceIte]; decide
          · simp only [h1, ↓reduceIte]
            by_cases h2 : 0 < q <;> simp only [h2, ↓reduceIte] <;> decide
        | posInf => decide | negInf => decide | nan => decide]
      exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr (by rw [hcmp])) hm
  intro Jinf hJinf
  fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
  fbranch hxNF hxF; · fsteps_straight; exact hJinf (Or.inl hxNF)
  fsteps_straight; refine wp_ld hldy2 ?_; fsteps_straight
  fbranch hyNF hyF; · fsteps_straight; exact hJinf (Or.inr hyNF)
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
  have hzxNe : zx ≠ 0 := by intro h0; subst h0; simp [arfSgnVal, dyadicVal_zero_mant] at hsxNe0
  have hzyNe : zy ≠ 0 := by
    intro h0; subst h0; simp [arfSgnVal, dyadicVal_zero_mant] at hsEq; exact hsxNe0 hsEq
  have hblxLt : natBitLen zx.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs zx; have := BigInt.Denotes.biLimbs_lt_max hdx
    unfold biMaxLimbs at *; omega
  have hblyLt : natBitLen zy.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs zy; have := BigInt.Denotes.biLimbs_lt_max hdy
    unfold biMaxLimbs at *; omega
  fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight; fcall! hBitlen
  fsteps_straight; refine wp_ld hldy0 ?_; fsteps_straight; fcall! hBitlen
  fsteps_straight; refine wp_ld hldx1 ?_; fsteps_straight; refine wp_ld hldy1 ?_
  fsteps_straight
  have hmxI : (xe + BitVec.ofNat 64 (natBitLen zx.natAbs)).toInt =
      xe.toInt + (natBitLen zx.natAbs : Int) := by
    rw [bv64_toInt_add_small
      (by rw [bv64_toInt_ofNat_small (by omega)]; unfold arfExpBound at *; omega)
      (by rw [bv64_toInt_ofNat_small (by omega)]; unfold arfExpBound at *; omega),
      bv64_toInt_ofNat_small (by omega)]
  have hmyI : (ye + BitVec.ofNat 64 (natBitLen zy.natAbs)).toInt =
      ye.toInt + (natBitLen zy.natAbs : Int) := by
    rw [bv64_toInt_add_small
      (by rw [bv64_toInt_ofNat_small (by omega)]; unfold arfExpBound at *; omega)
      (by rw [bv64_toInt_ofNat_small (by omega)]; unfold arfExpBound at *; omega),
      bv64_toInt_ofNat_small (by omega)]
  fbranch hmxLt hmxGe
  · rw [hmxI, hmyI] at hmxLt
    have hcmp := arf_cmp_same_sign_exp_lt hzxNe hzyNe hsEq hmxLt
    fjoin_vars (inv := fun rc ml => m = ml ∧
      BitVec.signExtend 64 rc = BitVec.ofInt 64 (arfCmpVal (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt))))
    · rintro ⟨rfl, hrc⟩; fsteps_straight; rw [hrc]
      exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr rfl) hm
    · fbranch hsPos hsNeg
      · rw [hsxI] at hsPos; fsteps_straight; exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hsPos]⟩
      · rw [hsxI] at hsNeg; fsteps_straight
        have hns : ¬ 0 < arfSgnVal (.finite (dyadicVal zx xe.toInt)) := by omega
        exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hns]⟩
  fbranch hmxGt hmxLe
  · rw [hmxI, hmyI] at hmxGt
    have hcmpS := arf_cmp_same_sign_exp_lt hzyNe hzxNe hsEq.symm hmxGt
    have hcmp : arfCmpVal (.finite (dyadicVal zx xe.toInt)) (.finite (dyadicVal zy ye.toInt)) =
        if 0 < arfSgnVal (.finite (dyadicVal zx xe.toInt)) then 1 else -1 := by
      have hanti : arfCmpVal (.finite (dyadicVal zx xe.toInt)) (.finite (dyadicVal zy ye.toInt)) =
          -arfCmpVal (.finite (dyadicVal zy ye.toInt)) (.finite (dyadicVal zx xe.toInt)) := by
        unfold arfCmpVal
        by_cases h1 : dyadicVal zx xe.toInt < dyadicVal zy ye.toInt <;>
          by_cases h2 : dyadicVal zy ye.toInt < dyadicVal zx xe.toInt <;> simp [h1, h2] <;> grind
      rw [hanti, hcmpS, ← hsEq]; split <;> simp
    fjoin_vars (inv := fun rc ml => m = ml ∧
      BitVec.signExtend 64 rc = BitVec.ofInt 64 (arfCmpVal (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt))))
    · rintro ⟨rfl, hrc⟩; fsteps_straight; rw [hrc]
      exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr rfl) hm
    · fbranch hsPos hsNeg
      · rw [hsxI] at hsPos; fsteps_straight; exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hsPos]⟩
      · rw [hsxI] at hsNeg; fsteps_straight
        have hns : ¬ 0 < arfSgnVal (.finite (dyadicVal zx xe.toInt)) := by omega
        exact hJ _ m ⟨rfl, by rw [hcmp]; simp [hns]⟩
  have hmxEq : xe.toInt + (natBitLen zx.natAbs : Int) = ye.toInt + (natBitLen zy.natAbs : Int) := by
    rw [hmxI, hmyI] at hmxGe hmxLe; omega
  fsteps_straight; refine wp_ld hldx1 ?_; fsteps_straight; refine wp_ld hldy1 ?_
  fsteps_straight
  fbranch heEq heNe
  · subst heEq; fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight
    refine wp_ld hldy0 ?_; fcall! hBiCmp; fsteps_straight
    rw [cmpInt64_eq_arfCmpVal_same_exp]
    exact hQ _ st m hwf (PoolState.Extends.refl st) (Or.inr rfl) hm
  have hxyNe : x ≠ y := fun h => heNe (Option.some.inj (hldx1.symm.trans (h ▸ hldy1)))
  unfold ArfCmpPair at hm; simp only [hxyNe, ↓reduceIte] at hm
  obtain ⟨xm0, xe0, xsp0, hwfX0, hmXu⟩ := arfAt_unpack (fperm% hm : (ArfAt st x _ ⋆ _) m)
  obtain ⟨ym0, ye0, ysp0, hwfY0, hmXYu⟩ := arfAt_unpack (fperm% hmXu : (ArfAt st y _ ⋆ _) m)
  have hxm0 := Option.some.inj ((loadVal_cell64 (a := x) (fperm% hmXYu)).symm.trans hldx0)
  have hym0 := Option.some.inj ((loadVal_cell64 (a := y) (fperm% hmXYu)).symm.trans hldy0)
  subst xm0; subst ym0
  have hrepack : ∀ {st' : PoolState} {m' : Mem 64}, st.Extends st' →
      (BiPool.At pool st' ⋆ cell64 x xm ⋆ cell64 (x + 8#64) xe0 ⋆ cell64 (x + 16#64) xsp0 ⋆
        cell64 y ym ⋆ cell64 (y + 8#64) ye0 ⋆ cell64 (y + 16#64) ysp0 ⋆ R) m' →
      (BiPool.At pool st' ⋆ ArfCmpPair st' x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ R) m' := fun {st'} {m'} hExt' hm' => by
    have hx := arfAt_pack (ArfWord.Wf.mono hExt' hwfX0) (fperm% hm' :
      (cell64 x xm ⋆ cell64 (x + 8#64) xe0 ⋆ cell64 (x + 16#64) xsp0 ⋆ _) m')
    have hy := arfAt_pack (ArfWord.Wf.mono hExt' hwfY0) (fperm% hx :
      (cell64 y ym ⋆ cell64 (y + 8#64) ye0 ⋆ cell64 (y + 16#64) ysp0 ⋆ _) m')
    unfold ArfCmpPair; simp only [hxyNe, ↓reduceIte]; fperm hy
  fsteps_straight; refine wp_ld hldx1 ?_; fsteps_straight; refine wp_ld hldy1 ?_
  fsteps_straight
  fbranch heGt heLt
  · have hshN : (xe - ye).toNat = (xe.toInt - ye.toInt).toNat := by
      have hi := bv64_toInt_sub_small (a := xe) (c := ye)
        (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
      have := (xe - ye).toInt_eq_toNat_cond; omega
    fsteps_straight; refine wp_ld hldx1 ?_; fsteps_straight; refine wp_ld hldy1 ?_
    fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight
    refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨st, zx, cell64 x xm ⋆ cell64 (x + 8#64) xe0 ⋆ cell64 (x + 16#64) xsp0 ⋆
        cell64 y ym ⋆ cell64 (y + 8#64) ye0 ⋆ cell64 (y + 16#64) ysp0 ⋆ R,
      hwf, hdx, fperm% hmXYu, fun xm2 st1 m1 hwf1 hExt1 _ hres hm1 => ?_⟩
    dsimp only
    fbranch h0 hxm2Nz
    · fsteps_straight
      exact hQ 0#64 st1 m1 hwf1 hExt1 (Or.inl rfl) (hrepack hExt1 (fperm% hm1))
    have hdenXm2 := hres.resolve_left hxm2Nz
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm1)) ?_; fsteps_straight
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, zx * ((2 ^ (xe - ye).toNat : Nat) : Int), zy, _, hwf1, hdenXm2,
      BigInt.Denotes.mono hExt1 hdy, fperm% hm1, ?_⟩
    dsimp only; fsteps_straight
    have hdyEq : dyadicVal (zx * ((2 ^ (xe - ye).toNat : Nat) : Int)) ye.toInt =
        dyadicVal zx xe.toInt := by
      have h1 := dyadicVal_shift_int zx (xe - ye).toNat xe.toInt
      rwa [show xe.toInt - ((xe - ye).toNat : Int) = ye.toInt by omega] at h1
    rw [cmpInt64_eq_arfCmpVal_same_exp _ _ ye.toInt, hdyEq]
    exact hQ _ st1 m1 hwf1 hExt1 (Or.inr rfl) (hrepack hExt1 (fperm% hm1))
  · have hshN : (ye - xe).toNat = (ye.toInt - xe.toInt).toNat := by
      have hi := bv64_toInt_sub_small (a := ye) (c := xe)
        (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
      have := (ye - xe).toInt_eq_toNat_cond; omega
    fsteps_straight; refine wp_ld hldy1 ?_; fsteps_straight; refine wp_ld hldx1 ?_
    fsteps_straight; refine wp_ld hldy0 ?_; fsteps_straight
    refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨st, zy, cell64 x xm ⋆ cell64 (x + 8#64) xe0 ⋆ cell64 (x + 16#64) xsp0 ⋆
        cell64 y ym ⋆ cell64 (y + 8#64) ye0 ⋆ cell64 (y + 16#64) ysp0 ⋆ R,
      hwf, hdy, fperm% hmXYu, fun ym2 st1 m1 hwf1 hExt1 _ hres hm1 => ?_⟩
    dsimp only
    fbranch h0 hym2Nz
    · fsteps_straight
      exact hQ 0#64 st1 m1 hwf1 hExt1 (Or.inl rfl) (hrepack hExt1 (fperm% hm1))
    have hdenYm2 := hres.resolve_left hym2Nz
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm1)) ?_; fsteps_straight
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, zx, zy * ((2 ^ (ye - xe).toNat : Nat) : Int), _, hwf1,
      BigInt.Denotes.mono hExt1 hdx, hdenYm2, fperm% hm1, ?_⟩
    dsimp only; fsteps_straight
    have hdyEq : dyadicVal (zy * ((2 ^ (ye - xe).toNat : Nat) : Int)) xe.toInt =
        dyadicVal zy ye.toInt := by
      have h1 := dyadicVal_shift_int zy (ye - xe).toNat ye.toInt
      rwa [show ye.toInt - ((ye - xe).toNat : Int) = xe.toInt by omega] at h1
    rw [cmpInt64_eq_arfCmpVal_same_exp _ _ xe.toInt, hdyEq]
    exact hQ _ st1 m1 hwf1 hExt1 (Or.inr rfl) (hrepack hExt1 (fperm% hm1))

/-! ## 4. Read-Snapshot `arf_get_mag`, `arf_get_mag_lower`, `arf_cmp_abs_mag`,
  & `arf_get_si_floor` -/

theorem arf_get_mag_reads_wp (Γ : Env)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfGetMagReadsSpec xs m Q X → Func.wp Γ arf_get_mag.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X
    ⟨st, vx, R, hwf, ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_get_mag, arf_get_mag_body]
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hnf hf
  · fcall! hMagInf; fsteps_straight
    exact hQ none _ (magLe_none _) (fun q hq => by subst hq; exact absurd hwfX.1 hnf) (by fperm)
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hf
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
  fbranch hm1 hmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    fcall! hMagZero; fsteps_straight
    refine hQ (some 0) _ ?_ (fun _ _ h => by cases h) (by fperm)
    rw [hz0, dyadicVal_zero_mant]; exact Rat.le_refl
  have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at hnaMax; omega
  have hblPos : 1 ≤ natBitLen z.natAbs := natBitLen_pos (Int.natAbs_pos.mpr hzNe)
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fcall! hBitlen
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fcall! hTop64
  rename_i top sticky _ htopNz
  obtain ⟨h63, _, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨hmLo, hmHi, hmLowVal, hremLt, hnremEq⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  have hovfLow : ∀ ev : BitVec 64, ev.toInt ≤ xe.toInt + (natBitLen z.natAbs : Int) + 1 →
      magExpBound < ev.toInt → dyadicVal 1 (magExpBound - 1) ≤ (dyadicVal z xe.toInt).abs := by
    intro ev hev hgt
    have h1 : dyadicVal 1 (magExpBound - 1) = dyadicVal (magLimbMin : Int) (magExpBound - 30) := by
      have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
      rw [ht, show magExpBound - 30 = (magExpBound - 1) - (29 : Nat) by omega]
      exact (dyadicVal_shift_left 1 29 (magExpBound - 1)).symm
    have h2 : dyadicVal (magLimbMin : Int) (magExpBound - 30) ≤
        dyadicVal (top.toNat / 2 ^ 34 : Int) (xe.toInt + (natBitLen z.natAbs : Int) - 30) :=
      Rat.le_trans (dyadicVal_mono_mant (by omega) _)
        (dyadicVal_mono_exp (by omega) (by omega))
    rw [h1]; exact Rat.le_trans h2 hmLowVal
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight
  have hmBvN : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  have hblI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by omega)
  have heI : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
      xe.toInt + (natBitLen z.natAbs : Int) := by
    rw [bv64_toInt_add_small
      (by rw [hblI]; unfold arfExpBound at *; omega)
      (by rw [hblI]; unfold arfExpBound at *; omega), hblI]
  have hremIff := arf_top64_rem_ne_zero_iff top sticky
  fjoin_vars (inv := fun mv ev m1 =>
    m = m1 ∧ magLimbMin ≤ mv.toNat ∧ mv.toNat < magLimbTop ∧
    -magExpBound ≤ ev.toInt ∧ ev.toInt ≤ xe.toInt + (natBitLen z.natAbs : Int) + 1 ∧
    (dyadicVal z xe.toInt).abs ≤ dyadicVal (mv.toNat : Int) (ev.toInt - 30))
  · rintro ⟨rfl, hml, hmh, hel, heu, hleM⟩
    fbranch heGt heLeMax
    · fcall! hMagInf; fsteps_straight
      exact hQ none _ (magLe_none _) (fun q hq _ => by
        cases hq; exact hovfLow ev heu heGt) (by fperm)
    have heMax : ev.toInt ≤ magExpBound := heLeMax
    fbranch heLt _h; · exfalso; rw [bv64_val_neg_bound_toInt] at heLt; omega
    obtain ⟨hwfM, hvalM⟩ := magWord_wf_val_of_norm hml hmh hel heMax
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit mv ev hwfM
      (fperm% hm : (MagSlot res ⋆ _) m)
    fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st hok1 ?_
    fsteps_straight
    refine hQ (MagWord.val mv ev) _ ?_ (fun _ _ h => by rw [hvalM] at h; cases h) (fperm% hm')
    rw [hvalM]; exact hleM
  · fbranch hremNz hrem0
    · dsimp only [lift2, Arg.val] at hremNz ⊢
      have hrem := hremIff.mp hremNz
      have hm1N : ((top >>> (34 : Nat)) + (1 : BitVec 64)).toNat = top.toNat / 2 ^ 34 + 1 := by
        rw [BitVec.toNat_add, hmBvN, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by unfold magLimbTop at hmHi; omega)]
      have hJout := hJ
      rw [wp_let_add_eq]
      dsimp only [lift2, Arg.val]
      fjoin_vars (inv := fun mv ev m1 =>
        m = m1 ∧ magLimbMin ≤ mv.toNat ∧ mv.toNat < magLimbTop ∧
        -magExpBound ≤ ev.toInt ∧ ev.toInt ≤ xe.toInt + (natBitLen z.natAbs : Int) + 1 ∧
        (dyadicVal z xe.toInt).abs ≤ dyadicVal (mv.toNat : Int) (ev.toInt - 30))
      · intro hinv; fsteps_straight; exact hJout _ _ m1 hinv
      · have htop1073 : (1073741824 : BitVec 64).toNat = magLimbTop := by decide
        fbranch hcarry hnoCarry
        · have htopEq : top.toNat / 2 ^ 34 + 1 = magLimbTop := by
            rw [hm1N, htop1073] at hcarry; omega
          have he1I : ((xe + BitVec.ofNat 64 (natBitLen z.natAbs)) + 1#64).toInt =
              xe.toInt + (natBitLen z.natAbs : Int) + 1 := by
            have h1I : (1#64 : BitVec 64).toInt = 1 := bv64_sext32_1_toInt
            rw [bv64_toInt_add_small
              (by rw [heI, h1I]; unfold arfExpBound at *; omega)
              (by rw [heI, h1I]; unfold arfExpBound at *; omega), heI, h1I]
          fsteps_straight
          refine hJ (536870912 : BitVec 64) _ m ⟨rfl, by decide, by decide,
            by rw [he1I]; unfold magExpBound arfExpBound at *; omega,
            by rw [he1I]; omega, ?_⟩
          rw [he1I, show (536870912 : BitVec 64).toNat = magLimbMin by decide,
            ← mag_add_carry_shift, ← htopEq]
          exact Rat.le_of_lt (hremLt hrem)
        · have hm1Lt : top.toNat / 2 ^ 34 + 1 < magLimbTop := by
            rw [hm1N, htop1073] at hnoCarry; exact hnoCarry
          fsteps_straight
          refine hJ ((top >>> (34 : Nat)) + (1 : BitVec 64))
            (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) m
            ⟨rfl, by rw [hm1N]; omega, by rw [hm1N]; exact hm1Lt,
              by rw [heI]; unfold magExpBound arfExpBound at *; omega,
              by rw [heI]; omega, ?_⟩
          rw [hm1N, heI]; exact Rat.le_of_lt (hremLt hrem)
    · dsimp only [lift2, Arg.val] at hrem0 ⊢
      have hnrem : ¬ (top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) :=
        fun h => absurd hrem0 (hremIff.mpr h)
      fsteps_straight
      refine hJ (top >>> (34 : Nat)) (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) m
        ⟨rfl, by rw [hmBvN]; exact hmLo, by rw [hmBvN]; exact hmHi,
          by rw [heI]; unfold magExpBound arfExpBound at *; omega,
          by rw [heI]; omega, ?_⟩
      rw [hmBvN, heI, hnremEq hnrem]; exact Rat.le_refl

theorem arf_get_mag_lower_reads_wp (Γ : Env)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfGetMagLowerReadsSpec xs m Q X → Func.wp Γ arf_get_mag_lower.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X
    ⟨st, vx, R, hwf, ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_get_mag_lower, arf_get_mag_lower_body]
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hnan hnnan
  · have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    fcall! hMagZero; fsteps_straight; exact hQ (some 0) _ (magLe_none _) (by fperm)
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch hnf hf
  · have hopt : vx.absMagOpt = none := by
      cases vx with
      | finite _ => exact absurd hwfX.1 hnf
      | posInf => rfl | negInf => rfl | nan => rfl
    fcall! hMagInf; fsteps_straight; exact hQ none _ (by rw [hopt]; trivial) (by fperm)
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hf
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
  fbranch hm1 hmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    fcall! hMagZero; fsteps_straight
    refine hQ (some 0) _ ?_ (by fperm)
    rw [hz0, dyadicVal_zero_mant]; exact Rat.le_refl
  have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at hnaMax; omega
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fcall! hBitlen
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fcall! hTop64
  rename_i top sticky _ htopNz
  obtain ⟨h63, _, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨hmLo, hmHi, hleAbs, _, _⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight
  have hmBvN : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  have hblI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by omega)
  have heI : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
      xe.toInt + (natBitLen z.natAbs : Int) := by
    rw [bv64_toInt_add_small
      (by rw [hblI]; unfold arfExpBound at *; omega)
      (by rw [hblI]; unfold arfExpBound at *; omega), hblI]
  fbranch heLt heGeMin
  · fcall! hMagZero; fsteps_straight; exact hQ (some 0) _ Rat.abs_nonneg (by fperm)
  have heLo : -magExpBound ≤ (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt := by
    rw [bv64_val_neg_bound_toInt] at heGeMin; exact heGeMin
  fbranch heGt heLeMax
  · rw [heI] at heGt
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (1073741823 : BitVec 64)
      (288230376151711744 : BitVec 64) magLimbMax_wf_overflow
      (fperm% hm : (MagSlot res ⋆ _) m)
    fsteps_straight; refine wp_st_imm hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_
    fsteps_straight; refine hQ _ _ ?_ (fperm% hm')
    rw [magLimbMax_val_overflow]; simp only [ArfVal.absMagOpt, magLe]
    exact Rat.le_trans (Rat.le_of_lt (magVal_lt_of_exp_lt (by unfold magLimbTop; omega) hmLo heGt))
      hleAbs
  · have heHi' : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt ≤ magExpBound := heLeMax
    obtain ⟨hwfM, hvalM⟩ := magWord_wf_val_of_norm (man := top >>> (34 : Nat))
      (exp := xe + BitVec.ofNat 64 (natBitLen z.natAbs))
      (by rw [hmBvN]; exact hmLo) (by rw [hmBvN]; exact hmHi) heLo heHi'
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (top >>> (34 : Nat))
      (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) hwfM
      (fperm% hm : (MagSlot res ⋆ _) m)
    fsteps_straight; refine wp_st hok0 ?_; fsteps_straight; refine wp_st hok1 ?_
    fsteps_straight; refine hQ _ _ ?_ (fperm% hm')
    rw [hvalM, hmBvN, heI]; exact hleAbs

theorem arf_cmp_abs_mag_reads_wp (Γ : Env)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfCmpAbsMagReadsSpec xs m Q X → Func.wp Γ arf_cmp_abs_mag.body xs m Q X := by
  rintro ⟨pool, x, mp, ⟨⟩⟩ m Q X
    ⟨st, vx, vm, R, hwf, ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩, hrm, hm, hQ⟩
  obtain ⟨mman, mexp, hwfM, hvalM, hldm0, hldm1⟩ := MagReads.load_pair hrm
  dsimp only [Func.wp, arf_cmp_abs_mag, arf_cmp_abs_mag_body]
  fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
  fbranch hnan hnnan
  · have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    exact hQ _ (fun _ _ h => nomatch h)
  fsteps_straight; refine wp_ld hldm0 ?_; fsteps_straight
  fbranch hmInf hmNInf
  · have hvmN : vm = none := hvalM.symm.trans ((magWord_val_is_inf_iff hwfM).mpr hmInf)
    subst hvmN
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; fsteps_straight
      exact hQ 0#64 (fun _ _ _ h => nomatch h)
    intro Ji hJi
    fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
    fbranch _h1 _h2; · fsteps_straight; exact hJi trivial
    fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
    fbranch _h1 _h2; · fsteps_straight; exact hJi trivial
    fsteps_straight; exact hQ _ (fun _ _ _ h => nomatch h)
  fsteps_straight; refine wp_ld hldx2 ?_; fsteps_straight
  fbranch hxNF hxF
  · exact hQ 1#64 (fun q _ h => by subst h; exact absurd hwfX.1 hxNF)
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight
  fbranch hx0 hxNz
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    fjoin_vars (inv := fun rc32 ml => m = ml ∧
      ∀ r, vm = some r →
        (BitVec.signExtend 64 rc32 = BitVec.ofInt 64 (-1) ↔ (dyadicVal z xe.toInt).abs < r) ∧
        (BitVec.signExtend 64 rc32 = 0#64 ↔ (dyadicVal z xe.toInt).abs = r) ∧
        (BitVec.signExtend 64 rc32 = 1#64 ↔ r < (dyadicVal z xe.toInt).abs))
    · rintro ⟨rfl, hrc⟩; fsteps_straight
      exact hQ (BitVec.signExtend 64 rc32) (fun q' r' hq hr => by cases hq; exact hrc r' hr)
    · fsteps_straight; refine wp_ld hldm0 ?_; fsteps_straight
      fbranch hm0 hmNz
      · have hv0 : vm = some 0 := hvalM.symm.trans ((magWord_val_is_zero_iff hwfM).mpr hm0)
        refine hJ (0 : BitVec 32) m ⟨rfl, fun r hr => ?_⟩
        have hr0 : r = 0 := Option.some.inj (hr.symm.trans hv0)
        rw [hz0, dyadicVal_zero_mant, hr0]; simp [Rat.abs_zero]
      · refine hJ (-(1 : BitVec 32)) m ⟨rfl, fun r hr => ?_⟩
        have hrNn : 0 ≤ r := magVal_nonneg hwfM (hvalM.trans hr)
        have hrNe : r ≠ 0 := fun h0 =>
          hmNz ((magWord_val_is_zero_iff hwfM).mp (hvalM.trans (hr.trans (by rw [h0]))))
        have hrPos : 0 < r := Rat.lt_of_le_of_ne hrNn (Ne.symm hrNe)
        rw [hz0, dyadicVal_zero_mant, Rat.abs_zero]
        refine ⟨by simp [hrPos], by simp [Rat.ne_of_lt hrPos], by simp [show ¬ r < 0 by grind]⟩
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hxAbsPos : 0 < (dyadicVal z xe.toInt).abs := by
    rw [dyadicVal_abs]; exact dyadicVal_pos (by have := Int.natAbs_pos.mpr hzNe; omega) _
  fsteps_straight; refine wp_ld hldm0 ?_; fsteps_straight
  fbranch hm0 hmNz
  · have hv0 : vm = some 0 := hvalM.symm.trans ((magWord_val_is_zero_iff hwfM).mpr hm0)
    refine hQ 1#64 (fun q' r' hq hr => ?_)
    cases hq; have hr0 : r' = 0 := Option.some.inj (hr.symm.trans hv0); subst hr0
    refine ⟨by simp [show ¬ (dyadicVal z xe.toInt).abs < 0 by grind],
      by simp [Rat.ne_of_gt hxAbsPos], by simp [hxAbsPos]⟩
  rcases hwfM with ⟨h0, _⟩ | ⟨hi, _⟩ | ⟨hmlo, hmhi, hmelo, hmehi⟩
  · exact absurd h0 hmNz
  · exact absurd hi hmNInf
  have hvmEq : vm = some (dyadicVal (mman.toNat : Int) (mexp.toInt - 30)) := by
    rw [← hvalM]; unfold MagWord.val
    have hneInf : mman ≠ magInfMan := hmNInf; have hne0 : mman ≠ 0#64 := hmNz
    simp [hneInf, hne0]
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  have hblLt : natBitLen z.natAbs < 2 ^ 34 := by
    have := natBitLen_le_64_mul_biLimbs z; unfold biMaxLimbs at hnaMax; omega
  have hblI : (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) :=
    bv64_toInt_ofNat_small (by omega)
  have hmxI : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
      xe.toInt + (natBitLen z.natAbs : Int) := by
    rw [bv64_toInt_add_small
      (by rw [hblI]; unfold arfExpBound at *; omega)
      (by rw [hblI]; unfold arfExpBound at *; omega), hblI]
  fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight; fcall! hBitlen
  fsteps_straight; refine wp_ld hldx1 ?_; fsteps_straight; refine wp_ld hldm1 ?_
  fsteps_straight
  fbranch hmxLt hmxGe
  · rw [hmxI] at hmxLt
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
      grind
    fsteps_straight; refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    refine ⟨by simp [hlt], by simp [Rat.ne_of_lt hlt], by simp [rat_not_lt_of_gt_oom hlt]⟩
  fsteps_straight; refine wp_ld hldm1 ?_; fsteps_straight
  fbranch hmxGt hmxLe
  · rw [hmxI] at hmxGt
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
      grind
    fsteps_straight; refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    refine ⟨by simp [rat_not_lt_of_gt_oom hgt], by simp [Rat.ne_of_gt hgt], by simp [hgt]⟩
  have hmxEq : xe.toInt + (natBitLen z.natAbs : Int) = mexp.toInt := by
    rw [hmxI] at hmxGe hmxLe; omega
  fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight; fcall! hTop64
  rename_i top sticky _ htopNz
  obtain ⟨h63, _, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨_, _, hleAbs, hremLt, hnremEq⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  rw [hmxEq] at hleAbs hremLt hnremEq
  have hx30N : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  fsteps_straight; refine wp_ld hldm0 ?_; fsteps_straight
  fbranch hx30Lt hx30Ge
  · rw [hx30N] at hx30Lt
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
      grind
    fsteps_straight; refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    refine ⟨by simp [hlt], by simp [Rat.ne_of_lt hlt], by simp [rat_not_lt_of_gt_oom hlt]⟩
  fsteps_straight; refine wp_ld hldm0 ?_; fsteps_straight
  fbranch hx30Gt hx30Le
  · rw [hx30N] at hx30Gt
    have hgt : dyadicVal (mman.toNat : Int) (mexp.toInt - 30) < (dyadicVal z xe.toInt).abs := by
      have h1 : dyadicVal (mman.toNat : Int) (mexp.toInt - 30) <
          dyadicVal (top.toNat / 2 ^ 34 : Int) (mexp.toInt - 30) := by
        rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow]
        exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr (by omega))
          (Rat.zpow_pos (by decide))
      grind
    fsteps_straight; refine hQ _ (fun q' r' hq hr => ?_)
    cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
    refine ⟨by simp [rat_not_lt_of_gt_oom hgt], by simp [Rat.ne_of_gt hgt], by simp [hgt]⟩
  have hx30Eq : top.toNat / 2 ^ 34 = mman.toNat := by rw [hx30N] at hx30Ge hx30Le; omega
  rw [hx30Eq] at hleAbs hnremEq; fsteps_straight
  fjoin_vars (inv := fun rc32 ml => m = ml ∧
    ∀ q' r', ArfVal.finite (dyadicVal z xe.toInt) = .finite q' → vm = some r' →
      (BitVec.signExtend 64 rc32 = BitVec.ofInt 64 (-1) ↔ q'.abs < r') ∧
      (BitVec.signExtend 64 rc32 = 0#64 ↔ q'.abs = r') ∧
      (BitVec.signExtend 64 rc32 = 1#64 ↔ r' < q'.abs))
  · rintro ⟨rfl, hrc⟩; fsteps_straight; exact hQ (BitVec.signExtend 64 rc32) hrc
  · have hremIff := arf_top64_rem_ne_zero_iff top sticky
    fbranch hremNz hrem0
    · have hgt := arf_top30_mag_gt_of_rem hzNe hmxEq hx30Eq h63 hsm hbg (hremIff.mp hremNz)
      fsteps_straight; refine hJ (1 : BitVec 32) m ⟨rfl, fun q' r' hq hr => ?_⟩
      cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
      refine ⟨by simp [rat_not_lt_of_gt_oom hgt], by simp [Rat.ne_of_gt hgt], by simp [hgt]⟩
    · have hnrem : ¬ (top.toNat % 2 ^ 34 ≠ 0 ∨ sticky ≠ 0#64) :=
        fun h => absurd hrem0 (hremIff.mpr h)
      have heq := hnremEq hnrem
      fsteps_straight; refine hJ (0 : BitVec 32) m ⟨rfl, fun q' r' hq hr => ?_⟩
      cases hq; cases Option.some.inj (hr.symm.trans hvmEq)
      rw [heq]; refine ⟨by simp [Rat.lt_irrefl], by simp, by simp [Rat.lt_irrefl]⟩

theorem arf_get_si_floor_oom_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShrOom : Γ.Has "arf_bi_shr_rnd" arfBiShrRndOomSpec) :
    ∀ xs m Q X, arfGetSiFloorOomSpec xs m Q X → Func.wp Γ arf_get_si_floor.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X
    ⟨st, vx, R, hwf, ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_get_si_floor, arf_get_si_floor_body]
  have hret0 : ∀ rc : BitVec 64, Q (rc, ()) m :=
    fun rc => hQ rc st m hwf (PoolState.Extends.refl st) hm
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight
  fbranch _h1 _h2; · exact hret0 _
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight; fbranch _h1 _h2; · exact hret0 _
  fsteps_straight; refine wp_ld hld2 ?_; fsteps_straight; fbranch _h1 _h2; · exact hret0 _
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with
    | finite q => exact ⟨q, rfl⟩
    | _ => exact absurd hwfX.1 ‹_›
  obtain ⟨_, z, hden, _, _, _, rfl⟩ := hwfX
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fbranch _h1 _h2; · exact hret0 _
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fcall! hIsNeg
  fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight; fcall! hBitlen
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight
  fbranch _h1 _h2
  · fjoin_vars (inv := fun rc ml => m = ml)
    · rintro rfl; fsteps_straight; exact hret0 rc
    · fbranch _h3 _h4
      · fsteps_straight; exact hJ _ m rfl
      · fsteps_straight; exact hJ _ m rfl
  fbranch _h1 _h2
  · fjoin_vars (inv := fun rc32 ml => m = ml)
    · rintro rfl; fsteps_straight; exact hret0 (BitVec.signExtend 64 rc32)
    · fbranch _h3 _h4
      · fsteps_straight; exact hJ _ m rfl
      · fsteps_straight; exact hJ _ m rfl
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight
  fbranch _h1 _h2
  · fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; refine wp_ld hld0 ?_
    fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    fjoin_vars (inv := fun mag ml => m = ml)
    · rintro rfl; fsteps_straight
      fjoin_vars (inv := fun rc ml => m = ml)
      · rintro rfl; fsteps_straight; exact hret0 rc
      · fbranch _h3 _h4
        · fsteps_straight; exact hJ _ m rfl
        · fsteps_straight; exact hJ _ m rfl
    · fbranch _h3 _h4
      · fsteps_straight; exact hJ _ m rfl
      · fsteps_straight; exact hJ _ m rfl
  · fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; refine wp_ld hld0 ?_
    fsteps_straight
    refine wp_call_spec hShrOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, R, hwf, hden, hm, fun q _ st1 m1 hwf1 hExt1 _ hm1 => ?_⟩
    dsimp only
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; fsteps_straight; exact hQ _ st1 m1 hwf1 hExt1 hm1
    · intro Jb hJb
      fbranch _h3 _h4
      · fsteps_straight; exact hJb trivial
      fbranch _h5 _h6
      · fsteps_straight; exact hJb trivial
      fsteps_straight; exact hQ _ st1 m1 hwf1 hExt1 hm1

end

end LeanQbe.T.Examples.Flint.Proofs
